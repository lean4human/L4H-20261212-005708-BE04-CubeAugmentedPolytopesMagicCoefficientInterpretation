import Mathlib

open Finset Polynomial Equiv Equiv.Perm
open scoped BigOperators Pointwise

abbrev cubeCoordinateSimplex {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (insert 0 ((fun j => Pi.single j (1 : ℝ)) '' (I : Set (Fin n))))

noncomputable abbrev cubeAugmentedPolytope {m n : ℕ}
    (G : Fin m → Finset (Fin n)) (v : Fin m → ℕ) : Set (Fin n → ℝ) :=
  (∑ a, (v a : ℝ) • cubeCoordinateSimplex (G a)) + Set.Icc 0 1

abbrev cubeCountsDilates {n : ℕ} (Q : Set (Fin n → ℝ)) (E : ℚ[X]) : Prop :=
  ∀ t : ℕ, E.eval (t : ℚ) =
    (Nat.card {z : Fin n → ℤ // (fun j => (z j : ℝ)) ∈ (t : ℝ) • Q} : ℚ)

noncomputable abbrev cubeMagicExpansion (n : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range (n + 1), C (p.coeff i) * X ^ i * (1 + X) ^ (n - i)

abbrev cubeBlockLabel (P A : Type) := Option (P ⊕ A)

abbrev cubeBlockSize {P A : Type} (r : P → ℕ) (k : A → ℕ) (ell : ℕ) :
    cubeBlockLabel P A → ℕ
  | none => ell
  | some (.inl x) => r x + 2
  | some (.inr j) => k j

abbrev cubeBlockPerm {P A : Type} (r : P → ℕ) (k : A → ℕ) (ell : ℕ) :
    cubeBlockLabel P A → Type
  | none => Perm (Fin ell)
  | some (.inl x) =>
      {σ : Perm (Fin (r x + 2)) // σ 0 ≠ 0 ∧ σ (σ 0) = 0}
  | some (.inr j) => Perm (Fin (k j))

noncomputable instance cubeBlockPermFintype {P A : Type} (r : P → ℕ) (k : A → ℕ)
    (ell : ℕ) (l : cubeBlockLabel P A) : Fintype (cubeBlockPerm r k ell l) := by
  classical
  rcases l with _ | (_ | _) <;> unfold cubeBlockPerm
  · infer_instance
  · exact Subtype.fintype _
  · infer_instance

noncomputable abbrev cubeBlockWeight {P A : Type} (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :
    (l : cubeBlockLabel P A) → cubeBlockPerm r k ell l → ℚ[X]
  | none, _ => 1
  | some (.inl _), σ =>
      X * (((σ.val.partition.parts).erase 2).map
        (fun s => ∑ j ∈ range (s + 1), (X : ℚ[X]) ^ j)).prod
  | some (.inr a), σ =>
      (σ.partition.parts.map
        (fun s => C (v a : ℚ) * ∑ j ∈ range s, X ^ (j + 1))).prod

abbrev cubeAssignments {L : Type} (s : L → ℕ) (n : ℕ) :=
  {a : Fin n → L // ∀ l, Nat.card {x : Fin n // a x = l} = s l}

noncomputable instance cubeAssignmentsFintype {L : Type} [Fintype L]
    (s : L → ℕ) (n : ℕ) : Fintype (cubeAssignments s n) := by
  classical
  exact Subtype.fintype _

noncomputable abbrev cubeAssembledSum {P A : Type} [Fintype P] [DecidableEq P]
    [Fintype A] [DecidableEq A] (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) : ℚ[X] :=
  ∑ _a : cubeAssignments (cubeBlockSize r k ell) n,
    ∑ σ : ∀ l, cubeBlockPerm r k ell l, ∏ l, cubeBlockWeight r k v ell l (σ l)

abbrev cubeInside {R : Type} (H : Finset R) := {i : R // i ∈ H}
abbrev cubeOutside {R : Type} (H : Finset R) := {i : R // i ∉ H}

abbrev cubeResidual {R A : Type} [DecidableEq R] (G : A → Finset R) (H : Finset R) :
    cubeInside H ⊕ A → Finset (cubeOutside H) :=
  fun l => ((Sum.elim singleton G) (Sum.map Subtype.val id l)).subtype (· ∉ H)

open Classical in
noncomputable abbrev cubeDecorationSum {R A : Type}
    [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]
    (G : A → Finset R) (v : A → ℕ) : ℚ[X] :=
  ∑ H : Finset R,
    ∑ k : (cubeInside H ⊕ A → Fin (Fintype.card (cubeOutside H) + 1)),
      if (∀ J : Finset (cubeInside H ⊕ A), (∑ j ∈ J, (k j : ℕ)) ≤
          (J.biUnion (cubeResidual G H)).card) ∧
          (∀ x : cubeInside H, 0 < (k (.inl x) : ℕ)) then
        cubeAssembledSum (fun i => (k (.inl i) : ℕ) - 1)
          (fun a => (k (.inr a) : ℕ)) v
          (Fintype.card R - ((∑ i : cubeInside H, ((k (.inl i) : ℕ) + 1)) +
            ∑ a : A, (k (.inr a) : ℕ))) (Fintype.card R)
      else 0

/-- A finite permutation model for the factorial-scaled magic coefficients.
Singleton cube rows have empty residual neighborhoods when active, so only
the empty principal support contributes. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ) (G : Fin m → Finset (Fin n)) (v : Fin m → ℕ),
    let Q := cubeAugmentedPolytope G v
    (∃ E p : ℚ[X], cubeCountsDilates Q E ∧ p.natDegree ≤ n ∧
      E = cubeMagicExpansion n p) ∧
    ∀ E p : ℚ[X], cubeCountsDilates Q E → p.natDegree ≤ n →
      E = cubeMagicExpansion n p →
      ∀ i : ℕ, (n.factorial : ℚ) * p.coeff i = (cubeDecorationSum G v).coeff i
