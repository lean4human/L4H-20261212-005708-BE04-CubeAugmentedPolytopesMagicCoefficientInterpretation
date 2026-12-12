-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Problem64

open Finset Polynomial
open scoped BigOperators

private theorem cube_assembled_sum_eq {P A : Type} [Fintype P] [DecidableEq P]
    [Fintype A] [DecidableEq A] (r : P → ℕ) (k v : A → ℕ) (ell n : ℕ) :
    cubeAssembledSum r k v ell n = ThawinrakCycles.assembledSum r k v ell n := by
  classical
  unfold cubeAssembledSum ThawinrakCycles.assembledSum
  apply Finset.sum_congr
  · exact Finset.ext fun _ => iff_of_true Finset.mem_univ Finset.mem_univ
  · intro a ha
    apply Finset.sum_congr
    · exact Finset.ext fun _ => iff_of_true Finset.mem_univ Finset.mem_univ
    · intro σ hσ
      apply Finset.prod_congr rfl
      intro l hl
      rcases l with _ | (_ | _) <;> rfl

private theorem cube_decoration_sum_eq {R A : Type} [Fintype R] [DecidableEq R]
    [Fintype A] [DecidableEq A] (G : A → Finset R) (v : A → ℕ) :
    cubeDecorationSum G v =
      ThawinrakRegroup.decorationSum (ThawinrakRegroup.antichainRows G) v := by
  classical
  unfold cubeDecorationSum ThawinrakRegroup.decorationSum
  apply Finset.sum_congr rfl
  intro H hH
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs with h
  · exact cube_assembled_sum_eq _ _ _ _ _
  · rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m n G v
  have h := ThawinrakRegroup.problem64_source_instances.2.2 n (Fin m) G v
  unfold ThawinrakRegroup.Problem64For at h
  refine ⟨?_, ?_⟩
  · exact h.1
  · intro E p hE hp hmagic i
    rw [cube_decoration_sum_eq, ThawinrakRegroup.decorationSum_coeff_card]
    exact h.2 E p hE hp hmagic i
