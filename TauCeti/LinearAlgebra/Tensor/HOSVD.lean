/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.LinearAlgebra.Tensor.Tucker
import TauCeti.LinearAlgebra.Matrix.StarProjection

/-!
# The higher-order singular value decomposition

For a tensor `T : (∀ i, Fin (n i)) → 𝕜` of order `d` over `ℝ` or `ℂ`, the squared Frobenius
distance `TauCeti.sqDist` is the squared Frobenius norm of the difference of the mode-`j`
unfoldings, for every mode `j` (`TauCeti.sqDist_eq_frobenius_norm_modeUnfold_sub_sq`). Hence a
star projection `P` acting along mode `j` satisfies
`‖T - P ×ⱼ W‖² ≤ ‖T - P ×ⱼ T‖² + ‖T - W‖²` (`TauCeti.sqDist_modeApply_le`).

Applying one star projection `P j` along every mode, one mode at a time, gives the error bound of
simultaneous orthogonal projections,
`‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ‖T - P j ×ⱼ T‖²`
(`TauCeti.sqDist_kronApply_le_of_isStarProjection`, and `TauCeti.sqDist_kronApply_le` for
`P j = U j * (U j)ᴴ` with orthonormal columns). When the columns of `U j` are eigenvectors of
`T_(j) T_(j)ᴴ` for the first `r j` squared singular values of the unfolding `T_(j)`, each term is
the squared tail of the singular values of `T_(j)`
(`TauCeti.sqDist_modeApply_mul_conjTranspose_eq_tailSq`), which is the error bound of the
higher-order singular value decomposition, `TauCeti.hosvd_projection_error_sq_le`.

By the Eckart–Young–Mirsky theorem, each tail is at most `‖T - w‖²` for every tensor `w` in the
Tucker format `r`, whose mode-`j` unfolding has rank at most `r j`, and it vanishes when `r j` is
at least the rank of `T_(j)`. Hence the HOSVD is quasi-optimal: its squared error is at most the
number of modes with `r j` below the unfolding rank times the squared error of any tensor in the
Tucker format, `TauCeti.hosvd_quasi_optimal`.

## Main results

* `TauCeti.sqDist_modeApply_le`: `‖T - P ×ⱼ W‖² ≤ ‖T - P ×ⱼ T‖² + ‖T - W‖²` for a star
  projection `P`.
* `TauCeti.sqDist_kronApply_le_of_isStarProjection`, `TauCeti.sqDist_kronApply_le`: simultaneous
  orthogonal projections, `‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ‖T - P j ×ⱼ T‖²`.
* `TauCeti.sqDist_modeApply_mul_conjTranspose_eq_tailSq`: the error of the projection onto
  leading left singular vectors of the mode-`j` unfolding is the squared tail of its singular
  values.
* `TauCeti.hosvd_projection_error_sq_le`: the error of the higher-order singular value
  decomposition is at most the sum over the modes of the squared tails.
* `TauCeti.tailSq_modeUnfold_le_sqDist`: the squared tail of the mode-`j` unfolding at `r j` is
  at most the squared distance to any tensor in the Tucker format `r` (Eckart–Young).
* `TauCeti.hosvd_quasi_optimal`: the squared error of the HOSVD is at most the number of modes
  with `r j` below the unfolding rank times the squared distance to any tensor in the Tucker
  format `r`.

The statements are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), `NASC/LowRankApproximation/Tensors.lean`
(`hosvd_projection_error_sq_le` and its lemmas), here proved through the mode unfoldings and the
Frobenius norm of matrices.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Lemma 4.123(b), p. 141, Theorem 10.3, (10.4b), p. 283, and
  Corollary 10.4, p. 284.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

variable [RCLike 𝕜]

/-- A star projection `P` acting along mode `j`: the squared distance from `T` to `P ×ⱼ W` is at
most the squared distance from `T` to `P ×ⱼ T` plus the squared distance from `T` to `W`. -/
theorem sqDist_modeApply_le (j : Fin d) {P : Matrix (Fin (n j)) (Fin (n j)) 𝕜}
    (hP : IsStarProjection P) (T W : (∀ i, Fin (n i)) → 𝕜) :
    sqDist T (modeApply j P W) ≤ sqDist T (modeApply j P T) + sqDist T W := by
  simp only [sqDist_eq_frobenius_norm_modeUnfold_sub_sq _ _ j, modeUnfold_modeApply]
  exact hP.frobenius_norm_sub_mul_sq_le _ _

/-- **Simultaneous orthogonal projections** (Hackbusch, Lemma 4.123(b)). For one star projection
`P j` per mode, the squared distance from a tensor `T` to its image under all the `P j` is at
most the sum over the modes of the squared distances from `T` to its image under a single
`P j`: `‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ‖T - P j ×ⱼ T‖²`. -/
theorem sqDist_kronApply_le_of_isStarProjection (T : (∀ i, Fin (n i)) → 𝕜)
    (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (hP : ∀ j, IsStarProjection (P j)) :
    sqDist T (kronApply P T) ≤ ∑ j, sqDist T (modeApply j (P j) T) := by
  classical
  have key (S : Finset (Fin d)) : sqDist T (kronApply (fun j ↦ if j ∈ S then P j else 1) T) ≤
      ∑ j ∈ S, sqDist T (modeApply j (P j) T) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      -- Apply the projection of the new mode `i` after those of the modes in `S`.
      have hfac : (fun j ↦ if j ∈ insert i S then P j else 1) =
          fun j ↦ Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) i (P i) j *
            (if j ∈ S then P j else 1) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      rw [hfac, ← kronApply_kronApply, kronApply_mulSingle, sum_insert hi]
      exact (sqDist_modeApply_le i (hP i) T _).trans (add_le_add_right ih _)
  simpa using key univ

/-- **Simultaneous orthogonal projections** onto the column spaces of frames `U j` with
orthonormal columns: with `P j = U j * (U j)ᴴ`,
`‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ‖T - P j ×ⱼ T‖²`. -/
theorem sqDist_kronApply_le {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤
      ∑ j, sqDist T (modeApply j (U j * (U j)ᴴ) T) :=
  sqDist_kronApply_le_of_isStarProjection T _ fun j ↦
    (U j).isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one (hU j)

/-- If the columns of `U` are orthonormal and are eigenvectors of `T_(j) T_(j)ᴴ` for the first
`r` squared singular values of the mode-`j` unfolding `T_(j)`, then the squared distance from `T`
to its projection `(U * Uᴴ) ×ⱼ T` is the squared tail `∑_{i ≥ r} σᵢ(T_(j))²`. -/
theorem sqDist_modeApply_mul_conjTranspose_eq_tailSq (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d)
    {r : ℕ} (U : Matrix (Fin (n j)) (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hmode : modeUnfold T j * (modeUnfold T j)ᴴ * U =
      U * Matrix.diagonal fun i : Fin r ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜)) :
    sqDist T (modeApply j (U * Uᴴ) T) = tailSq (modeUnfold T j) r := by
  rw [sqDist_eq_frobenius_norm_modeUnfold_sub_sq _ _ j, modeUnfold_modeApply]
  exact frobenius_norm_sub_mul_conjTranspose_mul_sq _ U hU hmode

/-- **The error of the higher-order singular value decomposition** (Hackbusch, Theorem 10.3,
(10.4b)). If, for every mode `j`, the columns of `U j` are orthonormal and are eigenvectors of
`T_(j) T_(j)ᴴ` for the first `r j` squared singular values of the mode-`j` unfolding `T_(j)`, then
the projections `P j = U j * (U j)ᴴ` satisfy
`‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ∑_{i ≥ r j} σᵢ(T_(j))²`. -/
theorem hosvd_projection_error_sq_le {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmode : ∀ j, modeUnfold T j * (modeUnfold T j)ᴴ * U j =
      U j * Matrix.diagonal (fun i : Fin (r j) ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜))) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤ ∑ j, tailSq (modeUnfold T j) (r j) :=
  (sqDist_kronApply_le T U hU).trans_eq <| sum_congr rfl fun j _ ↦
    sqDist_modeApply_mul_conjTranspose_eq_tailSq T j (U j) (hU j) (hmode j)

/-- **Eckart–Young along one mode.** For every tensor `w` in the Tucker format `r`, the squared
tail `∑_{i ≥ r j} σᵢ(T_(j))²` of the singular values of the mode-`j` unfolding of `T` is at most
the squared distance from `T` to `w`. -/
theorem tailSq_modeUnfold_le_sqDist {r : Fin d → ℕ} (T w : (∀ i, Fin (n i)) → 𝕜)
    (hw : IsTuckerLE r w) (j : Fin d) : tailSq (modeUnfold T j) (r j) ≤ sqDist T w := by
  rw [sqDist_eq_frobenius_norm_modeUnfold_sub_sq T w j]
  exact (isLeast_rankApproximation_frobenius_sq _ _).2
    ⟨_, (isTuckerLE_iff_rank_modeUnfold_le r w).1 hw j, rfl⟩

/-- **Quasi-optimality of the higher-order singular value decomposition** (Hackbusch, Corollary
10.4). Under the hypotheses of `TauCeti.hosvd_projection_error_sq_le`, the squared error of the
HOSVD projection is at most `k` times the squared distance from `T` to any tensor `w` in the
Tucker format `r`, where `k` is the number of modes `j` with `r j` below the rank of the mode-`j`
unfolding of `T`. In particular the HOSVD is exact when no such mode exists. -/
theorem hosvd_quasi_optimal {r : Fin d → ℕ} (T : (∀ i, Fin (n i)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (hU : ∀ j, (U j)ᴴ * U j = 1)
    (hmode : ∀ j, modeUnfold T j * (modeUnfold T j)ᴴ * U j =
      U j * Matrix.diagonal (fun i : Fin (r j) ↦
        (((toEuclideanLin (modeUnfold T j)).singularValues i ^ 2 : ℝ) : 𝕜)))
    (w : (∀ i, Fin (n i)) → 𝕜) (hw : IsTuckerLE r w) :
    sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T) ≤
      (univ.filter fun j ↦ r j < (modeUnfold T j).rank).card * sqDist T w := by
  -- a mode with `r j` at least the unfolding rank has tail `0`
  have hzero (j : Fin d) (hj : tailSq (modeUnfold T j) (r j) ≠ 0) :
      r j < (modeUnfold T j).rank := by
    refine lt_of_not_ge fun hr ↦ hj (le_antisymm ?_ (tailSq_nonneg _ _))
    simpa using (isLeast_rankApproximation_frobenius_sq (modeUnfold T j) (r j)).2
      ⟨modeUnfold T j, hr, rfl⟩
  calc sqDist T (kronApply (fun j ↦ U j * (U j)ᴴ) T)
      ≤ ∑ j, tailSq (modeUnfold T j) (r j) := hosvd_projection_error_sq_le T U hU hmode
    _ = ∑ j ∈ univ.filter fun j ↦ r j < (modeUnfold T j).rank,
          tailSq (modeUnfold T j) (r j) :=
        (sum_filter_of_ne fun j _ hj ↦ hzero j hj).symm
    _ ≤ ∑ _j ∈ univ.filter fun j ↦ r j < (modeUnfold T j).rank, sqDist T w :=
        sum_le_sum fun j _ ↦ tailSq_modeUnfold_le_sqDist T w hw j
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end TauCeti
