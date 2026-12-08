/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.LinearAlgebra.Tensor.Tucker
import TauCeti.Analysis.Matrix.Frobenius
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

## Main results

* `TauCeti.sqDist_eq_frobenius_norm_modeUnfold_sub_sq`: the squared Frobenius distance of two
  tensors is that of their mode-`j` unfoldings.
* `TauCeti.sqDist_modeApply_le`: `‖T - P ×ⱼ W‖² ≤ ‖T - P ×ⱼ T‖² + ‖T - W‖²` for a star
  projection `P`.
* `TauCeti.sqDist_kronApply_le_of_isStarProjection`, `TauCeti.sqDist_kronApply_le`: simultaneous
  orthogonal projections, `‖T - (⊗ⱼ P j) T‖² ≤ ∑ⱼ ‖T - P j ×ⱼ T‖²`.
* `TauCeti.sqDist_modeApply_mul_conjTranspose_eq_tailSq`: the error of the projection onto
  leading left singular vectors of the mode-`j` unfolding is the squared tail of its singular
  values.
* `TauCeti.hosvd_projection_error_sq_le`: the error of the higher-order singular value
  decomposition is at most the sum over the modes of the squared tails.

The statements are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), `NASC/LowRankApproximation/Tensors.lean`
(`hosvd_projection_error_sq_le` and its lemmas), here proved through the mode unfoldings and the
Frobenius norm of matrices.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Lemma 4.123(b), p. 141, and Theorem 10.3, (10.4b), p. 283.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

/-- The squared Frobenius distance of two tensors is the squared Frobenius norm of the difference
of their mode-`j` unfoldings, for every mode `j`. -/
theorem sqDist_eq_frobenius_norm_modeUnfold_sub_sq [SeminormedAddCommGroup 𝕜]
    (T u : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    sqDist T u = ‖modeUnfold T j - modeUnfold u j‖ ^ 2 := by
  rw [sqDist_def, frobenius_norm_sq_eq_sum_norm_sq,
    ← (Equiv.piSplitAt j fun i ↦ Fin (n i)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.sub_apply, modeUnfold_apply]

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

end TauCeti
