/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# The spectral condition number of a matrix

For the scoped `ℓ²` operator norm (`Matrix.Norms.L2Operator`), the condition number
`κ(A) = ‖A‖ ‖A⁻¹‖` (`TauCeti.conditionNumber`) of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values, the singular values of
`Matrix.toEuclideanLin A` being indexed from zero in decreasing order
(`Matrix.conditionNumber_eq_singularValues_div`). This is how the sensitivity of a linear system
`A x = b` to perturbations is read off the singular value decomposition.

The identity needs no invertibility hypothesis. At a singular matrix both sides are `0`: the
condition number of a non-unit is `0`, and so is the least singular value. For the empty matrix
both sides are `0` as well.

## Main results

* `Matrix.l2_opNorm_inv_eq_inv_minimalStretch`: the `ℓ²` operator norm of the inverse is the
  reciprocal of the least singular value, `‖A⁻¹‖ = ℓ(A)⁻¹`, for every square matrix.
* `Matrix.conditionNumber_eq_singularValues_div`: `κ(A) = σ₀ / σ_(N-1)`.
* `Matrix.l2_opNorm_inv_le_inv_of_forall_mul_norm_le`: a matrix with `c ‖v‖ ≤ ‖A v‖` for all
  `v`, `c > 0`, has `‖A⁻¹‖ ≤ c⁻¹`.

* `Matrix.condTwo`: the spectral condition number `σ₀ / σ_(n-1)` of a rectangular `m × n`
  matrix, the ratio of its largest and its least singular value. It equals
  `‖A‖ / ℓ(A)` (`Matrix.condTwo_eq_l2_opNorm_div`), is at least `1` at full column rank
  (`Matrix.one_le_condTwo`), and agrees with `TauCeti.conditionNumber` on
  square matrices (`Matrix.conditionNumber_eq_condTwo`). It is the condition number in which
  perturbation bounds for least-squares problems are stated.

* `Matrix.l2_opNorm_aeval_le_conditionNumber_mul`: `‖p(A)‖ ≤ κ(V) M` if `A = V diag(d) V⁻¹` and
  `|p(d i)| ≤ M` for every `i`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 12, (12.16).
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, §19.1, p. 392,
  for the condition number `κ₂(A) = σ₀ / σ_(n-1)` of a rectangular matrix.
-/

public section

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- The Euclidean operator norm of the matrix inverse is the reciprocal of the minimal
stretch, the least singular value. This also holds for singular matrices, whose nonsingular
inverse is defined to be zero and whose minimal stretch is zero, and for empty matrices, where
both sides are zero. -/
theorem l2_opNorm_inv_eq_inv_minimalStretch (A : Matrix n n 𝕜) :
    ‖A⁻¹‖ = A.toEuclideanLin.minimalStretch⁻¹ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [norm_of_subsingleton A⁻¹, A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
  by_cases hdet : IsUnit A.det
  · let e : EuclideanSpace 𝕜 n ≃ₗ[𝕜] EuclideanSpace 𝕜 n :=
      LinearEquiv.ofLinearMap A.toEuclideanLin (A⁻¹).toEuclideanLin
        (by rw [← toLpLin_mul_same 2, A.mul_nonsing_inv hdet, toLpLin_one])
        (by rw [← toLpLin_mul_same 2, A.nonsing_inv_mul hdet, toLpLin_one])
    have he : (e : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) = A.toEuclideanLin := by
      simp only [e, LinearEquiv.toLinearMap_ofLinearMap]
    have hinv : LinearMap.toContinuousLinearMap (e.symm : EuclideanSpace 𝕜 n →ₗ[𝕜] _) =
        toEuclideanCLM (n := n) (𝕜 := 𝕜) A⁻¹ := by
      apply ContinuousLinearMap.coe_injective
      rw [LinearMap.coe_toContinuousLinearMap, coe_toEuclideanCLM_eq_toEuclideanLin]
      simp only [e, LinearEquiv.symm_ofLinearMap, LinearEquiv.toLinearMap_ofLinearMap]
    have h := LinearMap.minimalStretch_mul_norm_symm e
    rw [he, hinv, l2_opNorm_toEuclideanCLM] at h
    exact eq_inv_of_mul_eq_one_right h
  · have hinj : ¬Function.Injective A.toEuclideanLin := by
      rw [injective_toEuclideanLin_iff, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
      exact hdet
    rw [A.nonsing_inv_apply_not_isUnit hdet, norm_zero,
      A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hinj, _root_.inv_zero]

/-- The spectral condition number `‖A‖ ‖A⁻¹‖` of a square matrix of order `N` is the ratio
`σ₀ / σ_(N-1)` of its largest and smallest singular values. For a singular matrix both sides are
`0`. -/
theorem conditionNumber_eq_singularValues_div (A : Matrix n n 𝕜) :
    TauCeti.conditionNumber A =
      A.toEuclideanLin.singularValues 0 /
        A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse, l2_opNorm_eq_singularValues_zero,
    l2_opNorm_inv_eq_inv_minimalStretch, LinearMap.minimalStretch_def, finrank_euclideanSpace,
    div_eq_mul_inv]

/-- A square matrix that stretches every vector by at least `c > 0` has an inverse of Euclidean
operator norm at most `c⁻¹`. -/
theorem l2_opNorm_inv_le_inv_of_forall_mul_norm_le (A : Matrix n n 𝕜) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : EuclideanSpace 𝕜 n, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖) : ‖A⁻¹‖ ≤ c⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_minimalStretch]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [A.toEuclideanLin.minimalStretch_of_subsingleton, _root_.inv_zero]
    exact inv_nonneg.2 hc.le
  · exact inv_anti₀ hc ((A.toEuclideanLin.le_minimalStretch_iff).2 h)

/-! ### The condition number of a rectangular matrix -/

section Rectangular

variable {m : Type*} [Fintype m]

/-- The spectral condition number `κ₂(A) = σ₀ / σ_(n-1)` of an `m × n` matrix: the ratio of
its largest singular value to its least one, the singular values of `Matrix.toEuclideanLin A`
being indexed from zero in decreasing order. When `A` has at least one column, the least singular
value `σ_(n-1)` is positive exactly when `A` has full column rank; otherwise, or when `A` has no
columns, it vanishes and `κ₂(A)` takes the junk value `0`. -/
noncomputable def condTwo (A : Matrix m n 𝕜) : ℝ :=
  A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (Fintype.card n - 1)

theorem condTwo_def (A : Matrix m n 𝕜) :
    A.condTwo =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (Fintype.card n - 1) :=
  (rfl)

/-- The condition number of a rectangular matrix is its `ℓ²` operator norm divided by its
least singular value, the minimal stretch `ℓ(A)`. -/
theorem condTwo_eq_l2_opNorm_div (A : Matrix m n 𝕜) :
    A.condTwo = ‖A‖ / A.toEuclideanLin.minimalStretch := by
  rw [condTwo_def, l2_opNorm_eq_singularValues_zero, LinearMap.minimalStretch_def,
    finrank_euclideanSpace]

theorem condTwo_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.condTwo :=
  div_nonneg (LinearMap.singularValues_nonneg _ _) (LinearMap.singularValues_nonneg _ _)

/-- The condition number of a matrix without full column rank takes the junk value `0`. -/
theorem condTwo_of_not_injective {A : Matrix m n 𝕜} (hA : ¬Function.Injective A.toEuclideanLin) :
    A.condTwo = 0 := by
  rw [condTwo_eq_l2_opNorm_div, A.toEuclideanLin.minimalStretch_eq_zero_of_not_injective hA,
    div_zero]

/-- A matrix with at least one column and full column rank has condition number at least `1`. -/
theorem one_le_condTwo [Nonempty n] {A : Matrix m n 𝕜} (hA : Function.Injective A.toEuclideanLin) :
    1 ≤ A.condTwo := by
  have hσ : 0 < A.toEuclideanLin.minimalStretch := A.toEuclideanLin.minimalStretch_pos_iff.2 hA
  rw [condTwo_eq_l2_opNorm_div, one_le_div₀ hσ, ← norm_toContinuousLinearMap_toEuclideanLin]
  exact A.toEuclideanLin.minimalStretch_le_norm

/-- On square matrices, the condition number `κ₂` of a rectangular matrix is the spectral
condition number `‖A‖ ‖A⁻¹‖`. -/
theorem conditionNumber_eq_condTwo (A : Matrix n n 𝕜) :
    TauCeti.conditionNumber A = A.condTwo := by
  rw [conditionNumber_eq_singularValues_div, condTwo_def]

end Rectangular

open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- If `A = V diag(d) V⁻¹` with `V` invertible and `|p(d i)| ≤ M` for every `i`, then the spectral
norm of `p(A)` is at most `κ(V) M`. -/
theorem l2_opNorm_aeval_le_conditionNumber_mul {V : Matrix ι ι 𝕜} (hV : IsUnit V) {d : ι → 𝕜}
    (hA : A = V * diagonal d * V⁻¹) {p : 𝕜[X]} {M : ℝ} (hM : ∀ i, ‖p.eval (d i)‖ ≤ M) :
    ‖aeval A p‖ ≤ TauCeti.conditionNumber V * M := by
  have hp : aeval A p = V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹ := by
    rw [hA]
    simpa only [coe_units_inv, IsUnit.unit_spec] using Matrix.aeval_conj_diagonal (c := d) hV.unit p
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [TauCeti.conditionNumber_def, norm_of_subsingleton]
  have hdiag : ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ ≤ M := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonempty _).2 hM
  rw [hp, TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse]
  calc ‖V * diagonal (fun i ↦ p.eval (d i)) * V⁻¹‖
      ≤ ‖V‖ * ‖(diagonal fun i ↦ p.eval (d i) : Matrix ι ι 𝕜)‖ * ‖V⁻¹‖ := norm_mul₃_le
    _ ≤ ‖V‖ * M * ‖V⁻¹‖ := by gcongr
    _ = ‖V‖ * ‖V⁻¹‖ * M := mul_right_comm _ _ _

end Matrix
