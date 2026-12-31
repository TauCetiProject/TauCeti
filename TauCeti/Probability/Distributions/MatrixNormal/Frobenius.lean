/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.Transport
import TauCeti.Probability.RandomMatrix.Frobenius

/-!
# The mean squared Frobenius norm of a matrix normal matrix

For a matrix normal matrix `X` with mean `M`, row covariance `U` and column covariance `V`,
`E ‖X‖_F² = ‖M‖_F² + tr U * tr V`. If the mean is zero and the columns are independent with
covariance `S`, then `E ‖X * T‖_F² = tr S * E ‖T‖_F²` for every random matrix `T` that is
independent of `X`. The latter identity uses the convention that a nonintegrable function has
integral zero. A finite second moment of `T` suffices for integrability of the product square.

## Main results

* `Matrix.integrable_frobenius_norm_sq_matrixNormalMeasure`,
  `Matrix.integral_frobenius_norm_sq_matrixNormalMeasure`: integrability and mean of
  the squared Frobenius norm of a matrix normal matrix.
* `ProbabilityTheory.IndepFun.integrable_frobenius_norm_mul_sq_matrixNormal`,
  `ProbabilityTheory.IndepFun.integral_frobenius_norm_mul_sq_matrixNormal`: integrability and mean
  of `‖X * T‖_F²` for `T` independent of a centred matrix normal `X` with independent columns.
  The integrability result assumes `E ‖T‖_F²` is finite.

## References

* A. K. Gupta and D. K. Nagar, *Matrix Variate Distributions*, Chapman & Hall/CRC, 2000,
  chapter 2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti.Probability

variable {ι κ ι' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [DecidableEq ι] [DecidableEq κ]

/-- The squared Frobenius norm of a matrix normal matrix is integrable. This includes the
point-mass fallback. -/
theorem _root_.Matrix.integrable_frobenius_norm_sq_matrixNormalMeasure
    (M : Matrix ι κ ℝ) (U : Matrix ι ι ℝ)
    (V : Matrix κ κ ℝ) : Integrable (fun X ↦ ‖X‖ ^ 2) (matrixNormalMeasure M U V) := by
  exact integrable_frobenius_norm_sq (X := id)
    (fun i j ↦ memLp_apply_matrixNormalMeasure M U V i j 2)

/-- **The mean squared Frobenius norm of a matrix normal matrix.** For positive semidefinite
covariances `U` and `V`, `E ‖X‖_F² = ‖M‖_F² + tr U * tr V`. -/
theorem _root_.Matrix.integral_frobenius_norm_sq_matrixNormalMeasure
    (M : Matrix ι κ ℝ) {U : Matrix ι ι ℝ}
    {V : Matrix κ κ ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    ∫ X, ‖X‖ ^ 2 ∂matrixNormalMeasure M U V = ‖M‖ ^ 2 + U.trace * V.trace := by
  have hint (i : ι) (j : κ) : Integrable (fun X : Matrix ι κ ℝ ↦ X i j ^ 2)
      (matrixNormalMeasure M U V) := (memLp_apply_matrixNormalMeasure M U V i j 2).integrable_sq
  have hentry (i : ι) (j : κ) :
      ∫ X, X i j ^ 2 ∂matrixNormalMeasure M U V = M i j ^ 2 + U i i * V j j := by
    have hlaw : HasLaw (fun X : Matrix ι κ ℝ ↦ X i j)
        (gaussianReal (M i j) (U i i * V j j).toNNReal) (matrixNormalMeasure M U V) :=
      HasLaw.id.matrixNormal_apply hU hV i j
    rw [hlaw.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (mul_nonneg hU.diag_nonneg hV.diag_nonneg), add_comm]
  simp only [Matrix.frobenius_norm_sq_eq_sum_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, hentry, Finset.sum_add_distrib,
    Matrix.trace, Matrix.diag, Finset.sum_mul_sum]

section Mul

variable {S : Matrix ι ι ℝ}

private theorem map_mul_matrixNormalMeasure_zero_one [DecidableEq ι']
    (T : Matrix κ ι' ℝ) : (matrixNormalMeasure (0 : Matrix ι κ ℝ) S 1).map (fun X ↦ X * T) =
      matrixNormalMeasure 0 S (Tᵀ * T) := by
  by_cases hS : S.PosSemidef
  · simpa using map_mul_mul_add_matrixNormalMeasure (0 : Matrix ι κ ℝ) hS Matrix.PosSemidef.one
      (1 : Matrix ι ι ℝ) T 0
  · rw [matrixNormalMeasure_of_not_posSemidef _ (fun h ↦ hS h.1),
      matrixNormalMeasure_of_not_posSemidef _ (fun h ↦ hS h.1),
      Measure.map_dirac, Matrix.zero_mul]

private theorem integrable_frobenius_norm_mul_sq (T : Matrix κ ι' ℝ) :
    Integrable (fun X : Matrix ι κ ℝ ↦ ‖X * T‖ ^ 2) (matrixNormalMeasure 0 S 1) := by
  classical
  have h := Matrix.integrable_frobenius_norm_sq_matrixNormalMeasure (0 : Matrix ι ι' ℝ) S (Tᵀ * T)
  rw [← map_mul_matrixNormalMeasure_zero_one (S := S) T] at h
  exact h.comp_measurable (by fun_prop : Continuous fun X : Matrix ι κ ℝ ↦ X * T).measurable

private theorem integral_frobenius_norm_mul_sq (hS : S.PosSemidef) (T : Matrix κ ι' ℝ) :
    ∫ X : Matrix ι κ ℝ, ‖X * T‖ ^ 2 ∂matrixNormalMeasure 0 S 1 = S.trace * ‖T‖ ^ 2 := by
  classical
  have hT : (Tᵀ * T).trace = ‖T‖ ^ 2 := by simpa using Matrix.re_trace_conjTranspose_mul_self T
  have hmeas := (by fun_prop : Continuous fun X : Matrix ι κ ℝ ↦ X * T).measurable
  have h := Matrix.integral_frobenius_norm_sq_matrixNormalMeasure (0 : Matrix ι ι' ℝ) hS
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self T : (Tᵀ * T).PosSemidef)
  rw [← map_mul_matrixNormalMeasure_zero_one (S := S) T,
    integral_map hmeas.aemeasurable (by fun_prop), hT] at h
  simpa using h

private theorem integrable_frobenius_norm_mul_sq_prod_iff (hS : S.PosSemidef)
    {ν : Measure (Matrix κ ι' ℝ)} :
    Integrable (fun p : Matrix κ ι' ℝ × Matrix ι κ ℝ ↦ ‖p.2 * p.1‖ ^ 2)
      (ν.prod (matrixNormalMeasure 0 S 1)) ↔ Integrable (fun T ↦ S.trace * ‖T‖ ^ 2) ν := by
  rw [integrable_prod_iff (f := fun p : Matrix κ ι' ℝ × Matrix ι κ ℝ ↦ ‖p.2 * p.1‖ ^ 2)
    (measurable_frobenius_norm_mul_sq.comp measurable_swap).aestronglyMeasurable]
  simp only [norm_pow, norm_norm, integral_frobenius_norm_mul_sq hS]
  exact and_iff_right (.of_forall (integrable_frobenius_norm_mul_sq (S := S)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → Matrix ι κ ℝ}
  {T : Ω → Matrix κ ι' ℝ}

/-- If `X` is a centred matrix normal matrix with independent columns of covariance `S`, and `T` is
independent of `X` with `‖T‖_F²` integrable, then `‖X * T‖_F²` is integrable. This includes the
point-mass fallback for `X`. -/
theorem _root_.ProbabilityTheory.IndepFun.integrable_frobenius_norm_mul_sq_matrixNormal
    (hind : IndepFun X T P) (hX : HasLaw X (matrixNormalMeasure 0 S 1) P)
    (hT : AEMeasurable T P) (hT2 : Integrable (fun ω ↦ ‖T ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖X ω * T ω‖ ^ 2) P := by
  have := hX.isProbabilityMeasure
  by_cases hS : S.PosSemidef
  · have hν : Integrable (fun T ↦ ‖T‖ ^ 2) (P.map T) :=
      (integrable_map_measure (by fun_prop) hT).2 hT2
    have h := (integrable_frobenius_norm_mul_sq_prod_iff (ι := ι) hS).2 (hν.const_mul S.trace)
    rw [← hX.map_eq, ← hind.symm.map_prod_eq_prod_map_map hT hX.aemeasurable] at h
    exact h.comp_aemeasurable (hT.prodMk hX.aemeasurable)
  · rw [matrixNormalMeasure_of_not_posSemidef _ (fun h ↦ hS h.1)] at hX
    exact (integrable_zero Ω ℝ P).congr (hX.ae_eq_of_dirac.mono fun ω hω ↦ by
      simp [show X ω = 0 from hω])

/-- **The mean squared Frobenius norm of a Gaussian matrix times an independent matrix.** If `X` is
a centred matrix normal matrix with independent columns of covariance `S`, and `T` is independent
of `X`, then `E ‖X * T‖_F² = tr S * E ‖T‖_F²`. For nonintegrable functions the integral is
zero by convention. -/
theorem _root_.ProbabilityTheory.IndepFun.integral_frobenius_norm_mul_sq_matrixNormal
    (hind : IndepFun X T P) (hS : S.PosSemidef) (hX : HasLaw X (matrixNormalMeasure 0 S 1) P)
    (hT : AEMeasurable T P) :
    ∫ ω, ‖X ω * T ω‖ ^ 2 ∂P = S.trace * ∫ ω, ‖T ω‖ ^ 2 ∂P := by
  have := hX.isProbabilityMeasure
  rw [← integral_map (φ := T) (f := fun T ↦ ‖T‖ ^ 2) hT (by fun_prop),
    ← integral_map (φ := fun ω ↦ (T ω, X ω))
      (f := fun p ↦ ‖p.2 * p.1‖ ^ 2) (hT.prodMk hX.aemeasurable)
      (measurable_frobenius_norm_mul_sq.comp measurable_swap).aestronglyMeasurable,
    hind.symm.map_prod_eq_prod_map_map hT hX.aemeasurable, hX.map_eq, ← integral_const_mul]
  have hi := integrable_frobenius_norm_mul_sq_prod_iff (ν := P.map T) hS
  by_cases h : Integrable (fun T ↦ S.trace * ‖T‖ ^ 2) (P.map T)
  · rw [integral_prod _ (hi.2 h)]
    simp only [integral_frobenius_norm_mul_sq hS]
  · rw [integral_undef h, integral_undef (hi.not.2 h)]

end Mul

end TauCeti.Probability
