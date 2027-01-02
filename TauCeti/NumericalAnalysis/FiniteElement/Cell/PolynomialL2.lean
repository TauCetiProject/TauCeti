/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.PolynomialNorm
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# L² pairings of polynomial vector fields on a simplex

By the divergence theorem, the integral of the divergence of a polynomial field over a cell is its
total outward flux (`Affine.Simplex.setIntegral_polyDivergence`).
Green's formula removes the boundary term for fields with zero normal trace.
For fields transported by the cell Jacobian, the mass on the physical cell is
controlled by the reference mass and the cell diameter.
-/

public section

open MeasureTheory Module MvPolynomial Set TauCeti

namespace Affine.Simplex

section

variable {ι : Type*} [Fintype ι] {d : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

local notation "E" => EuclideanSpace ℝ ι
local notation "P" => MvPolynomial ι ℝ

/-- **Divergence theorem for polynomial fields.** The integral of the divergence over a
full-dimensional cell is the total outward flux through its facets. -/
theorem setIntegral_polyDivergence (hE : finrank ℝ E = d) (v : ι → P) :
    ∫ x in K.closedInterior, polynomialEvalₗ ι (polyDivergence v) x =
      ∑ a, ∫ x in (K.faceOpposite a).closedInterior,
        normalComp v (K.facetNormal a) x ∂μHE[d - 1] := by
  have h := K.setIntegral_trace_fderiv_mul_eq_sum_sub hE
    (fun _ _ ↦ (contDiff_toLp_polynomialEvalₗ v).contDiffAt) (φ := fun _ ↦ 1)
    fun _ _ ↦ contDiffAt_const
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner, mul_one] at h
  simpa using h

/-- Against a field of zero normal trace, testing the divergence is the negative of
testing the field against the gradient. -/
theorem polynomialL2_polyDivergence_of_normalComp_eq_zero (hE : finrank ℝ E = d)
    {v : ι → P} (hv : ∀ i, EqOn (normalComp v (K.facetNormal i)) 0
      (K.faceOpposite i).closedInterior) (q : P) :
    K.polynomialL2 (polyDivergence v) q =
      -(∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x *
        polynomialEvalₗ ι (pderiv l q) x) := by
  have hμ : (μHE[d] : Measure E) = volume := by
    rw [← hE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hc : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x) :=
    contDiff_piLp' 2 fun l ↦ (v l).contDiff_polynomialEvalₗ
  have hg := K.setIntegral_trace_fderiv_mul_eq_sum_sub hE (fun _ _ ↦ hc.contDiffAt)
    (fun _ _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt)
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner,
    fderiv_polynomialEvalₗ_apply] at hg
  rw [polynomialL2_apply, hμ, hg,
    Finset.sum_eq_zero (fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [hv i hx]), zero_sub]
  simp_rw [mul_comm (polynomialEvalₗ ι (pderiv _ q) _)]

end

variable {d : ℕ} (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- The squared L² norm of a polynomial field pushed forward by the cell Jacobian
is bounded by its reference mass times the absolute determinant and the squared
Jacobian bound. -/
theorem sum_polynomialL2_le_of_pushforward {v w : Fin d → P}
    (he : ∀ x, WithLp.toLp 2 (fun l ↦ polynomialEvalₗ (Fin d) (w l) (K.cellMap x)) =
      K.cellJacobian (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x)) :
    (∑ l, K.polynomialL2 (w l) (w l)) ≤
      |K.cellJacobian.toContinuousLinearMap.det| * (d * K.cellDiam) ^ 2 *
        ∑ l, (refSimplex d).polynomialL2 (v l) (v l) := by
  rw [sum_polynomialL2_eq_setIntegral_norm_sq, sum_polynomialL2_eq_setIntegral_norm_sq,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, K.setIntegral_closedInterior_eq,
    closedInterior_refSimplex, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let V (x : E) : E := WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x
  have hV : Continuous V := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
    ((v l).contDiff_polynomialEvalₗ (n := 0)).continuous)
  have hV₂ := (refSimplex d).memLp_euclideanHausdorffMeasure_of_continuousOn_closedInterior
    hV.continuousOn 2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, closedInterior_refSimplex] at hV₂
  simp_rw [he]
  exact (memLp_clm_apply_and_integral_norm_sq_le
    (B := fun _ ↦ K.cellJacobian.toContinuousLinearMap) aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun _ ↦ K.norm_cellJacobian_le) hV₂).2

end Affine.Simplex
