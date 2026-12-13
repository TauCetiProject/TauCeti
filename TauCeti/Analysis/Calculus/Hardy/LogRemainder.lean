/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Divergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Algebra.Support

/-!
# Hardy's inequality with a logarithmic remainder

For a real `C¹` function supported in a compact subset of the punctured ball of radius `R`,
`TauCeti.hardy_log_remainder` strengthens the inverse-square Hardy inequality by adding
`(1/4) ∫ u² / (‖x‖² log²(R / ‖x‖))` on the left. In dimension two this term alone gives a
nontrivial lower bound on the Dirichlet energy.

The vector field form of Hardy's inequality (`TauCeti.hardy_vectorField_le`) bounds the
integral of `(div F - ‖F‖²) u²` by the energy. The choice
`F(x) = (b + 1/(2L)) x / ‖x‖²`, where `b = (n - 2)/2` and `L = log(R / ‖x‖)`, gives both
weights at once. The terms linear in `1/L` cancel, leaving `(b² + 1/(4L²)) / ‖x‖²`.
-/

public section

namespace TauCeti

open MeasureTheory Module

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Vector field form of Hardy's inequality.** The potential `div F - ‖F‖²` gives a lower
bound on the Dirichlet energy of a compactly supported real `C¹` function. The vector field
only needs to be `C¹` at points of the topological support. -/
theorem hardy_vectorField_le {u : E → ℝ} {F : E → E} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hF : ∀ x ∈ tsupport u, ContDiffAt ℝ 1 F x) :
    ∫ x, (LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) - ‖F x‖ ^ 2) * u x ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have hu₂ : ContDiff ℝ 1 (fun x ↦ u x ^ 2) := hu.pow 2
  have hc₂ := hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hs : tsupport (fun x ↦ u x ^ 2) ⊆ tsupport u :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u
  have hFc : ContinuousOn F (tsupport u) := fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hDF : ContinuousOn (fderiv ℝ F) (tsupport u) :=
    fun x hx ↦ ((hF x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have htr : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * u x ^ 2) μ :=
    hu₂.continuous.integrable_smul_of_continuousOn hc₂ hs (continuous_trace.comp_continuousOn hDF)
  have hsq : Integrable (fun x ↦ ‖F x‖ ^ 2 * u x ^ 2) μ :=
    hu₂.continuous.integrable_smul_of_continuousOn hc₂ hs (hFc.norm.pow 2)
  have hdu : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).mono_of_eq_zero fun x hx ↦ by simp [hx])
  have hcross : Integrable (fun x ↦ fderiv ℝ (fun y ↦ u y ^ 2) x (F x)) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport u)
      (((hu₂.continuous_fderiv one_ne_zero).continuousOn.clm_apply hFc).integrableOn_compact
        hc.isCompact) fun x hx ↦ ?_
    simp [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (hs h))]
  -- Integration by parts trades the divergence for the mixed term in the square.
  have hibp := integral_fderiv_apply_eq_neg_integral_trace_mul (μ := μ) hu₂ hc₂
    (F := F) fun x hx ↦ hF x (hs hx)
  simp_rw [sub_mul]
  rw [integral_sub htr hsq, sub_le_iff_le_add, ← neg_eq_iff_eq_neg.mpr hibp, ← integral_neg,
    ← integral_add hdu hsq]
  refine integral_mono hcross.neg (hdu.add hsq) fun x ↦ ?_
  have hd : fderiv ℝ (fun y ↦ u y ^ 2) x (F x) = 2 * u x * fderiv ℝ u x (F x) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  rw [hd]
  calc
    _ ≤ |2 * u x * fderiv ℝ u x (F x)| := neg_le_abs _
    _ ≤ 2 * |u x| * (‖fderiv ℝ u x‖ * ‖F x‖) := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, ← Real.norm_eq_abs (fderiv ℝ u x (F x))]
      gcongr
      exact (fderiv ℝ u x).le_opNorm _
    _ = 2 * ‖fderiv ℝ u x‖ * (‖F x‖ * |u x|) := by ring
    _ ≤ _ := by
      simpa only [mul_pow, sq_abs] using two_mul_le_add_sq ‖fderiv ℝ u x‖ (‖F x‖ * |u x|)

end VectorField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Radial field with the logarithmic correction to the inverse-square Hardy potential. -/
private noncomputable def logHardyField (R : ℝ) (x : E) : E :=
  (((finrank ℝ E : ℝ) - 2) / 2 + 1 / 2 * (Real.log R - Real.log ‖x‖)⁻¹) •
    ‖x‖ ^ (-2 : ℝ) • x

private theorem trace_fderiv_logHardyField_sub_norm_sq {R : ℝ} {x : E} (hx : x ≠ 0)
    (hxR : ‖x‖ < R) :
    LinearMap.trace ℝ E (fderiv ℝ (logHardyField R) x : E →ₗ[ℝ] E) - ‖logHardyField R x‖ ^ 2 =
      (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 / ‖x‖ ^ 2 +
        1 / (4 * (‖x‖ ^ 2 * Real.log (R / ‖x‖) ^ 2)) := by
  have hr := norm_pos_iff.mpr hx
  have hL := sub_pos.mpr (Real.log_lt_log hr hxR)
  unfold logHardyField
  set b := ((finrank ℝ E : ℝ) - 2) / 2
  have hlog := (hasFDerivAt_log_norm_of_ne hx).const_sub (Real.log R)
  have hA := (((hasDerivAt_inv hL.ne').comp_hasFDerivAt x hlog).const_mul (1 / 2)).const_add b
  have hrad := hasFDerivAt_norm_rpow_smul_self_of_ne (-2) hx
  simp only [Function.comp_apply] at hA
  rw [trace_fderiv_smul hA.differentiableAt hrad.differentiableAt, hrad.fderiv,
    trace_rpow_smul_id_add_smulRight, hA.fderiv, Real.log_div (hr.trans hxR).ne' hr.ne']
  simp only [map_smul, smul_apply, neg_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.rpow_neg hr.le,
    Real.rpow_two]
  dsimp [b]
  field_simp
  ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Hardy's inequality with a logarithmic remainder.** For a real `C¹` function supported
inside the ball of radius `R` and vanishing near the origin, the Dirichlet energy controls
both the inverse-square term and the logarithmic correction with coefficient `1/4`.
The measure can be any additive Haar measure. -/
theorem hardy_log_remainder {R : ℝ} {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : (0 : E) ∉ tsupport u) (hR : tsupport u ⊆ Metric.ball 0 R) :
    (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * (∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ) +
        1 / 4 * ∫ x, u x ^ 2 / (‖x‖ ^ 2 * Real.log (R / ‖x‖) ^ 2) ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hc := HasCompactSupport.of_tsupport_subset_ball hR
  have hne {x : E} (hx : x ∈ tsupport u) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hlt {x : E} (hx : x ∈ tsupport u) : ‖x‖ < R := by
    simpa only [Metric.mem_ball, dist_zero_right] using hR hx
  have hF (x : E) (hx : x ∈ tsupport u) : ContDiffAt ℝ 1 (logHardyField R) x := by
    have hr := norm_pos_iff.mpr (hne hx)
    have hL := sub_pos.mpr (Real.log_lt_log hr (hlt hx))
    have hlog : ContDiffAt ℝ 1 (fun y : E ↦ Real.log R - Real.log ‖y‖) x :=
      contDiffAt_const.sub ((contDiffAt_norm ℝ (hne hx)).log hr.ne')
    exact (contDiffAt_const.add (contDiffAt_const.mul (hlog.inv hL.ne'))).smul
      ((contDiffAt_norm_rpow_of_ne (-2) (hne hx)).smul contDiffAt_id)
  -- Each weight is continuous on the support, even though it may be singular elsewhere.
  have hint {g : E → ℝ} (hg : ContinuousOn g (tsupport u)) (hg₀ : ∀ x ∈ tsupport u, g x ≠ 0) :
      Integrable (fun x ↦ u x ^ 2 / g x) μ := by
    simp_rw [div_eq_mul_inv]
    have hu₂ : Continuous (fun x ↦ u x ^ 2) := hu.continuous.pow 2
    exact hu₂.integrable_mul_of_continuousOn
      (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
      (tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u) (hg.inv₀ hg₀)
  have hr (x : E) (hx : x ∈ tsupport u) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (hne hx)
  have hi : Integrable (fun x ↦ u x ^ 2 / ‖x‖ ^ 2) μ :=
    hint (continuous_norm.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hr x hx)
  have hdiv (x : E) (hx : x ∈ tsupport u) : 1 < R / ‖x‖ :=
    (one_lt_div (norm_pos_iff.mpr (hne hx))).mpr (hlt hx)
  have hlog : ContinuousOn (fun x : E ↦ Real.log (R / ‖x‖)) (tsupport u) :=
    (continuousOn_const.div continuous_norm.continuousOn hr).log fun x hx ↦
      (zero_lt_one.trans (hdiv x hx)).ne'
  have hj : Integrable (fun x ↦ u x ^ 2 / (‖x‖ ^ 2 * Real.log (R / ‖x‖) ^ 2)) μ :=
    hint ((continuous_norm.continuousOn.pow 2).mul (hlog.pow 2)) fun x hx ↦
      mul_ne_zero (pow_ne_zero 2 (hr x hx)) (pow_ne_zero 2 (Real.log_pos (hdiv x hx)).ne')
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _)]
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun x ↦ ?_)) (hardy_vectorField_le hu hc hF)
  by_cases hx : x ∈ tsupport u
  · rw [trace_fderiv_logHardyField_sub_norm_sq (hne hx) (hlt hx)]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

end TauCeti
