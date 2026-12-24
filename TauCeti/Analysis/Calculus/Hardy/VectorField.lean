/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Algebra.Support

/-!
# Vector field form of Hardy's inequality

`ContDiff.hardy_vectorField_le` bounds the integral of `(div F - ‖F‖²) u²` by the Dirichlet
energy of `u`. Integration by parts against `u²` reduces the estimate to a pointwise
bound on the mixed term `-2 u Du(F)`.
-/

public section

open MeasureTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Vector field form of Hardy's inequality.** The potential `div F - ‖F‖²` gives a lower
bound on the Dirichlet energy of a compactly supported real `C¹` function. The vector field
only needs to be `C¹` at points of the topological support. -/
theorem ContDiff.hardy_vectorField_le {u : E → ℝ} {F : E → E} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hF : ∀ x ∈ tsupport u, ContDiffAt ℝ 1 F x) :
    ∫ x, (LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) - ‖F x‖ ^ 2) * u x ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  have hu₂ : ContDiff ℝ 1 (fun x ↦ u x ^ 2) := hu.pow 2
  have hc₂ := hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have hs : tsupport (fun x ↦ u x ^ 2) ⊆ tsupport u :=
    tsupport_pow_subset u two_ne_zero
  have hFc : ContinuousOn F (tsupport u) := fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hDF : ContinuousOn (fderiv ℝ F) (tsupport u) :=
    fun x hx ↦ ((hF x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have htr : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * u x ^ 2) μ :=
    hu₂.continuous.integrable_smul_of_continuousOn hc₂ hs (continuous_trace.comp_continuousOn hDF)
  have hsq : Integrable (fun x ↦ ‖F x‖ ^ 2 * u x ^ 2) μ :=
    hu₂.continuous.integrable_smul_of_continuousOn hc₂ hs (hFc.norm.pow 2)
  have hdu : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    (hu.continuous_fderiv one_ne_zero).integrable_norm_sq_of_hasCompactSupport (hc.fderiv ℝ)
  have hcross : Integrable (fun x ↦ fderiv ℝ (fun y ↦ u y ^ 2) x (F x)) μ :=
    (hFc.integrableOn_compact hc.isCompact).locallyIntegrableOn
      |>.integrable_clm_apply_of_hasCompactSupport
        (hu₂.continuous_fderiv one_ne_zero).continuousOn (hc₂.fderiv ℝ)
        ((tsupport_fderiv_subset ℝ).trans hs)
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
