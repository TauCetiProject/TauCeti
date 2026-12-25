/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Divergence
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.FDeriv.Indicator
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Vector field form of Hardy's inequality

`ContDiff.hardy_vectorField_le` bounds the integral of `(div F - ‖F‖²) u²` by the Dirichlet
energy of `u`. Integration by parts against `u²` reduces the estimate to a pointwise
bound on the mixed term `-2 u Du(F)`.

`ContDiff.setIntegral_hardy_vectorField_le` is the same inequality for the integrals over a set `s`
on whose frontier `u` vanishes. Then `u²` cut off along `s` is still `C¹`, since `u²` and its
derivative vanish on the frontier, and the integration by parts is against this function. The field
only has to be `C¹` near the part of the support of `u` in the closure of `s`.
-/

public section

open MeasureTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the `C¹` function `u` vanishes on the frontier of `s`, then `u²` cut off along `s` is `C¹`,
with derivative `2 u Du` on `s` and `0` off it. -/
private theorem contDiff_fderiv_indicator_sq {u : E → ℝ} {s : Set E} (hu : ContDiff ℝ 1 u)
    (h0 : ∀ x ∈ frontier s, u x = 0) :
    ContDiff ℝ 1 (s.indicator fun x ↦ u x ^ 2) ∧
      ∀ x, fderiv ℝ (s.indicator fun x ↦ u x ^ 2) x =
        s.indicator (fun x ↦ (2 * u x) • fderiv ℝ u x) x := by
  have hu₂ : ContDiff ℝ 1 fun x ↦ u x ^ 2 := hu.pow 2
  have hd : (fderiv ℝ fun y ↦ u y ^ 2) = fun x ↦ (2 * u x) • fderiv ℝ u x := funext fun x ↦ by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have h₀ (x : E) (hx : x ∈ frontier s) : u x ^ 2 = 0 := by rw [h0 x hx, zero_pow two_ne_zero]
  have h₁ (x : E) (hx : x ∈ frontier s) : fderiv ℝ (fun y ↦ u y ^ 2) x = 0 := by
    simp only [hd, h0 x hx, mul_zero, zero_smul]
  refine ⟨hu₂.indicator_of_fderiv_eq_zero h₀ h₁, fun x ↦ ?_⟩
  rw [((hu₂.differentiable one_ne_zero).hasFDerivAt_indicator h₀ h₁ x).fderiv, hd]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The pointwise bound on the mixed term `-2 a A(v)` for a functional `A` and a vector `v`. -/
private theorem neg_two_mul_smul_apply_le (a : ℝ) (A : E →L[ℝ] ℝ) (v : E) :
    -(((2 * a) • A) v) ≤ ‖A‖ ^ 2 + ‖v‖ ^ 2 * a ^ 2 := by
  calc
    _ ≤ |2 * a * A v| := by simpa using neg_le_abs (2 * a * A v)
    _ ≤ 2 * |a| * (‖A‖ * ‖v‖) := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, ← Real.norm_eq_abs (A v)]
      gcongr
      exact A.le_opNorm _
    _ = 2 * ‖A‖ * (‖v‖ * |a|) := by ring
    _ ≤ _ := by simpa only [mul_pow, sq_abs] using two_mul_le_add_sq ‖A‖ (‖v‖ * |a|)

/-- **Vector field form of Hardy's inequality on a set.** Let `u` be a compactly supported real
`C¹` function vanishing on the frontier of the measurable set `s`. The potential `div F - ‖F‖²`
gives a lower bound on the Dirichlet energy of `u` over `s`. The vector field only needs to be `C¹`
at points of the topological support of `u` in the closure of `s`. -/
theorem ContDiff.setIntegral_hardy_vectorField_le {u : E → ℝ} {F : E → E} {s : Set E}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hs : MeasurableSet s)
    (h0 : ∀ x ∈ frontier s, u x = 0) (hF : ∀ x ∈ tsupport u ∩ closure s, ContDiffAt ℝ 1 F x) :
    ∫ x in s, (LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) - ‖F x‖ ^ 2) * u x ^ 2 ∂μ ≤
      ∫ x in s, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  obtain ⟨hw, hdw⟩ := contDiff_fderiv_indicator_sq hu h0
  set w : E → ℝ := s.indicator fun x ↦ u x ^ 2 with hw_def
  have hK : IsCompact (tsupport u ∩ closure s) := hc.isCompact.inter_right isClosed_closure
  have hwK : tsupport w ⊆ tsupport u ∩ closure s := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    rw [hw_def, Function.mem_support, Set.indicator_apply_ne_zero] at hx
    exact ⟨subset_tsupport u fun h ↦ hx.2 (by simp [h]), subset_closure hx.1⟩
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
  have hFc : ContinuousOn F (tsupport u ∩ closure s) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hDF : ContinuousOn (fderiv ℝ F) (tsupport u ∩ closure s) :=
    fun x hx ↦ ((hF x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have htr : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x) μ :=
    hw.continuous.integrable_smul_of_continuousOn hwc hwK (continuous_trace.comp_continuousOn hDF)
  have hsq : Integrable (fun x ↦ ‖F x‖ ^ 2 * w x) μ :=
    hw.continuous.integrable_smul_of_continuousOn hwc hwK (hFc.norm.pow 2)
  have hdu : Integrable (s.indicator fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    ((hu.continuous_fderiv one_ne_zero).integrable_norm_sq_of_hasCompactSupport
      (hc.fderiv ℝ)).indicator hs
  have hcross : Integrable (fun x ↦ fderiv ℝ w x (F x)) μ :=
    (hFc.integrableOn_compact hK).locallyIntegrableOn.integrable_clm_apply_of_hasCompactSupport
      (hw.continuous_fderiv one_ne_zero).continuousOn (hwc.fderiv ℝ)
      ((tsupport_fderiv_subset ℝ).trans hwK)
  -- Integration by parts trades the divergence for the mixed term in the square.
  have hibp := integral_fderiv_apply_eq_neg_integral_trace_mul (μ := μ) hw hwc
    fun x hx ↦ hF x (hwK hx)
  have hL : (s.indicator fun x ↦
      (LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) - ‖F x‖ ^ 2) * u x ^ 2) =
        fun x ↦ LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x - ‖F x‖ ^ 2 * w x := by
    funext x
    by_cases hx : x ∈ s <;> simp [hw_def, hx, sub_mul]
  rw [← integral_indicator hs, ← integral_indicator hs, hL, integral_sub htr hsq,
    sub_le_iff_le_add, ← neg_eq_iff_eq_neg.mpr hibp, ← integral_neg, ← integral_add hdu hsq]
  refine integral_mono hcross.neg (hdu.add hsq) fun x ↦ ?_
  simp only [hdw]
  by_cases hx : x ∈ s
  · simpa [hw_def, hx] using neg_two_mul_smul_apply_le (u x) (fderiv ℝ u x) (F x)
  · simp [hw_def, hx]

/-- **Vector field form of Hardy's inequality.** The potential `div F - ‖F‖²` gives a lower
bound on the Dirichlet energy of a compactly supported real `C¹` function. The vector field
only needs to be `C¹` at points of the topological support. -/
theorem ContDiff.hardy_vectorField_le {u : E → ℝ} {F : E → E} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hF : ∀ x ∈ tsupport u, ContDiffAt ℝ 1 F x) :
    ∫ x, (LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) - ‖F x‖ ^ 2) * u x ^ 2 ∂μ ≤
      ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
  simpa only [setIntegral_univ] using
    hu.setIntegral_hardy_vectorField_le (μ := μ) hc .univ (by simp) fun x hx ↦ hF x hx.1
