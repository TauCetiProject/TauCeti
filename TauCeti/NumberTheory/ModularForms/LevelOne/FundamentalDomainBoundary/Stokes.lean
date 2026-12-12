/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.Wirtinger.Cycle
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Containment
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Deriv
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Interior
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.VerticalCancel
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Basic

/-!
# Stokes' theorem on the truncated fundamental domain

Let `G : ℂ → ℂ` be real `C¹` on the upper half-plane, of period `1`, and invariant in weight two
under `S`: `G (-1 / z) = z² G z`. Then `G(z) dz` is a one-form on `ℍ` invariant under `SL(2, ℤ)`,
and the complex Green formula on the boundary contour `TauCeti.ModularForm.fdBoundary H` of the
truncated fundamental domain `ModularGroup.truncatedFundamentalDomain H` gives

`∫_{-1/2}^{1/2} G(x + iH) dx = -2i ∫_{𝒟_H} \bar∂G`

for every height `H > 1`. The two verticals of the contour cancel by periodicity
(`TauCeti.ModularForm.intervalIntegral_fdBoundarySegment4_eq_neg_segment1`), and the two halves of
the arc by the `S`-invariance (`TauCeti.ModularForm.intervalIntegral_fdBoundary_arc_eq_zero`), so
only the top edge is left, traversed from right to left; the contour winds `-1` around the
interior of the domain.

If moreover `G` tends to `0` at `i∞`, uniformly for `|Re z| ≤ 1/2`, the integral of `\bar∂G` over
the truncated domain tends to `0` as `H → ∞`. When `\bar∂G = c ψ` for a constant `c ≠ 0` and a
function `ψ ≥ 0`, the integrals of `ψ` increase with `H`, so they all vanish, and `ψ` vanishes on
the interior of the fundamental domain
(`TauCeti.ModularForm.eqOn_zero_of_conjWirtingerDeriv_eq_mul`). This is the analytic step of
Petersson detection of period cocycles: for the integrand built from the Eichler integrals of two
cusp forms, `ψ` is the Petersson density of the first one.

## Main declarations

* `TauCeti.ModularForm.intervalIntegral_fdBoundary_arc_eq_zero`: the arc integral of an
  `S`-invariant one-form vanishes.
* `TauCeti.ModularForm.intervalIntegral_add_mul_I_eq_setIntegral_conjWirtingerDeriv`: Stokes'
  theorem on the truncated fundamental domain.
* `TauCeti.ModularForm.tendsto_setIntegral_conjWirtingerDeriv`: the integral of `\bar∂G` over the
  truncated domain tends to `0` when `G` decays at `i∞`.
* `TauCeti.ModularForm.eqOn_zero_of_conjWirtingerDeriv_eq_mul`: positivity.

## References

* Wiese, *Computational arithmetic of modular forms*, Proposition 6.14, pp. 69–70.
-/

public section

open Complex Filter MeasureTheory Set Function UpperHalfPlane TauCeti.Contour
open scoped Real Interval Topology

namespace TauCeti

namespace ModularForm

/-- The arc integral of a weight-two `S`-invariant one-form vanishes: the reflection
`t ↦ 4 - t` of the arc is `z ↦ -1 / z`, which carries `φ(z) dz` to itself and reverses the
orientation. -/
theorem intervalIntegral_fdBoundary_arc_eq_zero {φ : ℂ → ℂ}
    (hS : ∀ z : ℂ, 0 < z.im → φ (-1 / z) = z ^ 2 * φ z) (H : ℝ) :
    ∫ t in (1 : ℝ)..3, deriv (fdBoundary H) t • φ (fdBoundary H t) = 0 := by
  set g := fun t ↦ deriv (fdBoundary H) t • φ (fdBoundary H t) with hg
  have hrefl : ∀ t ∈ Ioo (1 : ℝ) 3, g (4 - t) = -g t := by
    intro t ht
    have hpos := im_fdBoundary_arc_pos H (Ioo_subset_Icc_self ht)
    have hne : fdBoundary H t ≠ 0 := fun h ↦ by simp [h] at hpos
    simp only [hg, smul_eq_mul, deriv_fdBoundary_four_sub_arc H ht,
      fdBoundary_four_sub_arc H (Ioo_subset_Icc_self ht), hS _ hpos]
    field_simp
  have h1 : ∫ t in (1 : ℝ)..3, g t = ∫ t in (1 : ℝ)..3, g (4 - t) := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  have h2 : ∫ t in (1 : ℝ)..3, g (4 - t) = ∫ t in (1 : ℝ)..3, -g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (3 : ℝ))] with t h3 ht
    rw [uIoc_of_le (by norm_num)] at ht
    exact hrefl t ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using h3)⟩
  rw [intervalIntegral.integral_neg] at h2
  linear_combination (h1.trans h2) / 2

/-- The contour integral of an `SL(2, ℤ)`-invariant one-form along the boundary of the truncated
fundamental domain is the integral along its top edge, from left to right. -/
private theorem intervalIntegral_fdBoundary_eq {G : ℂ → ℂ}
    (hG : ContinuousOn G {z | 0 < z.im}) (hT : Periodic G 1)
    (hS : ∀ z : ℂ, 0 < z.im → G (-1 / z) = z ^ 2 * G z) {H : ℝ} (hH : Real.sqrt 3 / 2 ≤ H) :
    ∫ t in (0 : ℝ)..5, deriv (fdBoundary H) t • G (fdBoundary H t) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), G (x + H * I) := by
  set g := fun t ↦ deriv (fdBoundary H) t • G (fdBoundary H t) with hg
  have hac : AbsolutelyContinuousOnInterval (fdBoundary H) 0 5 :=
    (isPiecewiseC1On_fdBoundary H).absolutelyContinuousOnInterval
  have hint : IntervalIntegrable g volume 0 5 :=
    hac.intervalIntegrable_deriv_smul_comp_of_mapsTo hG fun t _ ↦
      lt_of_lt_of_le (by positivity) (sqrt_three_div_two_le_im_fdBoundary hH)
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 5) :
      IntervalIntegrable g volume a b := hint.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5)]
    exact Icc_subset_Icc ha hb)
  have htop : ∫ t in (4 : ℝ)..5, g t = ∫ x in (-1 / 2 : ℝ)..(1 / 2), G (x + H * I) := by
    have hcongr : ∫ t in (4 : ℝ)..5, g t = ∫ t in (4 : ℝ)..5, G ((t - 9 / 2 : ℝ) + H * I) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      simp only [hg]
      rw [deriv_fdBoundary_of_gt_four ht.1, one_smul, fdBoundary_of_gt_four ht.1,
        fdBoundarySegment5_apply, AffineMap.lineMap_apply_module', Complex.real_smul]
      congr 1
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ G (x + H * I))]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub 0 3 le_rfl (by norm_num)
    (by norm_num)) (hsub 3 5 (by norm_num) (by norm_num) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub 0 1 le_rfl (by norm_num)
    (by norm_num)) (hsub 1 3 (by norm_num) (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (hsub 3 4 (by norm_num) (by norm_num)
    (by norm_num)) (hsub 4 5 (by norm_num) (by norm_num) le_rfl),
    hg, intervalIntegral_fdBoundarySegment4_eq_neg_segment1 H hT,
    intervalIntegral_fdBoundary_arc_eq_zero hS H, ← hg, htop]
  ring

/-- The boundary contour winds `-1` around the points of the open truncated fundamental domain,
which it avoids. -/
private theorem windingNumber_fdBoundary_of_lt {H : ℝ} (hH : 1 < H) {z : ℂ} (hz : 0 < z.im)
    (hiH : z.im < H) (hre : |z.re| < 1 / 2) (hn : 1 < ‖z‖) :
    z ∉ fdBoundary H '' uIcc 0 5 ∧ Contour.windingNumber (fdBoundary H) 0 5 z = -1 :=
  ⟨fun ⟨t, _, ht⟩ ↦ fdBoundary_ne_of_abs_re_lt_half_of_one_lt_norm_of_im_lt hre hn hiH t ht,
    windingNumber_fdBoundary_eq_neg_one_of_interior hH hn hre hz hiH⟩

/-- The boundary contour winds `0` around the points of `ℍ` outside the truncated fundamental
domain and off the unit circle. -/
private theorem windingNumber_fdBoundary_eq_zero {H : ℝ} (hH : 1 < H) {z : ℂ}
    (hn : ‖z‖ ≠ 1) (hD : ¬(z.im ≤ H ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖)) :
    Contour.windingNumber (fdBoundary H) 0 5 z = 0 := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact windingNumber_fdBoundary_eq_zero_of_norm_lt_one hH.le h
  rcases le_or_gt z.im H with hi | hi
  · have hre : 1 / 2 < |z.re| := not_le.mp fun hre ↦ hD ⟨hi, hre, h.le⟩
    rcases lt_abs.mp hre with hr | hr
    · exact windingNumber_fdBoundary_eq_zero_of_half_lt_re (by linarith)
    · exact windingNumber_fdBoundary_eq_zero_of_re_lt_neg_half (by linarith)
  · exact windingNumber_fdBoundary_eq_zero_of_lt_im hH.le hi

/-- Almost everywhere on `ℍ`, the winding weight of the boundary contour is minus the indicator
of the truncated fundamental domain. -/
private theorem ae_windingWeight_fdBoundary_eq {H : ℝ} (hH : 1 < H) (φ : ℂ → ℂ)
    (hac : AbsolutelyContinuousOnInterval (fdBoundary H) 0 5)
    (hcl : fdBoundary H 0 = fdBoundary H 5) :
    ∀ᵐ z ∂(volume.restrict {z : ℂ | 0 < z.im}),
      (Cycle.windingWeight (FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of _ hac hcl))
          z : ℂ) * φ z =
        -((UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H).indicator φ z) := by
  set N : Set ℂ := Metric.sphere 0 1 ∪ {z | z.re = 1 / 2} ∪ {z | z.re = -(1 / 2)} ∪
    {z | z.im = H} with hN
  have hNnull : volume N = 0 := by
    simp only [hN, measure_union_null_iff, Measure.addHaar_sphere, Complex.volume_setOf_re_eq,
      Complex.volume_setOf_im_eq, and_self]
  filter_upwards [ae_restrict_mem (isOpen_lt continuous_const Complex.continuous_im).measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hNnull)] with z (hz : 0 < z.im) hzN
  simp only [hN, mem_union, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, not_or] at hzN
  obtain ⟨⟨⟨hn1, hre1⟩, hre2⟩, hiH⟩ := hzN
  rw [ModularGroup.coe_truncatedFundamentalDomain]
  by_cases hzD : z ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ H ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖}
  · obtain ⟨-, hiH', hre, hnorm⟩ := hzD
    have hre' : |z.re| < 1 / 2 := lt_of_le_of_ne hre fun h ↦ by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h with h | h
      · exact hre1 h
      · exact hre2 h
    obtain ⟨hnot, hw⟩ := windingNumber_fdBoundary_of_lt hH hz (lt_of_le_of_ne hiH' hiH) hre'
      (lt_of_le_of_ne hnorm (Ne.symm hn1))
    rw [Cycle.windingWeight_eq_of_notMem _ (by rwa [Cycle.trace_of_raw]),
      indicator_of_mem (show z ∈ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ H ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖} from
        ⟨hz.le, hiH', hre, hnorm⟩), Cycle.windingNumber_of_raw, hw]
    simp
  · rw [indicator_of_notMem hzD]
    by_cases hmem : z ∈ fdBoundary H '' uIcc 0 5
    · rw [Cycle.windingWeight_eq_zero_of_mem _ (by rwa [Cycle.trace_of_raw])]
      simp
    · rw [Cycle.windingWeight_eq_of_notMem _ (by rwa [Cycle.trace_of_raw]),
        Cycle.windingNumber_of_raw, windingNumber_fdBoundary_eq_zero hH hn1 fun h ↦ hzD ⟨hz.le, h⟩]
      simp

/-- **Stokes' theorem on the truncated fundamental domain.** For `G` real `C¹` on `ℍ`, of
period `1` and invariant in weight two under `S`, the integral of `G` along the top edge of the
truncated fundamental domain is `-2i` times the integral of `\bar∂G` over the domain. -/
theorem intervalIntegral_add_mul_I_eq_setIntegral_conjWirtingerDeriv
    {G : ℂ → ℂ} (hG : ContDiffOn ℝ 1 G {z | 0 < z.im}) (hT : Periodic G 1)
    (hS : ∀ z : ℂ, 0 < z.im → G (-1 / z) = z ^ 2 * G z) {H : ℝ} (hH : 1 < H) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), G (x + H * I) =
      -(2 * I) * ∫ z in UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H,
        conjWirtingerDeriv G z 1 := by
  set U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have h32 : Real.sqrt 3 / 2 ≤ H := sqrt_three_div_two_lt_one.le.trans hH.le
  have hac := (isPiecewiseC1On_fdBoundary H).absolutelyContinuousOnInterval
  have hcl : fdBoundary H 0 = fdBoundary H 5 := (fdBoundary_closed H).symm
  set C : Cycle := FreeAddCommGroup.of (AbsolutelyContinuousClosedCurve.of _ hac hcl) with hC
  have hIn : C.IsIn U := (Cycle.isIn_of_raw_iff _ hac hcl U).mpr fun t _ ↦
    lt_of_lt_of_le (by positivity) (sqrt_three_div_two_le_im_fdBoundary h32)
  have hnull : C.IsNullHomologous U := Cycle.isNullHomologous_iff.mpr fun z hz ↦ by
    rw [hC, Cycle.windingNumber_of_raw]
    exact windingNumber_fdBoundary_eq_zero_of_im_lt h32
      (lt_of_le_of_lt (not_lt.mp hz) (by positivity))
  have hgreen := C.integral_eq_two_mul_I_mul_integral_windingWeight_conjWirtingerDeriv hU hIn
    hnull hG
  have hD : MeasurableSet (UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H) :=
    ((ModularGroup.isCompact_truncatedFundamentalDomain H).image
      UpperHalfPlane.continuous_coe).isClosed.measurableSet
  have hDU : UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H ⊆ U := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  rw [hC, Cycle.integral_of_raw, intervalIntegral_fdBoundary_eq hG.continuousOn hT hS h32,
    integral_congr_ae (ae_windingWeight_fdBoundary_eq hH _ hac hcl), integral_neg,
    setIntegral_indicator hD, inter_eq_self_of_subset_right hDU] at hgreen
  rw [hgreen]
  ring

/-- If `G` tends to `0` at `i∞` uniformly for `|Re z| ≤ 1/2`, the integral of `\bar∂G` over the
truncated fundamental domain of height `H` tends to `0` as `H → ∞`. -/
theorem tendsto_setIntegral_conjWirtingerDeriv {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 1 G {z | 0 < z.im}) (hT : Periodic G 1)
    (hS : ∀ z : ℂ, 0 < z.im → G (-1 / z) = z ^ 2 * G z)
    (hG0 : Tendsto (fun τ : ℍ ↦ G τ) (atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc (-1 / 2) (1 / 2)})
      (𝓝 0)) :
    Tendsto (fun H ↦ ∫ z in UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H,
      conjWirtingerDeriv G z 1) atTop (𝓝 0) := by
  have htop : Tendsto (fun H : ℝ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2), G (x + H * I)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    have h1 := Metric.tendsto_nhds.mp hG0 (ε / 2) (half_pos hε)
    rw [Filter.Eventually, mem_inf_principal, UpperHalfPlane.atImInfty_mem] at h1
    obtain ⟨A, hA⟩ := h1
    refine ⟨max A 1, fun H hH ↦ ?_⟩
    have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_of_max_le_right hH)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (f := fun x : ℝ ↦ G (x + H * I)) (a := -1 / 2) (b := 1 / 2) fun x hx ↦ by
        rw [uIoc_of_le (by norm_num)] at hx
        have him : 0 < ((x : ℂ) + H * I).im := by simpa using hH0
        have h2 := hA (ofComplex (x + H * I))
          (by simpa [ofComplex_apply_of_im_pos him] using le_of_max_le_left hH)
          (by simpa [ofComplex_apply_of_im_pos him] using Ioc_subset_Icc_self hx)
        have h3 : dist (G (ofComplex (x + H * I))) 0 < ε / 2 := h2
        simpa [ofComplex_apply_of_im_pos him, dist_zero_right] using h3.le
    rw [dist_zero_right]
    refine hb.trans_lt ?_
    norm_num
    linarith
  have h := htop.const_mul (-(2 * I))⁻¹
  rw [mul_zero] at h
  refine h.congr' ((eventually_gt_atTop 1).mono fun H hH ↦ ?_)
  rw [intervalIntegral_add_mul_I_eq_setIntegral_conjWirtingerDeriv hG hT hS hH, ← mul_assoc,
    inv_mul_cancel₀ (by simp), one_mul]

/-- **Positivity.** If `\bar∂G = c ψ` on `ℍ` for a constant `c ≠ 0` and a function `ψ ≥ 0`, where
`G` satisfies the hypotheses of `TauCeti.ModularForm.tendsto_setIntegral_conjWirtingerDeriv`, then
`ψ` vanishes on the interior of the fundamental domain. Since `G` is `C¹`, `ψ` is continuous. -/
theorem eqOn_zero_of_conjWirtingerDeriv_eq_mul {G : ℂ → ℂ}
    (hG : ContDiffOn ℝ 1 G {z | 0 < z.im}) (hT : Periodic G 1)
    (hS : ∀ z : ℂ, 0 < z.im → G (-1 / z) = z ^ 2 * G z)
    (hG0 : Tendsto (fun τ : ℍ ↦ G τ) (atImInfty ⊓ 𝓟 {τ : ℍ | τ.re ∈ Icc (-1 / 2) (1 / 2)})
      (𝓝 0))
    {c : ℂ} (hc : c ≠ 0) {ψ : ℂ → ℝ} (hψ0 : ∀ z : ℂ, 0 < z.im → 0 ≤ ψ z)
    (hdbar : ∀ z : ℂ, 0 < z.im → conjWirtingerDeriv G z 1 = c * ψ z) :
    EqOn ψ 0 {z | 0 < z.im ∧ |z.re| < 1 / 2 ∧ 1 < ‖z‖} := by
  have hψ : ContinuousOn ψ {z | 0 < z.im} := by
    have h1 : ContinuousOn (fun z ↦ conjWirtingerDeriv G z 1) {z : ℂ | 0 < z.im} := fun z hz ↦
      ((hG.contDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
        ).conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt.continuousWithinAt
    refine (Complex.continuous_re.comp_continuousOn
      ((continuousOn_const (c := c⁻¹)).mul h1)).congr fun z hz ↦ ?_
    rw [Function.comp_apply, Pi.mul_apply, hdbar z hz, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
      Complex.ofReal_re]
  set D : ℝ → Set ℂ := fun H ↦ UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain H
  have hDc (H : ℝ) : IsCompact (D H) :=
    (ModularGroup.isCompact_truncatedFundamentalDomain H).image UpperHalfPlane.continuous_coe
  have hDU (H : ℝ) : D H ⊆ {z | 0 < z.im} := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  have hint (H : ℝ) : IntegrableOn ψ (D H) := (hψ.mono (hDU H)).integrableOn_compact (hDc H)
  have hnonneg (H : ℝ) : 0 ≤ᵐ[volume.restrict (D H)] ψ :=
    (ae_restrict_iff' (hDc H).isClosed.measurableSet).mpr
      (ae_of_all _ fun z hz ↦ hψ0 z (hDU H hz))
  have hmono : Monotone fun H ↦ ∫ z in D H, ψ z := fun H H' hHH' ↦
    setIntegral_mono_set (hint H') (hnonneg H') (Eventually.of_forall
      (image_mono (s := ModularGroup.truncatedFundamentalDomain H)
        (t := ModularGroup.truncatedFundamentalDomain H') fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hHH'⟩))
  have hlim : Tendsto (fun H ↦ ∫ z in D H, ψ z) atTop (𝓝 0) := by
    have h := (tendsto_setIntegral_conjWirtingerDeriv hG hT hS hG0).const_mul c⁻¹
    rw [mul_zero] at h
    have h' : Tendsto (fun H ↦ ((∫ z in D H, ψ z : ℝ) : ℂ)) atTop (𝓝 0) := h.congr fun H ↦ by
      rw [setIntegral_congr_fun (hDc H).isClosed.measurableSet fun z hz ↦ hdbar z (hDU H hz),
        integral_const_mul, integral_complex_ofReal, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h'
  intro z hz
  have hzero : ∫ w in D (z.im + 1), ψ w = 0 :=
    le_antisymm (hmono.ge_of_tendsto hlim _) (integral_nonneg_of_ae (hnonneg _))
  have hae : ψ =ᵐ[volume.restrict (D (z.im + 1))] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (hnonneg _) (hint _)).mp hzero
  set W : Set ℂ := {w | 0 < w.im ∧ w.im < z.im + 1 ∧ |w.re| < 1 / 2 ∧ 1 < ‖w‖} with hW
  have hWo : IsOpen W := by
    simp only [hW, Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop)
      (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))))
  have hWD : W ⊆ D (z.im + 1) := by
    change W ⊆ UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain _
    rw [ModularGroup.coe_truncatedFundamentalDomain]
    exact fun w hw ↦ ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hWD hae) hWo
    (hψ.mono fun w hw ↦ hw.1) continuousOn_const ⟨hz.1, lt_add_one _, hz.2⟩

end ModularForm

end TauCeti
