/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Esseen
import TauCeti.Probability.Distributions.Polya

/-!
# Interval probabilities from characteristic functions

Let `ρ i` be finite measures on `ℝ`, for instance the laws of the partial sums `Sₙ` of a sequence
of random variables, let `a i → ∞` be scales and `b i` centres, and let `μ i` be the image of
`ρ i` under `x ↦ (x - b i) / a i`. Weak convergence of `μ i` controls the `ρ i`-mass of intervals
of length comparable with `a i`. This file gives a criterion for the masses of intervals of
*bounded* length: if, for every `T > 0`, the characteristic function of `μ i` cut off to
`(-T a i, T a i]` converges in `L¹` to an integrable characteristic function `ψ` of a measure `ν`,
then

`a i * ρ i [x, x + h] - h g ((x - b i) / a i) → 0`

uniformly in `x` and in bounded `h ≥ 0`, where `g` is the continuous density of `ν` given by
Fourier inversion, `MeasureTheory.Measure.charFunDensity`. The characteristic functions of
`μ i` need not be integrable, and `ρ i` need not have a density. For `ν = 0` the conclusion is that
`a i * ρ i [x, x + h] → 0` uniformly.

This is the analytic half of Stone's local limit theorem. The probabilistic half checks the
hypothesis on the characteristic functions; see `TauCeti.Probability.localLimit_nonlattice` for
independent identically distributed summands at the scale `√n`.

## Proof

Convolve `μ i` with the Pólya law of parameter `L = T a i`, whose characteristic function is the
triangle `(1 - |t| / L)⁺`. The smoothed measure has an integrable characteristic function, supported
in `[-L, L]` and close to `ψ` in `L¹`, so by inversion its density is uniformly close to `g`. Since
`g` is uniformly continuous and bounded, the smoothed mass of an interval of length `h / a i` is
close to `h / a i` times the value of `g` at its left endpoint.

It remains to undo the smoothing. The Pólya law of parameter `T a i` puts mass at most `4 / (π T s)`
outside `[-s / a i, s / a i]`, and by Esseen's concentration inequality every interval of length
`H / a i` has `μ i`-mass at most `C / a i`. Comparing `[y, y + h / a i]` with the intervals
lengthened and shortened by `s / a i`, the error at the scale `a i` is at most a constant times
`1 / (T s) + s`, plus a term that tends to `0`; choose `s` small and then `T` large. The uniform
bound from Esseen's inequality replaces the passage to subsequences of the classical proofs.

## Main results

* `TauCeti.Probability.eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le`: the criterion.

## References

* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.5.4 and its proof
  (pp. 164–166), for smoothing with the Pólya law.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Real

namespace TauCeti.Probability

variable {ι : Type*} {l : Filter ι} {ν : Measure ℝ} {a : ι → ℝ}

/-! ### Smoothing with the Pólya law -/

/-- The distance between a characteristic function cut off at `L` and an integrable function is
integrable. -/
private theorem integrable_norm_indicator_charFun_sub (μ : Measure ℝ) {ψ : ℝ → ℂ}
    (hψ : Integrable ψ) (L : ℝ) :
    Integrable fun t ↦ ‖(Ioc (-L) L).indicator (charFun μ) t - ψ t‖ :=
  ((TauCeti.continuous_charFun_of_opensMeasurableSpace.integrableOn_Ioc.integrable_indicator
    measurableSet_Ioc).sub hψ).norm

/-- The distance in `L¹` between `ψ` and the characteristic function of the smoothed measure is at
most its distance to the characteristic function of `μ` cut off at `L`, plus the part of `ψ`
removed by the triangle. -/
private theorem integral_norm_charFun_conv_polyaMeasure_sub_le (μ : Measure ℝ)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) {L : ℝ} (hL : 0 < L) :
    ∫ t, ‖charFun (μ ∗ polyaMeasure L) t - ψ t‖ ≤
      (∫ t, ‖(Ioc (-L) L).indicator (charFun μ) t - ψ t‖) +
        ∫ t, min 1 (|t| / L) * ‖ψ t‖ := by
  have hcutoff := integrable_norm_indicator_charFun_sub μ hψ L
  have hint : Integrable fun t ↦ min 1 (|t| / L) * ‖ψ t‖ :=
    hψ.norm.bdd_mul (c := 1) (by fun_prop) (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _)
  rw [← integral_add hcutoff hint]
  refine integral_mono ((integrable_charFun_conv_polyaMeasure μ L).sub hψ).norm
    (hcutoff.add hint) fun t ↦ ?_
  -- With `w = (1 - |t| / L)⁺`, the smoothed function is `w` times the one cut off at `L`.
  have hcut : charFun (μ ∗ polyaMeasure L) t =
      (max 0 (1 - |t| / L) : ℝ) * (Ioc (-L) L).indicator (charFun μ) t := by
    rw [TauCeti.charFun_conv_of_isFiniteMeasure_right, ← charFun_polyaMeasure hL, mul_comm]
    by_cases ht : t ∈ Ioc (-L) L
    · rw [indicator_of_mem ht]
    · have hLt : L ≤ |t| := by
        by_contra! h
        exact ht (Ioo_subset_Ioc_self (abs_lt.1 h))
      rw [charFun_polyaMeasure_of_le_abs hLt, zero_mul, zero_mul]
  have hmin : min 1 (|t| / L) = 1 - max 0 (1 - |t| / L) := by
    rw [← min_sub_sub_left, sub_zero, sub_sub_cancel]
  have hw : 0 ≤ min 1 (|t| / L) := by positivity
  rw [hmin] at hw ⊢
  set w := max 0 (1 - |t| / L)
  set z := (Ioc (-L) L).indicator (charFun μ) t
  have hw₀ : 0 ≤ w := le_max_left _ _
  have hsplit : (w : ℂ) * z - ψ t = w * (z - ψ t) - ((1 - w : ℝ) : ℂ) * ψ t := by
    push_cast
    ring
  simp only [hcut, hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw,
    Real.norm_of_nonneg hw₀]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_nonneg.1 hw)

/-- **Smoothing at the scale `T a i` keeps `L¹` convergence.** If the characteristic functions of
the measures `μ i`, cut off at `T a i`, converge in `L¹` to an integrable function `ψ`, so do those
of the measures smoothed by the Pólya law of parameter `T a i`. -/
private theorem tendsto_integral_norm_charFun_conv_polyaMeasure_sub {μ : ι → Measure ℝ}
    {ψ : ℝ → ℂ} {T : ℝ} (ha : Tendsto a l atTop) (hψ : Integrable ψ)
    (hlim : Tendsto (fun i ↦
      ∫ t, ‖(Ioc (-(T * a i)) (T * a i)).indicator (charFun (μ i)) t - ψ t‖) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ t, ‖charFun (μ i ∗ polyaMeasure (T * a i)) t - ψ t‖) l (𝓝 0) := by
  rcases le_or_gt T 0 with hT | hT
  · -- For `T ≤ 0` the smoothing law is the zero measure and the window is empty.
    refine hlim.congr' ?_
    filter_upwards [ha.eventually_ge_atTop 0] with i hai
    have hTa : T * a i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hT hai
    simp [polyaMeasure_of_nonpos hTa, Ioc_eq_empty (show ¬ -(T * a i) < T * a i by linarith)]
  -- The part of `ψ` removed by the triangle `(1 - |t| / L)⁺`, which is `1 - min 1 (|t| / L)`.
  have hmin : Tendsto (fun L ↦ ∫ t, min 1 (|t| / L) * ‖ψ t‖) atTop (𝓝 0) := by
    have key := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun (L : ℝ) t ↦ min 1 (|t| / L) * ‖ψ t‖) (f := fun _ ↦ (0 : ℝ))
      (fun t ↦ ‖ψ t‖) (.of_forall fun L ↦ ?_) ?_ hψ.norm (.of_forall fun t ↦ ?_)
    · simpa using key
    · exact (by fun_prop : Continuous fun t : ℝ ↦ min 1 (|t| / L)).aestronglyMeasurable.mul
        hψ.1.norm
    · filter_upwards [eventually_ge_atTop 0] with L hL
      refine .of_forall fun t ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
    · have h : Tendsto (fun L : ℝ ↦ |t| / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min h).mul_const ‖ψ t‖
  have hsum := hlim.add (hmin.comp (ha.const_mul_atTop hT))
  rw [add_zero] at hsum
  refine squeeze_zero' (.of_forall fun i ↦ by positivity) ?_ hsum
  filter_upwards [ha.eventually_gt_atTop 0] with i hai
  exact integral_norm_charFun_conv_polyaMeasure_sub_le (μ i) hψ (mul_pos hT hai)

/-! ### The criterion for normalized measures -/

variable {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]

/-- **A uniform bound for the masses of short intervals.** If the characteristic functions of the
measures `μ i`, cut off at `T a i` for each `T > 0`, converge in `L¹` to an integrable function,
then the intervals of length `H / a i` have `μ i`-mass at most `C / a i`. -/
private theorem exists_eventually_mul_measureReal_Icc_le {ψ : ℝ → ℂ} (ha : Tendsto a l atTop)
    (hψ : Integrable ψ) (hlim : ∀ T > 0, Tendsto (fun i ↦
      ∫ t, ‖(Ioc (-(T * a i)) (T * a i)).indicator (charFun (μ i)) t - ψ t‖) l (𝓝 0))
    (H : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ i in l, ∀ c, a i * (μ i).real (Icc c (c + H / a i)) ≤ C := by
  -- Esseen's inequality on balls of radius `(T a i)⁻¹`, with `2 / T > H`.
  set T := 2 / (|H| + 1)
  have hT : 0 < T := by positivity
  refine ⟨(24 / 23) ^ 2 * T⁻¹ * (1 + ∫ t, ‖ψ t‖), by positivity, ?_⟩
  filter_upwards [ha.eventually_gt_atTop 0,
    (hlim T hT).eventually (ge_mem_nhds one_pos)] with i hai hi c
  have hTa : 0 < T * a i := by positivity
  have hcutoff := integrable_norm_indicator_charFun_sub (μ i) hψ (T * a i)
  have hint : ∫ t in -(T * a i)..T * a i, ‖charFun (μ i) t‖ ≤ 1 + ∫ t, ‖ψ t‖ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    simp_rw [← norm_indicator_eq_indicator_norm]
    refine le_trans ?_ (add_le_add_left hi _)
    rw [← integral_add hcutoff hψ.norm]
    exact integral_mono_of_nonneg (.of_forall fun t ↦ norm_nonneg _) (hcutoff.add hψ.norm)
      (.of_forall fun t ↦ norm_le_norm_sub_add _ _)
  have hball : Icc c (c + H / a i) ⊆ Metric.closedBall (c + H / a i / 2) (T * a i)⁻¹ := by
    have hr : H / a i / 2 ≤ (T * a i)⁻¹ := by
      rw [show (T * a i)⁻¹ = (|H| + 1) / a i / 2 by simp only [T]; field_simp]
      gcongr
      linarith [le_abs_self H]
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hE := measureReal_closedBall_le_integral_norm_charFun (μ := μ i) (c + H / a i / 2)
    (inv_pos.2 hTa)
  rw [inv_inv] at hE
  calc a i * (μ i).real (Icc c (c + H / a i))
      ≤ a i * ((24 / 23) ^ 2 * (T * a i)⁻¹ * (1 + ∫ t, ‖ψ t‖)) := by
        gcongr
        exact (measureReal_mono hball).trans (hE.trans (by gcongr))
    _ = (24 / 23) ^ 2 * T⁻¹ * (1 + ∫ t, ‖ψ t‖) := by field_simp

/-- **Removing the smoothing.** Let `ρ` be a probability law with mass at most `τ` outside
`[-r, r]`, and let `C` bound the `μ`-masses of the intervals of length `d`. If every subinterval
`[u, v]` of `[y - r, y + d + r]` has mass within `κ (v - u)` of `(v - u) γ` under `μ ∗ ρ`, then
`[y, y + d]` has mass within `C τ + 2 r γ + κ (d + 2 r)` of `d γ` under `μ`. -/
private theorem abs_measureReal_Icc_sub_mul_le_of_conv {μ ρ : Measure ℝ} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ρ] {r τ C κ γ d y : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hρ : ρ.real (Icc (-r) r)ᶜ ≤ τ) (hC : ∀ c, μ.real (Icc c (c + d)) ≤ C)
    (hconv : ∀ u v, u ≤ v → y - r ≤ u → v ≤ y + d + r →
      |(μ ∗ ρ).real (Icc u v) - (v - u) * γ| ≤ κ * (v - u)) :
    |μ.real (Icc y (y + d)) - d * γ| ≤ C * τ + 2 * r * γ + κ * (d + 2 * r) := by
  have hC₀ : 0 ≤ C := measureReal_nonneg.trans (hC 0)
  have hτ : C * ρ.real (Icc (-r) r)ᶜ ≤ C * τ := by gcongr
  have hτ₀ : 0 ≤ C * τ := (mul_nonneg hC₀ measureReal_nonneg).trans hτ
  have hp := probReal_add_probReal_compl (μ := ρ) (measurableSet_Icc (a := -r) (b := r))
  set M := μ.real (Icc y (y + d))
  have hM₀ : 0 ≤ M := measureReal_nonneg
  have hwide := abs_le.1 (hconv (y - r) (y + d + r) (by linarith) le_rfl le_rfl)
  have hκ : 0 ≤ κ * (d + 2 * r) := by linarith [hwide.1.trans hwide.2]
  refine abs_le.2 ⟨?_, ?_⟩
  · -- Lower bound: shorten the interval by `r` on both sides, if it is long enough.
    rcases lt_or_ge d (2 * r) with hdr | hdr
    · have hnonneg : 0 ≤ (d + 2 * r) * (γ + κ) := by
        linarith [hwide.2, measureReal_nonneg (μ := μ ∗ ρ) (s := Icc (y - r) (y + d + r))]
      rcases le_total 0 γ with hγ | hγ
      · linarith [mul_le_mul_of_nonneg_right hdr.le hγ]
      · linarith [mul_nonneg hd (neg_nonneg.2 hγ)]
    have h₁ := Measure.conv_real_Icc_le_of_forall_measureReal_Icc_le (μ := μ) (ρ := ρ)
      (a := y + r) (b := y + d - r) (C := C)
      (fun c ↦ (measureReal_mono (Icc_subset_Icc le_rfl (by linarith))).trans (hC (c + (y + r)))) r
    rw [add_sub_cancel_right, sub_add_cancel] at h₁
    have h₂ := (abs_le.1 (hconv (y + r) (y + d - r) (by linarith) (by linarith) (by linarith))).1
    have h₃ : M * ρ.real (Icc (-r) r) ≤ M := mul_le_of_le_one_right hM₀ measureReal_le_one
    have h₄ : 0 ≤ κ * r := by
      rcases hr.eq_or_lt with rfl | hr
      · simp
      · exact mul_nonneg (nonneg_of_mul_nonneg_left hκ (by linarith)) hr.le
    linarith
  · -- Upper bound: lengthen the interval by `r` on both sides.
    have h₁ := Measure.measureReal_Icc_mul_le_conv_real_Icc μ ρ y (y + d) r
    have h₃ : M * ρ.real (Icc (-r) r)ᶜ ≤ C * ρ.real (Icc (-r) r)ᶜ := by gcongr; exact hC y
    have h₄ : M = M * ρ.real (Icc (-r) r) + M * ρ.real (Icc (-r) r)ᶜ := by
      rw [← mul_add, hp, mul_one]
    linarith [hwide.2]

/-- The error of the local approximation at the scale `A`: if the characteristic function of
`μ` smoothed by the Pólya law of parameter `T A` is within `2 π κ` of that of `ν` in `L¹`, the
density of `ν` is at most `G` and oscillates by at most `κ` over distances `(H + s) / A`, and the
intervals of length `H / A` have `μ`-mass at most `C / A`, then the error on intervals of length
`h / A` with `0 ≤ h ≤ H` is at most `C (4 / (π T s)) + 2 s G + 2 κ (H + 2 s)`. -/
private theorem abs_mul_measureReal_Icc_sub_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hν : Integrable (charFun ν)) {A s T H κ G C : ℝ} (hA : 0 < A) (hs : 0 < s) (hT : 0 < T)
    (hκ : (2 * π)⁻¹ * ∫ t, ‖charFun (μ ∗ polyaMeasure (T * A)) t - charFun ν t‖ ≤ κ)
    (hosc : ∀ x y, |x - y| ≤ (H + s) / A → |ν.charFunDensity x - ν.charFunDensity y| ≤ κ)
    (hG : ∀ x, ν.charFunDensity x ≤ G)
    (hC : ∀ c, A * μ.real (Icc c (c + H / A)) ≤ C) {h : ℝ} (hh : h ∈ Icc 0 H) (y : ℝ) :
    |A * μ.real (Icc y (y + h / A)) - h * ν.charFunDensity y| ≤
      C * (4 / (π * T * s)) + 2 * s * G + 2 * κ * (H + 2 * s) := by
  obtain ⟨hh₀, hhH⟩ := hh
  have := isProbabilityMeasure_polyaMeasure (mul_pos hT hA)
  have hr : 0 < s / A := by positivity
  have hκ₀ : 0 ≤ κ := le_trans (by positivity) hκ
  -- The smoothing law gives mass at most `4 / (π T s)` to the complement of `[-s / A, s / A]`.
  have hρ : (polyaMeasure (T * A)).real (Icc (-(s / A)) (s / A))ᶜ ≤ 4 / (π * T * s) :=
    (measureReal_polyaMeasure_compl_Icc_le (mul_pos hT hA).le hr).trans_eq (by field_simp)
  have key := abs_measureReal_Icc_sub_mul_le_of_conv (μ := μ) (ρ := polyaMeasure (T * A))
    (C := C / A) (κ := κ + κ) (γ := ν.charFunDensity y) (y := y) hr.le (d := h / A)
    (by positivity) hρ
    (fun c ↦ by
      rw [le_div_iff₀' hA]
      refine le_trans ?_ (hC c)
      gcongr
      finiteness) fun u v huv hu hv ↦ by
    have hHs : h / A + s / A ≤ (H + s) / A := by rw [← add_div]; gcongr
    have hhA : 0 ≤ h / A := by positivity
    have h₁ : |(μ ∗ polyaMeasure (T * A)).real (Icc u v) - ∫ x in u..v, ν.charFunDensity x| ≤
        κ * (v - u) :=
      (Measure.abs_measureReal_Icc_sub_integral_charFunDensity_le
        (integrable_charFun_conv_polyaMeasure μ (T * A)) hν huv).trans
          (mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 huv))
    have h₂ : |(v - u) * ν.charFunDensity y - ∫ x in u..v, ν.charFunDensity x| ≤ κ * (v - u) := by
      have := TauCeti.intervalIntegral.norm_sub_smul_sub_integral_le (C := κ)
        (c := ν.charFunDensity y) (Measure.continuous_charFunDensity.intervalIntegrable u v)
        fun x hx ↦ by
          rw [uIoc_of_le huv] at hx
          exact hosc y x (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      rwa [abs_of_nonneg (sub_nonneg.2 huv), Real.norm_eq_abs, smul_eq_mul] at this
    rw [abs_sub_comm] at h₂
    linarith [abs_sub_le ((μ ∗ polyaMeasure (T * A)).real (Icc u v))
      (∫ x in u..v, ν.charFunDensity x) ((v - u) * ν.charFunDensity y)]
  have hscale : A * μ.real (Icc y (y + h / A)) - h * ν.charFunDensity y =
      A * (μ.real (Icc y (y + h / A)) - h / A * ν.charFunDensity y) := by field_simp
  rw [hscale, abs_mul, abs_of_pos hA]
  calc _ ≤ A * (C / A * (4 / (π * T * s)) + 2 * (s / A) * ν.charFunDensity y +
        (κ + κ) * (h / A + 2 * (s / A))) := by gcongr
    _ = C * (4 / (π * T * s)) + 2 * s * ν.charFunDensity y + 2 * κ * (h + 2 * s) := by
        field_simp
        ring
    _ ≤ _ := by gcongr; exact hG y

/-- The criterion for normalized measures: the intervals are `[y, y + h / a i]`. -/
private theorem eventually_abs_mul_measureReal_Icc_div_sub_le (ha : Tendsto a l atTop)
    (hν : Integrable (charFun ν)) (hlim : ∀ T > 0, Tendsto (fun i ↦
      ∫ t, ‖(Ioc (-(T * a i)) (T * a i)).indicator (charFun (μ i)) t - charFun ν t‖) l (𝓝 0))
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y, ∀ h ∈ Icc 0 H,
      |a i * (μ i).real (Icc y (y + h / a i)) - h * ν.charFunDensity y| ≤ ε := by
  rcases lt_or_ge H 0 with hH | hH
  · exact .of_forall fun i y h hh ↦ absurd (hh.1.trans hh.2) hH.not_ge
  set G := (2 * π)⁻¹ * ∫ t, ‖charFun ν t‖
  have hG₀ : 0 ≤ G := by positivity
  obtain ⟨C, hC₀, hC⟩ := exists_eventually_mul_measureReal_Icc_le ha hν hlim H
  -- Fix the slack `s`, then the bandwidth `T`, then the tolerance `κ`.
  set s := ε / (6 * (G + 1)) with hs_def
  have hs : 0 < s := by positivity
  set T := 12 * (C + 1) / (π * s * ε) with hT_def
  have hT : 0 < T := by positivity
  set κ := ε / (6 * (H + 2 * s)) with hκ_def
  have hκ : 0 < κ := by positivity
  have hsmooth : Tendsto (fun i ↦ (2 * π)⁻¹ *
      ∫ t, ‖charFun (μ i ∗ polyaMeasure (T * a i)) t - charFun ν t‖) l (𝓝 0) := by
    simpa using
      (tendsto_integral_norm_charFun_conv_polyaMeasure_sub ha hν (hlim T hT)).const_mul (2 * π)⁻¹
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuous_iff.1
    (Measure.uniformContinuous_charFunDensity (μ := ν)) κ hκ
  filter_upwards [ha.eventually_gt_atTop 0, hC, hsmooth.eventually (ge_mem_nhds hκ),
    (tendsto_const_nhds.div_atTop ha : Tendsto (fun i ↦ (H + s) / a i) l (𝓝 0)).eventually
      (gt_mem_nhds hδ)] with i hai hCi hκi hδi y h hh
  refine (abs_mul_measureReal_Icc_sub_le (μ i) hν hai hs hT hκi
    (fun x y hxy ↦ (hosc (hxy.trans_lt hδi)).le) (ν.charFunDensity_le) hCi hh y).trans ?_
  have h₁ : C * (4 / (π * T * s)) ≤ ε / 3 := by
    have h : C * (4 / (π * T * s)) = ε / 3 * (C / (C + 1)) := by
      rw [hT_def]
      field_simp
      ring
    rw [h]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h₂ : 2 * s * G ≤ ε / 3 := by
    have h : 2 * s * G = ε / 3 * (G / (G + 1)) := by
      rw [hs_def]
      field_simp
      ring
    rw [h]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h₃ : 2 * κ * (H + 2 * s) = ε / 3 := by
    rw [hκ_def]
    field_simp
    ring
  linarith

/-- **Interval probabilities from characteristic functions.** Let `ρ i` be finite measures on `ℝ`,
such as the laws of partial sums, let `a i → ∞` be scales and `b i` centres, and let `ν` have an
integrable characteristic function. Suppose that for every `T > 0` the characteristic functions of
the images of `ρ i` under `x ↦ (x - b i) / a i`, cut off to `(-T a i, T a i]`, converge to that of
`ν` in `L¹`. Then `a i * ρ i [x, x + h] - h g ((x - b i) / a i) → 0`, where `g` is the inversion
density of `ν`, uniformly in `x` and in `h` in bounded subsets of `[0, ∞)`. -/
theorem eventually_abs_mul_measureReal_Icc_sub_charFunDensity_le {ρ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (ρ i)] {b : ι → ℝ} (ha : Tendsto a l atTop)
    (hν : Integrable (charFun ν))
    (hlim : ∀ T > 0, Tendsto (fun i ↦ ∫ t, ‖(Ioc (-(T * a i)) (T * a i)).indicator
      (charFun ((ρ i).map fun x ↦ (x - b i) / a i)) t - charFun ν t‖) l (𝓝 0))
    (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x, ∀ h ∈ Icc 0 H,
      |a i * (ρ i).real (Icc x (x + h)) - h * ν.charFunDensity ((x - b i) / a i)| ≤ ε := by
  filter_upwards [eventually_abs_mul_measureReal_Icc_div_sub_le ha hν hlim H hε,
    ha.eventually_gt_atTop 0] with i hi hai x h hh
  have hpre : (fun z ↦ (z - b i) / a i) ⁻¹' Icc ((x - b i) / a i) ((x - b i) / a i + h / a i) =
      Icc x (x + h) := by
    ext z
    rw [mem_preimage, ← add_div, mem_Icc, mem_Icc, div_le_div_iff_of_pos_right hai,
      div_le_div_iff_of_pos_right hai]
    constructor <;> rintro ⟨h₂, h₃⟩ <;> constructor <;> linarith
  have h₁ := hi ((x - b i) / a i) h hh
  rwa [map_measureReal_apply (by fun_prop) measurableSet_Icc, hpre] at h₁

end TauCeti.Probability
