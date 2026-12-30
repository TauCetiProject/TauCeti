/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.MeasureTheory.Group.IntegralConvolution
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Measures on the real line with uniformly bounded interval masses

A measure `ν` on `ℝ` whose translates of a fixed interval `[a, b]` all have mass at most `B`
integrates every translate of a function dominated by `C` times the indicator of `[a, b]` to at
most `C * B`. Consequently, convolving such a measure with a finite measure gives a locally
finite measure, even when neither factor is compactly supported. It also bounds the effect of a
perturbation: convolving with a law `ρ` changes the mass of an interval by the masses near its two
ends, plus at most `B` times the mass of `ρ` away from the origin.

For a finite measure `μ` on `ℝ≥0` and a compactly supported continuous `f`, the function
`ψ z = ∫ f (x + z) dμ(x)` need not be compactly supported, but it is integrable against every
such `ν`, and `∫ ψ dν` is the integral of `f` against `μ ∗ ν`. Truncating `μ` to `[0, n]` makes
`ψ` compactly supported and changes `∫ ψ dν` by at most a multiple of `μ (n, ∞)`, uniformly in
`ν`. Consequently, convergence of the integrals of all compactly supported test functions along
measures with uniformly bounded interval masses carries over to `ψ`.

## Main results

* `MeasureTheory.lintegral_comp_add_le_of_le_indicator`: the integral of a translate of a
  function dominated by `C` times the indicator of `[a, b]` is at most `C * B`.
* `MeasureTheory.Measure.isLocallyFiniteMeasure_conv_of_measure_Icc_le`: the convolution of a
  finite measure with a measure of uniformly bounded interval masses is locally finite.
* `MeasureTheory.Measure.measure_Icc_mul_le_conv_Icc`,
  `MeasureTheory.Measure.measureReal_Icc_mul_le_conv_real_Icc` and
  `MeasureTheory.Measure.conv_real_Icc_le_of_forall_measureReal_Icc_le`: the mass of an interval
  under `μ ∗ ρ` against the masses under `μ` of the interval shortened or lengthened by `r`, up to
  the mass of `ρ` outside `[-r, r]`; the last needs the uniform bound for `μ`.
* `MeasureTheory.Measure.abs_measureReal_Icc_sub_mul_le_of_conv`: if `ρ` is a probability measure
  and the masses under `μ ∗ ρ` of the subintervals of `[y - r, y + d + r]` are close to `γ` times
  their lengths, the mass of `[y, y + d]` under `μ` is `d γ` up to an explicit error. Besides the
  error for `μ ∗ ρ`, it has a term `C τ`, where `C` bounds the `μ`-masses of the intervals of length
  `d` and `τ` the mass of `ρ` outside `[-r, r]`, and a term `2 r γ` from the widening by `r`.
* `MeasureTheory.Measure.conv_Icc_le_Iic_mul_of_forall_measure_Icc_le`: on `ℝ≥0`, the mass of an
  interval under `μ ∗ ν` is at most the mass of `μ` up to its right endpoint times a bound for the
  `ν`-masses of all intervals of the same length.
* `MeasureTheory.Measure.conv_Icc_le_mul_of_ae_measure_Icc_le` and
  `MeasureTheory.Measure.conv_Icc_le_add_of_forall_measure_Icc_le`: on `ℝ≥0`, the mass of
  `[x, x + h]` under `μ ∗ ν` is at most the total mass of `μ` times a bound for the `ν`-masses of
  `[x - p, x - p + h]`, for `μ`-almost every `p`; and, splitting according to which factor is at
  least `x / 2`, at most `μ([x / 2, ∞))` times a bound for the `ν`-masses of all intervals of length
  `h`, plus `ν([x / 2, ∞))` times such a bound for `μ`.
* `MeasureTheory.Measure.measureReal_convolutionPower_Icc_le_two_mul` and
  `MeasureTheory.Measure.measureReal_convolutionPower_succ_Icc_le`: the resulting bounds for the
  mass of `[x, x + h]` under a convolution power of a finite measure `G` on `ℝ≥0`, by splitting the
  power into two halves, and by splitting off a term above a level `u`.
* `MeasureTheory.integral_map_coe_conv`: integrating `f` against `μ ∗ ν` is integrating
  `z ↦ ∫ f (x + z) dμ(x)` against `ν`.
* `MeasureTheory.tendsto_integral_integral_comp_add`: convergence of the integrals of compactly
  supported test functions along measures with uniformly bounded interval masses carries over to
  `z ↦ ∫ f (x + z) dμ(x)`.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace MeasureTheory

/-- A function dominated by `C` times the indicator of `[a, b]` has translates whose integrals are
at most `C * B`, when `B` bounds the masses of all translates of `[a, b]`. -/
theorem lintegral_comp_add_le_of_le_indicator {ν : Measure ℝ} {g : ℝ → ℝ≥0∞} {a b : ℝ}
    {C B : ℝ≥0∞} (hg : ∀ y, g y ≤ (Icc a b).indicator (fun _ ↦ C) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (x : ℝ) :
    ∫⁻ z, g (x + z) ∂ν ≤ C * B := by
  calc ∫⁻ z, g (x + z) ∂ν ≤ ∫⁻ z, (Icc (-x + a) (-x + b)).indicator (fun _ ↦ C) z ∂ν := by
        refine lintegral_mono fun z ↦ (hg _).trans_eq ?_
        by_cases hz : z ∈ Icc (-x + a) (-x + b)
        · rw [indicator_of_mem hz, indicator_of_mem (show x + z ∈ Icc a b from
            ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
        · rw [indicator_of_notMem hz, indicator_of_notMem (show x + z ∉ Icc a b from fun h ↦
            hz ⟨by linarith [h.1], by linarith [h.2]⟩)]
    _ = C * ν (Icc (-x + a) (-x + b)) := lintegral_indicator_const measurableSet_Icc C
    _ ≤ C * B := by gcongr; exact hν _

namespace Measure

/-- Convolving a finite measure with a measure whose intervals of a fixed positive length have
uniformly bounded mass gives a locally finite measure. -/
theorem isLocallyFiniteMeasure_conv_of_measure_Icc_le {ρ η : Measure ℝ} [IsFiniteMeasure ρ]
    [SFinite η] {r : ℝ} (hr : 0 < r) {B : ℝ≥0∞} (hη : ∀ c, η (Icc c (c + r)) ≤ B)
    (hB : B ≠ ∞) : IsLocallyFiniteMeasure (ρ ∗ η) := by
  refine ⟨fun x ↦ ⟨Icc (x - r / 2) (x + r / 2), Icc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [← lintegral_indicator_one measurableSet_Icc,
    lintegral_conv (measurable_one.indicator measurableSet_Icc)]
  have hη' (c : ℝ) : η (Icc (c + (x - r / 2)) (c + (x + r / 2))) ≤ B := by
    have := hη (c + (x - r / 2))
    rwa [show c + (x - r / 2) + r = c + (x + r / 2) by ring] at this
  calc ∫⁻ y, ∫⁻ z, (Icc (x - r / 2) (x + r / 2)).indicator 1 (y + z) ∂η ∂ρ
      ≤ ∫⁻ y, 1 * B ∂ρ :=
        lintegral_mono fun y ↦ lintegral_comp_add_le_of_le_indicator (fun _ ↦ le_rfl) hη' y
    _ < ∞ := by
        rw [lintegral_const, one_mul]
        exact ENNReal.mul_lt_top hB.lt_top (measure_lt_top ρ _)

/-- Widening `[a, b]` by `r` on both sides absorbs a perturbation of size at most `r`: if `ρ` is
s-finite, the mass of `[a, b]` under `μ` times the mass of `[-r, r]` under `ρ` is at most the mass
of `[a - r, b + r]` under `μ ∗ ρ`. -/
theorem measure_Icc_mul_le_conv_Icc (μ ρ : Measure ℝ) [SFinite ρ] (a b r : ℝ) :
    μ (Icc a b) * ρ (Icc (-r) r) ≤ (μ ∗ ρ) (Icc (a - r) (b + r)) := by
  rw [sub_eq_add_neg]
  exact (apply_mul_apply_le_conv μ ρ _ _).trans (measure_mono (Icc_add_Icc_subset a b (-r) r))

/-- The bound `MeasureTheory.Measure.measure_Icc_mul_le_conv_Icc` for real-valued masses, when
`ρ` is s-finite and `μ ∗ ρ` is locally finite. -/
theorem measureReal_Icc_mul_le_conv_real_Icc (μ ρ : Measure ℝ) [SFinite ρ]
    [IsLocallyFiniteMeasure (μ ∗ ρ)] (a b r : ℝ) :
    μ.real (Icc a b) * ρ.real (Icc (-r) r) ≤ (μ ∗ ρ).real (Icc (a - r) (b + r)) := by
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono isCompact_Icc.measure_ne_top (measure_Icc_mul_le_conv_Icc μ ρ a b r)

/-- Let `μ` be locally finite, `ρ` finite, and let `C` bound the masses of all translates of
`[a, b]` under `μ`. The mass of `[a, b]` under `μ ∗ ρ` is at most the mass of `[a - r, b + r]` under
`μ` times the mass of `[-r, r]` under `ρ`, plus `C` times the mass of `ρ` outside `[-r, r]`. -/
theorem conv_real_Icc_le_of_forall_measureReal_Icc_le {μ ρ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    [IsFiniteMeasure ρ] {a b C : ℝ} (hμ : ∀ c, μ.real (Icc (c + a) (c + b)) ≤ C) (r : ℝ) :
    (μ ∗ ρ).real (Icc a b) ≤
      μ.real (Icc (a - r) (b + r)) * ρ.real (Icc (-r) r) + C * ρ.real (Icc (-r) r)ᶜ := by
  have hC : 0 ≤ C := measureReal_nonneg.trans (hμ 0)
  have hslice (y : ℝ) : {x | x + y ∈ Icc a b} = Icc (-y + a) (-y + b) := by
    simpa only [neg_add_eq_sub, preimage] using preimage_add_const_Icc y a b
  have key : (μ ∗ ρ) (Icc a b) ≤
      μ (Icc (a - r) (b + r)) * ρ (Icc (-r) r) + ENNReal.ofReal C * ρ (Icc (-r) r)ᶜ := by
    rw [conv_apply_eq_lintegral measurableSet_Icc, ← lintegral_add_compl _ measurableSet_Icc,
      ← setLIntegral_const, ← setLIntegral_const]
    refine add_le_add (setLIntegral_mono measurable_const fun y hy ↦ ?_)
      (lintegral_mono fun y ↦ ?_)
    · rw [hslice]
      exact measure_mono (Icc_subset_Icc (by linarith [hy.2]) (by linarith [hy.1]))
    · rw [hslice, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hμ _)
  refine (ENNReal.toReal_mono (by finiteness) key).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC]
  simp only [measureReal_def]

/-- **Removing the smoothing.** Let `ρ` be a probability law with mass at most `τ` outside
`[-r, r]`, and let `C` bound the `μ`-masses of the intervals of length `d`. If every subinterval
`[u, v]` of `[y - r, y + d + r]` has mass within `κ (v - u)` of `(v - u) γ` under `μ ∗ ρ`, then
`[y, y + d]` has mass within `C τ + 2 r γ + κ (d + 2 r)` of `d γ` under `μ`. The measure `μ` may
be infinite, as long as `μ ∗ ρ` is locally finite. -/
theorem abs_measureReal_Icc_sub_mul_le_of_conv {μ ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    [IsLocallyFiniteMeasure (μ ∗ ρ)] {r τ C κ γ d y : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hρ : ρ.real (Icc (-r) r)ᶜ ≤ τ) (hC : ∀ c, μ.real (Icc c (c + d)) ≤ C)
    (hconv : ∀ u v, u ≤ v → y - r ≤ u → v ≤ y + d + r →
      |(μ ∗ ρ).real (Icc u v) - (v - u) * γ| ≤ κ * (v - u)) :
    |μ.real (Icc y (y + d)) - d * γ| ≤ C * τ + 2 * r * γ + κ * (d + 2 * r) := by
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_conv (nonempty_support (IsProbabilityMeasure.ne_zero ρ))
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
    have h₁ := conv_real_Icc_le_of_forall_measureReal_Icc_le (μ := μ) (ρ := ρ)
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
    have h₁ := measureReal_Icc_mul_le_conv_real_Icc μ ρ y (y + d) r
    have h₃ : M * ρ.real (Icc (-r) r)ᶜ ≤ C * ρ.real (Icc (-r) r)ᶜ := by gcongr; exact hC y
    have h₄ : M = M * ρ.real (Icc (-r) r) + M * ρ.real (Icc (-r) r)ᶜ := by
      rw [← mul_add, hp, mul_one]
    linarith [hwide.2]

/-- The points `q` with `p + q ∈ [x, x + h]` lie in the window `[x - p, x - p + h]`. -/
private theorem setOf_add_mem_Icc_subset (p x h : ℝ≥0) :
    {q | p + q ∈ Icc x (x + h)} ⊆ Icc (x - p) (x - p + h) := by
  rintro q ⟨hxq, hqh⟩
  refine ⟨tsub_le_iff_left.2 hxq, (add_le_add_iff_left p).1 (hqh.trans ?_)⟩
  rw [← add_assoc]
  gcongr
  exact le_add_tsub

/-- On `ℝ≥0`, a uniform window bound for `ν` controls the convolution using only the mass
of `μ` up to the right endpoint of the window. In particular `μ` may have infinite total mass. -/
theorem conv_Icc_le_Iic_mul_of_forall_measure_Icc_le (μ ν : Measure ℝ≥0) {h : ℝ≥0}
    {B : ℝ≥0∞} (hB : ∀ z, ν (Icc z (z + h)) ≤ B) (x : ℝ≥0) :
    (μ ∗ ν) (Icc x (x + h)) ≤ μ (Iic (x + h)) * B := by
  by_cases hν : SFinite ν
  swap
  · simp [conv_eq_zero_of_not_sfinite_right μ hν]
  rw [conv_apply_eq_lintegral_left measurableSet_Icc]
  rw [mul_comm, ← lintegral_indicator_const measurableSet_Iic]
  refine lintegral_mono fun p ↦ ?_
  by_cases hp : p ∈ Iic (x + h)
  · rw [indicator_of_mem hp]
    exact (measure_mono (setOf_add_mem_Icc_subset p x h)).trans (hB _)
  · have hempty : {q : ℝ≥0 | p + q ∈ Icc x (x + h)} = ∅ :=
      eq_empty_of_forall_notMem fun q hq ↦ hp ((le_self_add : p ≤ p + q).trans hq.2)
    rw [hempty, measure_empty]
    exact bot_le

/-- On `ℝ≥0`, if the interval `[x - p, x - p + h]` has `ν`-mass at most `B` for `μ`-almost every
`p`, with truncated subtraction, then `[x, x + h]` has `(μ ∗ ν)`-mass at most `μ univ * B`. -/
theorem conv_Icc_le_mul_of_ae_measure_Icc_le (μ ν : Measure ℝ≥0) {h x : ℝ≥0}
    {B : ℝ≥0∞} (hB : ∀ᵐ p ∂μ, ν (Icc (x - p) (x - p + h)) ≤ B) :
    (μ ∗ ν) (Icc x (x + h)) ≤ μ univ * B := by
  by_cases hν : SFinite ν
  swap
  · simp [conv_eq_zero_of_not_sfinite_right μ hν]
  rw [conv_apply_eq_lintegral_left measurableSet_Icc]
  calc ∫⁻ p, ν {q | p + q ∈ Icc x (x + h)} ∂μ ≤ ∫⁻ _, B ∂μ :=
        lintegral_mono_ae <| hB.mono fun p hp ↦
          (measure_mono (setOf_add_mem_Icc_subset p x h)).trans hp
    _ = μ univ * B := by rw [lintegral_const, mul_comm]

/-- On `ℝ≥0`, if every interval of length `h` has `μ`-mass at most `A` and `ν`-mass at most `B`,
then `(μ ∗ ν)([x, x + h]) ≤ μ([x / 2, ∞)) B + ν([x / 2, ∞)) A`: a sum in `[x, x + h]` has a term at
least `x / 2`, and the other term then lies in an interval of length `h`. -/
theorem conv_Icc_le_add_of_forall_measure_Icc_le (μ ν : Measure ℝ≥0) [SFinite μ]
    {h : ℝ≥0} {A B : ℝ≥0∞} (hA : ∀ z, μ (Icc z (z + h)) ≤ A) (hB : ∀ z, ν (Icc z (z + h)) ≤ B)
    (x : ℝ≥0) :
    (μ ∗ ν) (Icc x (x + h)) ≤ μ (Ici (x / 2)) * B + ν (Ici (x / 2)) * A := by
  by_cases hν : SFinite ν
  swap
  · simp [conv_eq_zero_of_not_sfinite_right μ hν]
  have hpt (p : ℝ≥0) : ν {q | p + q ∈ Icc x (x + h)} ≤
      (Ici (x / 2)).indicator (fun _ ↦ B) p +
        ν.restrict (Ici (x / 2)) {q | p + q ∈ Icc x (x + h)} := by
    by_cases hp : x / 2 ≤ p
    · rw [indicator_of_mem hp]
      exact le_add_right ((measure_mono (setOf_add_mem_Icc_subset p x h)).trans (hB _))
    · rw [indicator_of_notMem hp, zero_add, restrict_apply' measurableSet_Ici]
      refine measure_mono fun q hq ↦ ⟨hq, ?_⟩
      by_contra hq'
      have := add_lt_add (not_le.1 hp) (not_le.1 hq')
      rw [add_halves] at this
      exact this.not_ge hq.1
  rw [conv_apply_eq_lintegral_left measurableSet_Icc]
  calc ∫⁻ p, ν {q | p + q ∈ Icc x (x + h)} ∂μ
      ≤ ∫⁻ p, (Ici (x / 2)).indicator (fun _ ↦ B) p +
          ν.restrict (Ici (x / 2)) {q | p + q ∈ Icc x (x + h)} ∂μ := lintegral_mono hpt
    _ = μ (Ici (x / 2)) * B + (μ ∗ ν.restrict (Ici (x / 2))) (Icc x (x + h)) := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ici),
          lintegral_indicator_const measurableSet_Ici, mul_comm,
          conv_apply_eq_lintegral_left measurableSet_Icc]
    _ ≤ μ (Ici (x / 2)) * B + ν (Ici (x / 2)) * A := by
        rw [conv_comm]
        gcongr
        simpa using conv_Icc_le_mul_of_ae_measure_Icc_le (ν.restrict (Ici (x / 2))) μ
          (.of_forall fun p ↦ hA (x - p))

/-- **Splitting a convolution power into two halves.** Let `G` be a finite measure on `ℝ≥0`. If,
for `j = ⌊n / 2⌋` and for `j = ⌈n / 2⌉`, that is for `2 j ≤ n + 1` and `n ≤ 2 j + 1`, the `j`-th
convolution power of `G` gives every window of length `h` a mass at most `w` and `[x / 2, ∞)` a mass
at most `M`, then the `n`-th gives `[x, x + h]` a mass at most `2 M w`. -/
theorem measureReal_convolutionPower_Icc_le_two_mul (G : Measure ℝ≥0) [IsFiniteMeasure G]
    {h x : ℝ≥0} {w M : ℝ} {n : ℕ}
    (hw : ∀ j, 2 * j ≤ n + 1 → n ≤ 2 * j + 1 →
      ∀ z, (G.convolutionPower j).real (Icc z (z + h)) ≤ w)
    (hM : ∀ j, 2 * j ≤ n + 1 → n ≤ 2 * j + 1 → (G.convolutionPower j).real (Ici (x / 2)) ≤ M) :
    (G.convolutionPower n).real (Icc x (x + h)) ≤ 2 * (M * w) := by
  have hw0 : 0 ≤ w := measureReal_nonneg.trans (hw (n / 2) (by omega) (by omega) 0)
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM (n / 2) (by omega) (by omega))
  have hwe (j : ℕ) (hj : 2 * j ≤ n + 1) (hj' : n ≤ 2 * j + 1) (z : ℝ≥0) :
      G.convolutionPower j (Icc z (z + h)) ≤ ENNReal.ofReal w := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hw j hj hj' z)
  have hMe (j : ℕ) (hj : 2 * j ≤ n + 1) (hj' : n ≤ 2 * j + 1) :
      G.convolutionPower j (Ici (x / 2)) ≤ ENNReal.ofReal M := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hM j hj hj')
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [show n = (n - n / 2) + n / 2 from (Nat.sub_add_cancel (Nat.div_le_self _ 2)).symm,
    convolutionPower_add, two_mul, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hM0]
  refine (conv_Icc_le_add_of_forall_measure_Icc_le _ _ (hwe _ (by omega) (by omega))
    (hwe _ (by omega) (by omega)) x).trans ?_
  gcongr <;> exact hMe _ (by omega) (by omega)

/-- **Splitting off a gap above `u`.** Let `G` be a finite measure on `ℝ≥0`. If the `k`-th
convolution power of `G` gives `[x - p, x - p + h]` a mass at most `B` for `G`-almost every `p > u`,
then the `(k + 1)`-st gives `[x, x + h]` at most the mass which the power of the restriction of `G`
to `[0, u]` gives it, plus `(k + 1) G((u, ∞)) B`. -/
theorem measureReal_convolutionPower_succ_Icc_le (G : Measure ℝ≥0) [IsFiniteMeasure G]
    {h x u : ℝ≥0} {B : ℝ} (k : ℕ)
    (hB : ∀ᵐ p ∂G, u < p → (G.convolutionPower k).real (Icc (x - p) (x - p + h)) ≤ B) :
    (G.convolutionPower (k + 1)).real (Icc x (x + h)) ≤
      ((G.restrict (Iic u)).convolutionPower (k + 1)).real (Icc x (x + h)) +
        ((k + 1 : ℕ) : ℝ) * (G.real (Ioi u) * B) := by
  have hbin := le_iff'.1
    (add_convolutionPower_succ_le (G.restrict (Iic u)) (G.restrict (Iic u)ᶜ) k) (Icc x (x + h))
  rw [restrict_add_restrict_compl measurableSet_Iic, add_apply, smul_apply, smul_eq_mul] at hbin
  have hgap : (G.convolutionPower k ∗ G.restrict (Iic u)ᶜ) (Icc x (x + h)) ≤
      ENNReal.ofReal (G.real (Ioi u) * B) := by
    rw [conv_comm]
    refine (conv_Icc_le_mul_of_ae_measure_Icc_le _ _ (B := ENNReal.ofReal B)
      ((ae_restrict_iff' measurableSet_Iic.compl).2 (hB.mono fun p hp hup ↦ ?_))).trans_eq ?_
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hp (not_le.1 hup))
    · rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, restrict_apply_univ, compl_Iic]
  -- `B` is nonnegative, unless `G` has no mass above `u`.
  have hGB : 0 ≤ G.real (Ioi u) * B := by
    by_cases hG : G (Ioi u) = 0
    · simp [measureReal_def, hG]
    · obtain ⟨p, hp, hpB⟩ := ((frequently_ae_mem_iff.2 hG).and_eventually hB).exists
      exact mul_nonneg measureReal_nonneg (measureReal_nonneg.trans (hpB hp))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((hbin.trans (add_le_add le_rfl (mul_le_mul_right hgap _))).trans_eq ?_)
  rw [ENNReal.ofReal_add measureReal_nonneg (by positivity), ofReal_measureReal,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_succ]

end Measure

section Translate

variable {μ : Measure ℝ≥0} {ν : Measure ℝ} {f : C_c(ℝ, ℝ)} {a b : ℝ} {C : ℝ≥0} {B : ℝ≥0∞}

/-- Integrating `‖f (x + z)‖ₑ` first against a measure `ν` whose translated intervals have mass
at most `B`, then against `μ` over `S`, gives at most `C * B * μ S`. -/
theorem lintegral_lintegral_enorm_comp_add_le
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (S : Set ℝ≥0) :
    ∫⁻ x in S, ∫⁻ z, ‖f (x + z)‖ₑ ∂ν ∂μ ≤ C * B * μ S :=
  calc ∫⁻ x in S, ∫⁻ z, ‖f (x + z)‖ₑ ∂ν ∂μ ≤ ∫⁻ _ in S, (C : ℝ≥0∞) * B ∂μ :=
        lintegral_mono fun x ↦ lintegral_comp_add_le_of_le_indicator hf hν x
    _ = C * B * μ S := setLIntegral_const S _

/-- The part of `x ↦ f (x + z)` integrated over `S` contributes at most `C * B * μ S` to every
integral against a measure whose translated intervals have mass at most `B`. -/
theorem lintegral_enorm_setIntegral_le [IsFiniteMeasure μ] [SFinite ν]
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (S : Set ℝ≥0) :
    ∫⁻ z, ‖∫ x in S, f (x + z) ∂μ‖ₑ ∂ν ≤ C * B * μ S := by
  calc ∫⁻ z, ‖∫ x in S, f (x + z) ∂μ‖ₑ ∂ν ≤ ∫⁻ z, ∫⁻ x in S, ‖f (x + z)‖ₑ ∂μ ∂ν :=
        lintegral_mono fun z ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x in S, ∫⁻ z, ‖f (x + z)‖ₑ ∂ν ∂μ :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ C * B * μ S := lintegral_lintegral_enorm_comp_add_le hf hν S

/-- Integrating the translates of `f` over `S` against a finite measure gives a continuous
function. -/
theorem _root_.CompactlySupportedContinuousMap.continuous_setIntegral_comp_add [IsFiniteMeasure μ]
    (f : C_c(ℝ, ℝ)) (S : Set ℝ≥0) : Continuous fun z : ℝ ↦ ∫ x in S, f (x + z) ∂μ := by
  obtain ⟨D, hD⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
  exact continuous_of_dominated (bound := fun _ ↦ D) (fun z ↦ by fun_prop)
    (fun z ↦ ae_of_all _ fun x ↦ hD _) (integrable_const D) (ae_of_all _ fun x ↦ by fun_prop)

/-- Integrating the translates of `f` over `S` against a finite measure gives a function that is
integrable against every measure whose translated intervals have uniformly bounded mass. -/
theorem integrable_setIntegral_comp_add [IsFiniteMeasure μ] [SFinite ν]
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (hB : B ≠ ∞) (S : Set ℝ≥0) :
    Integrable (fun z : ℝ ↦ ∫ x in S, f (x + z) ∂μ) ν :=
  ⟨(f.continuous_setIntegral_comp_add S).aestronglyMeasurable,
    (lintegral_enorm_setIntegral_le hf hν S).trans_lt (by finiteness)⟩

/-- Integrating against `μ ∗ ν` is integrating `z ↦ ∫ f (x + z) dμ(x)` against `ν`. -/
theorem integral_map_coe_conv [IsFiniteMeasure μ] [SFinite ν]
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (hB : B ≠ ∞) :
    ∫ y, f y ∂(μ.map ((↑) : ℝ≥0 → ℝ) ∗ ν) = ∫ z, ∫ x, f (x + z) ∂μ ∂ν := by
  have hint : Integrable f (ν ∗ μ.map ((↑) : ℝ≥0 → ℝ)) := by
    refine ⟨(map_continuous f).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← Measure.conv_comm, Measure.lintegral_conv (by fun_prop)]
    calc ∫⁻ y, ∫⁻ z, ‖f (y + z)‖ₑ ∂ν ∂μ.map ((↑) : ℝ≥0 → ℝ)
        ≤ ∫⁻ x, ∫⁻ z, ‖f (x + z)‖ₑ ∂ν ∂μ :=
          lintegral_map_le _ measurable_coe_nnreal_real.aemeasurable
      _ ≤ C * B * μ univ := by
          simpa using lintegral_lintegral_enorm_comp_add_le (μ := μ) hf hν univ
      _ < ∞ := by finiteness
  rw [Measure.conv_comm, integral_conv hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [integral_map measurable_coe_nnreal_real.aemeasurable (by fun_prop)]
  simp_rw [add_comm z]

/-- The part of `x ↦ f (x + z)` over `(n, ∞)` is uniformly small: splitting the integral over
`[0, n]` changes the integral against `ν` by at most `C * B * μ (n, ∞)`. -/
theorem dist_integral_setIntegral_Iic_le [IsFiniteMeasure μ] [SFinite ν]
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B) (hB : B ≠ ∞) (n : ℝ≥0) :
    dist (∫ z, ∫ x, f (x + z) ∂μ ∂ν) (∫ z, ∫ x in Iic n, f (x + z) ∂μ ∂ν) ≤
      (C * B * μ (Iic n)ᶜ).toReal := by
  obtain ⟨D, hD⟩ := (map_continuous f).bounded_above_of_compact_support f.hasCompactSupport
  have hsplit (z : ℝ) : ∫ x, f (x + z) ∂μ =
      ∫ x in Iic n, f (x + z) ∂μ + ∫ x in (Iic n)ᶜ, f (x + z) ∂μ :=
    (integral_add_compl measurableSet_Iic
      (.of_bound (by fun_prop) D (ae_of_all _ fun x ↦ hD _))).symm
  simp_rw [hsplit]
  rw [integral_add (integrable_setIntegral_comp_add hf hν hB _)
    (integrable_setIntegral_comp_add hf hν hB _), dist_eq_norm, add_sub_cancel_left,
    ← toReal_eNorm]
  exact ENNReal.toReal_mono (by finiteness) ((eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_setIntegral_le hf hν _))

/-- Restricted to `[0, n]`, the function `z ↦ ∫ f (x + z) dμ(x)` is compactly supported. -/
theorem hasCompactSupport_setIntegral_Iic
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y) (n : ℝ≥0) :
    HasCompactSupport fun z : ℝ ↦ ∫ x in Iic n, f (x + z) ∂μ := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a - n) (b := b)) fun z hz ↦
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  have hnot : (x : ℝ) + z ∉ Icc a b := fun h ↦
    hz ⟨by linarith [h.1, NNReal.coe_le_coe.mpr hx], by linarith [h.2, x.coe_nonneg]⟩
  simpa [hnot] using hf ((x : ℝ) + z)

/-- If the integrals of compactly supported test functions converge along a family of measures
whose translated intervals have uniformly bounded mass, then so do the integrals of
`z ↦ ∫ f (x + z) dμ(x)`, which need not be compactly supported. -/
theorem tendsto_integral_integral_comp_add [IsFiniteMeasure μ] {ι : Type*}
    {l : Filter ι} {ν' : ι → Measure ℝ} [∀ i, SFinite (ν' i)] [SFinite ν]
    (hlim : ∀ g : C_c(ℝ, ℝ), Tendsto (fun i ↦ ∫ x, g x ∂ν' i) l (𝓝 (∫ x, g x ∂ν)))
    (hf : ∀ y, ‖f y‖ₑ ≤ (Icc a b).indicator (fun _ ↦ (C : ℝ≥0∞)) y)
    (hν' : ∀ i c, ν' i (Icc (c + a) (c + b)) ≤ B) (hν : ∀ c, ν (Icc (c + a) (c + b)) ≤ B)
    (hB : B ≠ ∞) :
    Tendsto (fun i ↦ ∫ z, ∫ x, f (x + z) ∂μ ∂ν' i) l (𝓝 (∫ z, ∫ x, f (x + z) ∂μ ∂ν)) := by
  -- The error made by truncating at `n` is at most `e n`, uniformly, and `e n → 0`.
  set e : ℕ → ℝ := fun n ↦ (C * B * μ (Iic (n : ℝ≥0))ᶜ).toReal
  have hinter : ⋂ n : ℕ, (Iic (n : ℝ≥0))ᶜ = ∅ := by
    ext x
    simpa using exists_nat_ge x
  have hμn : Tendsto (fun n : ℕ ↦ μ (Iic (n : ℝ≥0))ᶜ) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ)
      (fun n ↦ measurableSet_Iic.compl.nullMeasurableSet)
      (fun m n hmn ↦ compl_subset_compl.mpr (Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)))
      ⟨0, measure_ne_top μ _⟩
    rwa [hinter, measure_empty] at this
  have he : Tendsto e atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * B) hμn (Or.inr (by finiteness))
    rw [mul_zero] at this
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  -- On `[0, n]` the function is a compactly supported test function.
  let g : C_c(ℝ, ℝ) := ⟨⟨fun z ↦ ∫ x in Iic (n : ℝ≥0), f (x + z) ∂μ,
    f.continuous_setIntegral_comp_add _⟩, hasCompactSupport_setIntegral_Iic hf _⟩
  filter_upwards [Metric.tendsto_nhds.1 (hlim g) (ε / 3) (by positivity)] with i hi
  simp only [g, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk] at hi
  have h1 := dist_integral_setIntegral_Iic_le (μ := μ) hf (hν' i) hB n
  have h2 := dist_integral_setIntegral_Iic_le (μ := μ) hf hν hB n
  rw [dist_comm] at h2
  linarith [dist_triangle4 (∫ z, ∫ x, f (x + z) ∂μ ∂ν' i)
    (∫ z, ∫ x in Iic (n : ℝ≥0), f (x + z) ∂μ ∂ν' i)
    (∫ z, ∫ x in Iic (n : ℝ≥0), f (x + z) ∂μ ∂ν) (∫ z, ∫ x, f (x + z) ∂μ ∂ν)]

end Translate

end MeasureTheory
