/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.CompactlySupported

/-!
# Continuity of integrals with parameters in the measure and in the function

Let `l b` be measures on a locally compact space `X`, indexed by a topological space `B`, such that
the integral of every nonnegative compactly supported continuous function is finite and depends
continuously on `b`. Then the integral of a function `f (x, y)` with a parameter `y`, whose support
in `x` stays in a compact set, depends continuously on `(b, y)`.

Such an inner integral is then integrated over `y` against a fixed locally finite measure `μ`. For a
function `Φ (b, y)` that is continuous, has finite values and vanishes when `y` is off a compact
set, this second integral is finite and continuous in `b`.

## Main results

* `TauCeti.continuous_lintegral_prodMk`: the integral of `f (·, y)` against `l b` is continuous in
  `(b, y)`, and `TauCeti.lintegral_prodMk_lt_top`: it is finite.
* `TauCeti.lintegral_eq_ofReal_setIntegral`: a continuous function with finite values that vanishes
  off a compact set `K` has as integral the real integral over `K`.
* `TauCeti.lintegral_lt_top_of_forall_notMem_eq_zero`: a continuous function with finite values that
  vanishes off a compact set has finite integral.
* `TauCeti.continuous_lintegral_of_forall_notMem_eq_zero`: the integral of `Φ (b, ·)` against a
  fixed measure is continuous in `b`.
* `TauCeti.integrable_of_forall_lintegral_lt_top`: a continuous function of compact support is
  integrable against each `l b`.
* `TauCeti.continuous_integral_of_continuous_lintegral`: the integral of a continuous real or
  complex (`RCLike`) function of compact support against `l b` is continuous in `b`.

## References

`TauCeti.continuous_integral_of_continuous_lintegral` generalises
`New.Floors.Place.IsDisintegration.continuous_integral`, in
`src/New/Spanning/Frames/FiberMeasures.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), from disintegrations to every family of measures continuous against `C_c(X, ℝ≥0)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace TauCeti

/-- If `g ≤ g' + ε χ`, and `g'` and `χ` have finite integrals, then the integrals satisfy the same
inequality as real numbers. -/
private theorem toReal_lintegral_le_add {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} {g g' χ : C_c(X, ℝ≥0)} {ε : ℝ≥0}
    (hg' : ∫⁻ x, g' x ∂m < ∞) (hχ : ∫⁻ x, χ x ∂m < ∞) (h : ∀ x, g x ≤ g' x + ε * χ x) :
    (∫⁻ x, g x ∂m).toReal ≤ (∫⁻ x, g' x ∂m).toReal + ε * (∫⁻ x, χ x ∂m).toReal := by
  have h' : ∫⁻ x, g x ∂m ≤ ∫⁻ x, g' x ∂m + ε * ∫⁻ x, χ x ∂m := by
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
    exact lintegral_mono fun x ↦ (ENNReal.coe_le_coe.2 (h x)).trans_eq
      (by rw [ENNReal.coe_add, ENNReal.coe_mul])
  have h_mul : (ε : ℝ≥0∞) * ∫⁻ x, χ x ∂m ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hχ.ne
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hg'.ne, h_mul⟩) h'
  rwa [ENNReal.toReal_add hg'.ne h_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at this

/-- Let `f : X × Y → ℝ≥0` be continuous and zero outside `K × Y`, with `K` compact. Then the
functions `f (·, y)` are continuous with compact support. -/
private theorem exists_compactlySupported_prodMk {X Y : Type*} [TopologicalSpace X] [R1Space X]
    [TopologicalSpace Y] {f : X × Y → ℝ≥0} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hfK : ∀ x ∉ K, ∀ y, f (x, y) = 0) : ∃ g : Y → C_c(X, ℝ≥0), ∀ y x, g y x = f (x, y) :=
  ⟨fun y ↦ ⟨⟨fun x ↦ f (x, y), by fun_prop⟩, .intro hK fun x hx ↦ hfK x hx y⟩,
    fun _ _ ↦ by rw [CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]⟩

/-- Let the integrals of nonnegative compactly supported continuous functions against `m` be finite.
For `f : X × Y → ℝ≥0` continuous and zero outside `K × Y`, with `K` compact, the integral of
`f (·, y)` against `m` is finite. -/
theorem lintegral_prodMk_lt_top {X Y : Type*} [TopologicalSpace X] [R1Space X] [MeasurableSpace X]
    [TopologicalSpace Y] {m : Measure X} (h_top : ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂m < ∞)
    {f : X × Y → ℝ≥0} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hfK : ∀ x ∉ K, ∀ y, f (x, y) = 0) (y : Y) : ∫⁻ x, f (x, y) ∂m < ∞ := by
  obtain ⟨g, hg⟩ := exists_compactlySupported_prodMk hf hK hfK
  simpa only [hg] using h_top (g y)

/-- Let the integrals of nonnegative compactly supported continuous functions against `l b` be
finite and continuous in `b`. For `f : X × Y → ℝ≥0` continuous and zero outside `K × Y`, with `K`
compact, the integral of `f (·, y)` against `l b` is continuous in `(b, y)`. -/
theorem continuous_lintegral_prodMk {X Y B : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [R1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] {l : B → Measure X}
    (h_top : ∀ (f : C_c(X, ℝ≥0)) (b : B), ∫⁻ x, f x ∂l b < ∞)
    (h_cont : ∀ f : C_c(X, ℝ≥0), Continuous fun b ↦ ∫⁻ x, f x ∂l b)
    {f : X × Y → ℝ≥0} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hfK : ∀ x ∉ K, ∀ y, f (x, y) = 0) :
    Continuous fun p : B × Y ↦ ∫⁻ x, f (x, p.2) ∂l p.1 := by
  -- the functions `f (·, y)`, and a function `χ` equal to `1` on `K`
  obtain ⟨g, hg⟩ := exists_compactlySupported_prodMk hf hK hfK
  obtain ⟨φ, hφ_one, hφ_comp, -, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χ : C_c(X, ℝ≥0) :=
    ⟨⟨fun x ↦ (φ x).toNNReal, by fun_prop⟩,
      HasCompactSupport.comp_left (g := Real.toNNReal) hφ_comp Real.toNNReal_zero⟩
  have hχ {x : X} (hx : x ∈ K) : χ x = 1 := by simp [χ, hφ_one hx]
  -- all integrals are finite, so it suffices to treat them as real numbers
  let I (b : B) (y : Y) : ℝ := (∫⁻ x, g y x ∂l b).toReal
  let C (b : B) : ℝ := (∫⁻ x, χ x ∂l b).toReal
  have hI (y : Y) : Continuous fun b ↦ I b y :=
    ENNReal.continuousOn_toReal.comp_continuous (h_cont (g y)) fun b ↦ (h_top (g y) b).ne
  have hC : Continuous C :=
    ENNReal.continuousOn_toReal.comp_continuous (h_cont χ) fun b ↦ (h_top χ b).ne
  suffices h : Continuous fun p : B × Y ↦ I p.1 p.2 from
    (ENNReal.continuous_ofReal.comp h).congr fun p ↦ by
      simpa only [I, Function.comp_apply, hg] using ENNReal.ofReal_toReal (h_top (g p.2) p.1).ne
  -- if `f (·, y)` and `f (·, y')` differ by at most `ε`, then their integrals by at most `ε C b`
  have h_le {ε : ℝ≥0} {y y' : Y} (h : ∀ x ∈ K, f (x, y) ≤ f (x, y') + ε) (b : B) :
      I b y ≤ I b y' + ε * C b :=
    toReal_lintegral_le_add (h_top (g y') b) (h_top χ b) fun x ↦ by
      by_cases hx : x ∈ K
      · simpa only [hg, hχ hx, mul_one] using h x hx
      · simp only [hg, hfK x hx y, zero_le]
  refine continuous_iff_continuousAt.2 fun ⟨b₀, y₀⟩ ↦ Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  have : 0 ≤ C b₀ := ENNReal.toReal_nonneg
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ε * (C b₀ + 1) = δ / 2 :=
    ⟨⟨δ / 2 / (C b₀ + 1), by positivity⟩,
      NNReal.coe_pos.1 (show (0 : ℝ) < δ / 2 / (C b₀ + 1) by positivity),
      div_mul_cancel₀ _ (by positivity)⟩
  -- `f (·, y)` is uniformly close to `f (·, y₀)` on `K`
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod (f := fun y x ↦ f (x, y))
    (hf.comp continuous_swap).continuousOn (mem_univ y₀)
    (Metric.dist_mem_uniformity (NNReal.coe_pos.2 hε))
  rw [nhdsWithin_univ] at hv
  have h_b : ∀ᶠ b in 𝓝 b₀, C b < C b₀ + 1 ∧ dist (I b y₀) (I b₀ y₀) < δ / 2 :=
    (hC.tendsto b₀ |>.eventually_lt_const (lt_add_one _)).and
      (Metric.tendsto_nhds.1 ((hI y₀).tendsto b₀) _ (half_pos hδ))
  rw [nhds_prod_eq]
  filter_upwards [h_b.prod_mk hv] with ⟨b, y⟩ ⟨⟨hb, hb'⟩, hy⟩
  have h_close : dist (I b y) (I b y₀) ≤ ε * C b := by
    rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    constructor <;> refine h_le (fun x hx ↦ ?_) b <;> rw [← NNReal.coe_le_coe, NNReal.coe_add] <;>
      have := abs_lt.1 ((NNReal.dist_eq _ _).symm.trans_lt (hvK y hy x hx)) <;> linarith
  calc
    dist (I b y) (I b₀ y₀) ≤ dist (I b y) (I b y₀) + dist (I b y₀) (I b₀ y₀) := dist_triangle _ _ _
    _ < ε * (C b₀ + 1) + δ / 2 := add_lt_add_of_le_of_lt (h_close.trans (by gcongr)) hb'
    _ = δ := by rw [hεδ, add_halves]

/-- A function that vanishes off a compact set `K`, and is continuous with finite values, has as
integral the real integral over `K`. -/
theorem lintegral_eq_ofReal_setIntegral {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {φ : Y → ℝ≥0∞} (hφ : Continuous φ) (h_top : ∀ y, φ y ≠ ∞) {K : Set Y} (hK : IsCompact K)
    (hφK : ∀ y ∉ K, φ y = 0) :
    ∫⁻ y, φ y ∂μ = ENNReal.ofReal (∫ y in K, (φ y).toReal ∂μ) := by
  have h_int : IntegrableOn (fun y ↦ (φ y).toReal) K μ :=
    (ENNReal.continuousOn_toReal.comp_continuous hφ h_top).continuousOn.integrableOn_compact hK
  rw [ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ← lintegral_indicator hK.measurableSet]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ K
  · simp [hy, ENNReal.ofReal_toReal (h_top _)]
  · simp [hy, hφK y hy]

/-- A continuous function with finite values that vanishes off a compact set has finite integral
against a measure that is finite on compact sets. -/
theorem lintegral_lt_top_of_forall_notMem_eq_zero {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {φ : Y → ℝ≥0∞} (hφ : Continuous φ) (h_top : ∀ y, φ y ≠ ∞) {K : Set Y} (hK : IsCompact K)
    (hφK : ∀ y ∉ K, φ y = 0) : ∫⁻ y, φ y ∂μ < ∞ := by
  rw [← setLIntegral_eq_of_support_subset (s := K) fun y hy ↦ by_contra fun h ↦ hy (hφK y h)]
  simpa [ENNReal.coe_toNNReal (h_top _)] using setLIntegral_lt_top_of_isCompact hK.measure_ne_top hK
    (ENNReal.continuousOn_toNNReal.comp_continuous hφ h_top)

/-- Let `Φ : B × Y → ℝ≥0∞` be continuous with finite values, and zero outside `B × K` for a compact
set `K`. Its integral over `Y` depends continuously on the parameter in `B`. -/
theorem continuous_lintegral_of_forall_notMem_eq_zero {B Y : Type*} [TopologicalSpace B]
    [FirstCountableTopology B] [LocallyCompactSpace B] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    [IsLocallyFiniteMeasure μ] {Φ : B × Y → ℝ≥0∞} (hΦ : Continuous Φ) (h_top : ∀ p, Φ p ≠ ∞)
    {K : Set Y} (hK : IsCompact K) (hΦK : ∀ b, ∀ y ∉ K, Φ (b, y) = 0) :
    Continuous fun b ↦ ∫⁻ y, Φ (b, y) ∂μ := by
  have h (b : B) : ∫⁻ y, Φ (b, y) ∂μ = ENNReal.ofReal (∫ y in K, (Φ (b, y)).toReal ∂μ) :=
    lintegral_eq_ofReal_setIntegral (hΦ.comp (.prodMk_right b)) (fun y ↦ h_top (b, y)) hK (hΦK b)
  simp only [h]
  exact ENNReal.continuous_ofReal.comp
    (continuous_parametric_integral_of_continuous (f := fun b y ↦ (Φ (b, y)).toReal)
      (ENNReal.continuousOn_toReal.comp_continuous hΦ h_top) hK)

/-- Let the integrals of nonnegative compactly supported continuous functions against `m` be finite.
Then every continuous function of compact support is integrable against `m`. -/
theorem integrable_of_forall_lintegral_lt_top {X E : Type*} [TopologicalSpace X] [R1Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {m : Measure X} (h_top : ∀ f : C_c(X, ℝ≥0), ∫⁻ x, f x ∂m < ∞) {f : X → E}
    (hf : Continuous f) (hs : HasCompactSupport f) : Integrable f m :=
  have := isFiniteMeasureOnCompacts_of_lintegral_lt_top h_top
  hf.integrable_of_hasCompactSupport hs

/-- Let the integrals of nonnegative compactly supported continuous functions against `l b` be
finite and continuous in `b`. Then the integral of a continuous function of compact support with
values in `ℝ` or `ℂ` (or any `RCLike` field) against `l b` is continuous in `b`. -/
theorem continuous_integral_of_continuous_lintegral {X B : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [R1Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace B] {l : B → Measure X}
    (h_top : ∀ (f : C_c(X, ℝ≥0)) (b : B), ∫⁻ x, f x ∂l b < ∞)
    (h_cont : ∀ f : C_c(X, ℝ≥0), Continuous fun b ↦ ∫⁻ x, f x ∂l b)
    {𝕜 : Type*} [RCLike 𝕜] {f : X → 𝕜} (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous fun b ↦ ∫ x, f x ∂l b := by
  have h_toReal (g : C_c(X, ℝ≥0)) : Continuous fun b ↦ (∫⁻ x, g x ∂l b).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (h_cont g) fun b ↦ (h_top g b).ne
  -- Split `f` into real and imaginary parts, and each of these into positive and negative parts.
  have h_part (φ : 𝕜 →L[ℝ] ℝ) : Continuous fun b ↦ φ (∫ x, f x ∂l b) := by
    let u : C_c(X, ℝ) := ⟨⟨φ ∘ f, φ.continuous.comp hf⟩, hs.comp_left φ.map_zero⟩
    refine ((h_toReal u.nnrealPart).sub (h_toReal (-u).nnrealPart)).congr fun b ↦ ?_
    have hu (x : X) : φ (f x) = u x := by
      simp only [u, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk,
        Function.comp_apply]
    rw [← φ.integral_comp_comm (integrable_of_forall_lintegral_lt_top (h_top · b) hf hs)]
    simp only [hu]
    rw [Pi.sub_apply, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_of_forall_lintegral_lt_top (f := ⇑u) (h_top · b) (map_continuous u)
        u.hasCompactSupport)]
    simp only [CompactlySupportedContinuousMap.nnrealPart_apply,
      CompactlySupportedContinuousMap.coe_neg, Pi.neg_apply, ENNReal.ofNNReal_toNNReal]
  refine ((RCLike.continuous_ofReal.comp (h_part RCLike.reCLM)).add
    ((RCLike.continuous_ofReal.comp (h_part RCLike.imCLM)).mul
      (continuous_const : Continuous fun _ : B ↦ (RCLike.I : 𝕜)))).congr fun b ↦ ?_
  simp only [RCLike.reCLM_apply, RCLike.imCLM_apply]
  exact RCLike.re_add_im _

end TauCeti
