/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Integrated distribution functions and nonincreasing convex test functions

For a measure `μ` on `ℝ` write `F_μ(t) = μ (-∞, t]` for its distribution function. This file
compares two measures `μ`, `ν` through their *integrated* distribution functions: the hypothesis

`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`

is exactly the inequality `∫ (T - t)₊ dμ ≤ ∫ (T - t)₊ dν` between the integrals of the hinges
`t ↦ (T - t)₊`, by Tonelli. For measures carried by `(0, ∞)` it implies

`∫ f dμ ≤ ∫ f dν`

for every function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞`: such an `f` is
nonincreasing and is a positive superposition of hinges. Pointwise domination `F_μ ≤ F_ν` is not
needed; the integrated hypothesis is strictly weaker. For instance `μ = δ₁` and
`ν = (δ_{1/2} + δ_{3/2}) / 2` satisfy the integrated hypothesis, but `μ (0, t] > ν (0, t]` for
`1 ≤ t < 3/2`.

The integrated order is preserved by multiplicative convolution with any measure carried by
`(0, ∞)`, because the hinge `t ↦ (T - t y)₊` is `y` times the hinge `t ↦ (T / y - t)₊`. Hence it
passes to multiplicative convolutions of finitely many measures, one factor at a time.

All statements are about Lebesgue integrals of `ℝ≥0∞`-valued functions, so no finiteness of the
measures or of the integrals is assumed.

These comparisons are the positivity behind Oesterlé's form of Goldfeld's effective lower bound
for class numbers of imaginary quadratic fields: there the kernels are the inverse Mellin kernels
`x^{-a} (log (1/x))^{m-1} / (m-1)!`, and the measures are lattice-point counting measures, compared
with explicit measures through their integrated distribution functions.

## Main results

* `TauCeti.lintegral_ofReal_sub_eq_setLIntegral_Iio`: the hinge identity
  `∫ (u - t)₊ dμ = ∫_{s < u} μ (-∞, s] ds`.
* `TauCeti.setLIntegral_le_setLIntegral_of_isLowerSet`: integrated domination on all half-lines
  `(-∞, w)` gives integrated domination on every lower set.
* `ConvexOn.antitoneOn_of_tendsto`: a function convex on an upper set of `ℝ` with a finite limit at
  `+∞` is nonincreasing there.
* `TauCeti.ofReal_eq_setLIntegral_Ioi_neg_derivWithin`: a function that is convex on `(0, ∞)` and
  tends to `0` at `+∞` is the integral of minus its right derivative.
* `TauCeti.lintegral_le_lintegral_of_convexOn`: the comparison of integrals of convex functions
  vanishing at `+∞`.
* `TauCeti.mconv_Iic_zero_eq_zero`: multiplicative convolutions of measures carried by `(0, ∞)` are
  carried by `(0, ∞)`.
* `TauCeti.setLIntegral_Iio_mconv_le`, `TauCeti.setLIntegral_Iio_mconv_mconv_le`: the integrated
  order is preserved by multiplicative convolution.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.3, Lemma 3 and Examples 1–2,
  pp. 315–316.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

/-- **The hinge identity.** For every s-finite measure `μ` on `ℝ`,
`∫ (u - t)₊ dμ(t) = ∫_{s < u} μ (-∞, s] ds`. -/
theorem lintegral_ofReal_sub_eq_setLIntegral_Iio (μ : Measure ℝ) [SFinite μ] (u : ℝ) :
    ∫⁻ t, ENNReal.ofReal (u - t) ∂μ = ∫⁻ s in Iio u, μ (Iic s) := by
  set D : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  have h₁ (t : ℝ) : ENNReal.ofReal (u - t) = ∫⁻ s in Iio u, D.indicator 1 (t, s) := by
    have : (fun s ↦ D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, s)) = (Ici t).indicator 1 := by
      ext s; simp [D, indicator_apply]
    rw [this, lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
      Ici_inter_Iio, Real.volume_Ico]
  have h₂ (s : ℝ) : μ (Iic s) = ∫⁻ t, D.indicator 1 (t, s) ∂μ := by
    have : (fun t ↦ D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (t, s)) = (Iic s).indicator 1 := by
      ext t; simp [D, indicator_apply]
    rw [this, lintegral_indicator_one measurableSet_Iic]
  simp_rw [h₁, h₂]
  exact lintegral_lintegral_swap (measurable_one.indicator hD).aemeasurable

/-- Domination of the integrals of two functions over every half-line `(-∞, w)` gives domination
of their integrals over every lower set of `ℝ`. -/
theorem setLIntegral_le_setLIntegral_of_isLowerSet {F₁ F₂ : ℝ → ℝ≥0∞}
    (h : ∀ w, ∫⁻ v in Iio w, F₁ v ≤ ∫⁻ v in Iio w, F₂ v) {S : Set ℝ} (hS : IsLowerSet S) :
    ∫⁻ v in S, F₁ v ≤ ∫⁻ v in S, F₂ v := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hbdd : BddAbove S
  · -- `S` lies between `(-∞, w)` and `(-∞, w]` for `w = sup S`
    set w := sSup S
    have hIio : Iio w ⊆ S := fun v hv ↦ by
      obtain ⟨y, hy, hvy⟩ := exists_lt_of_lt_csSup hne hv
      exact hS hvy.le hy
    have hIic : S ⊆ Iic w := fun v hv ↦ le_csSup hbdd hv
    calc ∫⁻ v in S, F₁ v ≤ ∫⁻ v in Iic w, F₁ v := lintegral_mono_set hIic
      _ = ∫⁻ v in Iio w, F₁ v := setLIntegral_congr Iio_ae_eq_Iic.symm
      _ ≤ ∫⁻ v in Iio w, F₂ v := h w
      _ ≤ ∫⁻ v in S, F₂ v := lintegral_mono_set hIio
  · -- an unbounded lower set is everything, and `(-∞, n)` exhausts `ℝ`
    have hS' : S = univ := eq_univ_of_forall fun v ↦ by
      obtain ⟨y, hy, hvy⟩ := not_bddAbove_iff.mp hbdd v
      exact hS hvy.le hy
    have hU : (⋃ n : ℕ, Iio (n : ℝ)) = univ :=
      iUnion_Iio_eq_univ_iff.mpr fun ⟨b, hb⟩ ↦ by
        obtain ⟨n, hn⟩ := exists_nat_gt b
        exact (hb ⟨n, rfl⟩).not_gt hn
    have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Iio (n : ℝ) :=
      Monotone.directed_le fun m n hmn ↦ Iio_subset_Iio (Nat.cast_le.mpr hmn)
    rw [hS', ← hU, setLIntegral_iUnion_of_directed _ hdir, setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_mono fun n ↦ h n

section Convex

variable {f : ℝ → ℝ}

/-- A function that is convex on an upper set of `ℝ` and has a finite limit at `+∞` is
nonincreasing there. -/
theorem _root_.ConvexOn.antitoneOn_of_tendsto {S : Set ℝ} {c : ℝ} (hS : IsUpperSet S)
    (hf : ConvexOn ℝ S f) (hlim : Tendsto f atTop (𝓝 c)) : AntitoneOn f S := by
  intro x hx y hy hxy
  by_contra hlt
  rw [not_le] at hlt
  have hxy' : x < y := hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ hlt)
  -- beyond `y`, `f` lies above the secant line through `(x, f x)` and `(y, f y)`
  set s := (f y - f x) / (y - x)
  have hs : 0 < s := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hxy')
  have hgrow : ∀ᶠ z in atTop, f y + s * (z - y) ≤ f z := by
    filter_upwards [eventually_gt_atTop y] with z hz
    have := hf.slope_mono_adjacent hx (hS hz.le hy) hxy' hz
    rw [le_div_iff₀ (sub_pos.mpr hz)] at this
    linarith
  have htop : Tendsto (fun z ↦ f y + s * (z - y)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop hs)
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ hgrow htop) c hlim

/-- Minus the right derivative of a function that is nonincreasing and convex on `(0, ∞)` is
nonnegative there. -/
private theorem neg_derivWithin_nonneg (hanti : AntitoneOn f (Ioi 0))
    (hconv : ConvexOn ℝ (Ioi 0) f) {v : ℝ} (hv : 0 < v) : 0 ≤ -derivWithin f (Ioi v) v := by
  have hv' : v ∈ interior (Ioi (0 : ℝ)) := by rwa [interior_Ioi]
  have hle := hconv.rightDeriv_le_slope hv (show v + 1 ∈ Ioi 0 by simp only [mem_Ioi]; linarith)
    (lt_add_one v) (hconv.differentiableWithinAt_Ioi_of_mem_interior hv')
  have hslope : slope f v (v + 1) ≤ 0 := by
    rw [slope_def_field, add_sub_cancel_left, div_one, sub_nonpos]
    exact hanti hv (show v + 1 ∈ Ioi 0 by simp only [mem_Ioi]; linarith) (by linarith)
  linarith

/-- A function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞` is the integral of minus its
right derivative: `f t = ∫_{v > t} (-f'₊(v)) dv` for `t > 0`. -/
theorem ofReal_eq_setLIntegral_Ioi_neg_derivWithin (hconv : ConvexOn ℝ (Ioi 0) f)
    (hlim : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (f t) = ∫⁻ v in Ioi t, ENNReal.ofReal (-derivWithin f (Ioi v) v) := by
  have hanti := hconv.antitoneOn_of_tendsto (IsUpperSet.Ioi 0) hlim
  set g : ℝ → ℝ := fun v ↦ -derivWithin f (Ioi v) v
  -- the fundamental theorem of calculus with right derivatives on `[t, b]`
  have hFTC (b : ℝ) (hb : t ≤ b) :
      ENNReal.ofReal (f t - f b) = ∫⁻ v in Ioc t b, ENNReal.ofReal (g v) := by
    have hsub : uIcc t b ⊆ Ioi 0 := fun v hv ↦ by
      rw [uIcc_of_le hb] at hv; exact ht.trans_le hv.1
    have hmono : MonotoneOn (fun v ↦ derivWithin f (Ioi v) v) (uIcc t b) :=
      hconv.monotoneOn_rightDeriv.mono (by rwa [interior_Ioi])
    have hii : IntervalIntegrable (fun v ↦ derivWithin f (Ioi v) v) volume t b :=
      hmono.intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
      ((hconv.continuousOn isOpen_Ioi).mono ((uIcc_of_le hb) ▸ hsub))
      (fun v hv ↦ hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
        (by rw [interior_Ioi]; exact ht.trans hv.1)) hii
    rw [intervalIntegral.integral_of_le hb] at hFTC
    have hg : ∫ v in Ioc t b, g v = f t - f b := by
      simp only [g, integral_neg, hFTC, neg_sub]
    rw [← hg, ofReal_integral_eq_lintegral_ofReal (f := g) hii.1.neg]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact neg_derivWithin_nonneg hanti hconv (ht.trans hv.1)
  -- let `b → ∞`
  have hcov : AECover (volume.restrict (Ioi t)) atTop fun b : ℝ ↦ Iic b :=
    aecover_Iic tendsto_id
  have h₁ := hcov.lintegral_tendsto_of_countably_generated
    (f := fun v ↦ ENNReal.ofReal (g v)) (by fun_prop)
  have h₂ : Tendsto (fun b ↦ ENNReal.ofReal (f t - f b)) atTop (𝓝 (ENNReal.ofReal (f t))) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hlim)
  refine tendsto_nhds_unique h₂ (h₁.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with b hb
  rw [hFTC b hb, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]

/-- For a measure `μ` carried by `(0, ∞)` and `f` convex on `(0, ∞)` with limit `0` at `+∞`,
Tonelli gives `∫ f dμ = ∫ (-f'₊(v)) μ (-∞, v] dv`. -/
private theorem lintegral_ofReal_eq_lintegral_mul_measure_Iic (hconv : ConvexOn ℝ (Ioi 0) f)
    (hlim : Tendsto f atTop (𝓝 0)) {μ : Measure ℝ} [SFinite μ] (hμ : μ (Iic 0) = 0) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ =
      ∫⁻ v, ENNReal.ofReal (-derivWithin f (Ioi v) v) * μ (Iic v) := by
  set G : ℝ → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (-derivWithin f (Ioi v) v)
  have hG : Measurable G := by fun_prop
  set D : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  calc ∫⁻ t, ENNReal.ofReal (f t) ∂μ = ∫⁻ t, (∫⁻ v, D.indicator (fun p ↦ G p.2) (t, v)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hμ).mono fun _ ↦ not_le.mp] with t ht
        have : (fun v ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Ici t).indicator G := by
          ext v; simp [D, indicator_apply]
        rw [this, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm,
          ofReal_eq_setLIntegral_Ioi_neg_derivWithin hconv hlim ht]
    _ = ∫⁻ v, ∫⁻ t, D.indicator (fun p ↦ G p.2) (t, v) ∂μ :=
        lintegral_lintegral_swap (f := fun t v ↦ D.indicator (fun p ↦ G p.2) (t, v))
          ((hG.comp measurable_snd).indicator hD).aemeasurable
    _ = ∫⁻ v, G v * μ (Iic v) := by
        congr 1 with v
        have : (fun t ↦ D.indicator (fun p ↦ G p.2) (t, v)) = (Iic v).indicator fun _ ↦ G v := by
          ext t; simp [D, indicator_apply]
        rw [this, lintegral_indicator_const measurableSet_Iic]

/-- The layer-cake formula for `∫ g⁺(v) F(v) dv`. -/
private theorem lintegral_ofReal_mul_eq_setLIntegral_Ioi {g : ℝ → ℝ} (hg : Measurable g)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ENNReal.ofReal (g v) * F v = ∫⁻ r in Ioi 0, ∫⁻ v in {v | r < g v}, F v := by
  have hlc := lintegral_eq_lintegral_meas_lt (volume.withDensity F) (f := fun v ↦ max (g v) 0)
    (ae_of_all _ fun v ↦ le_max_right _ _) (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ hF (by fun_prop)] at hlc
  have hmax (x : ℝ≥0∞) : max x 0 = x := max_eq_left (by simp)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, hmax, Pi.mul_apply, mul_comm (F _)] at hlc
  rw [hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have : {v | r < max (g v) 0} = {v | r < g v} := by
    ext v; simp [lt_max_iff, hr.not_gt]
  rw [this, withDensity_apply _ (measurableSet_lt measurable_const hg)]

/-- **Comparison of integrals of convex functions vanishing at infinity.** Let `μ` and `ν` be
measures carried by `(0, ∞)` whose integrated distribution functions satisfy
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`. Then `∫ f dμ ≤ ∫ f dν` for every
function `f` that is convex on `(0, ∞)` and tends to `0` at `+∞` (such an `f` is nonincreasing and
nonnegative on `(0, ∞)`). -/
theorem lintegral_le_lintegral_of_convexOn {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
    (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (hconv : ConvexOn ℝ (Ioi 0) f) (hlim : Tendsto f atTop (𝓝 0)) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂μ ≤ ∫⁻ t, ENNReal.ofReal (f t) ∂ν := by
  set g : ℝ → ℝ := fun v ↦ -derivWithin f (Ioi v) v
  have hg : Measurable g := by fun_prop
  have hcdf (κ : Measure ℝ) : Measurable fun v ↦ κ (Iic v) :=
    Monotone.measurable fun _ _ hvw ↦ measure_mono (Iic_subset_Iic.mpr hvw)
  rw [lintegral_ofReal_eq_lintegral_mul_measure_Iic hconv hlim hμ,
    lintegral_ofReal_eq_lintegral_mul_measure_Iic hconv hlim hν,
    lintegral_ofReal_mul_eq_setLIntegral_Ioi hg (hcdf μ),
    lintegral_ofReal_mul_eq_setLIntegral_Ioi hg (hcdf ν)]
  refine setLIntegral_mono' measurableSet_Ioi fun r _ ↦ ?_
  -- adding `(-∞, 0]`, where both distribution functions vanish, gives a lower set
  have hadd (κ : Measure ℝ) (hκ : κ (Iic 0) = 0) :
      ∫⁻ v in {v | r < g v}, κ (Iic v) = ∫⁻ v in {v | r < g v} ∪ Iic 0, κ (Iic v) := by
    refine le_antisymm (lintegral_mono_set subset_union_left) ?_
    have h0 : ∫⁻ v in Iic 0, κ (Iic v) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic
        fun v (hv : v ≤ 0) ↦ measure_mono_null (Iic_subset_Iic.mpr hv) hκ, lintegral_zero]
    exact (lintegral_union_le (μ := volume) _ _ _).trans (by rw [h0, add_zero])
  rw [hadd μ hμ, hadd ν hν]
  refine setLIntegral_le_setLIntegral_of_isLowerSet h fun x y hyx hx ↦ ?_
  rcases le_or_gt y 0 with hy | hy
  · exact Or.inr hy
  have hx0 : 0 < x := hy.trans_le hyx
  have hxS : r < g x := hx.resolve_right (not_le.mpr hx0)
  have hmono := hconv.monotoneOn_rightDeriv (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) hyx
  exact Or.inl (show r < g y from hxS.trans_le (neg_le_neg hmono))

end Convex

section Convolution

/-- The multiplicative convolution of two measures carried by `(0, ∞)` is carried by `(0, ∞)`. -/
theorem mconv_Iic_zero_eq_zero {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) : (μ ∗ₘ ν) (Iic 0) = 0 := by
  rw [Measure.mconv, Measure.map_apply measurable_mul measurableSet_Iic]
  refine measure_mono_null (t := Iic 0 ×ˢ univ ∪ univ ×ˢ Iic 0) (fun p hp ↦ ?_)
    (measure_union_null ?_ ?_)
  · by_contra hcon
    simp only [mem_union, mem_prod, mem_Iic, mem_univ, and_true, true_and, not_or,
      not_le] at hcon
    exact (mul_pos hcon.1 hcon.2).not_ge hp
  · rw [Measure.prod_prod, hμ, zero_mul]
  · rw [Measure.prod_prod, hν, mul_zero]

/-- **The integrated order is preserved by multiplicative convolution.** If
`∫_{t < T} μ (-∞, t] dt ≤ ∫_{t < T} ν (-∞, t] dt` for every `T`, then the same holds for
`μ ∗ₘ ρ` and `ν ∗ₘ ρ`, for every measure `ρ` carried by `(0, ∞)`. -/
theorem setLIntegral_Iio_mconv_le {μ ν ρ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ρ]
    (hρ : ρ (Iic 0) = 0) (h : ∀ T, ∫⁻ t in Iio T, μ (Iic t) ≤ ∫⁻ t in Iio T, ν (Iic t))
    (T : ℝ) : ∫⁻ t in Iio T, (μ ∗ₘ ρ) (Iic t) ≤ ∫⁻ t in Iio T, (ν ∗ₘ ρ) (Iic t) := by
  -- in hinge form, `∫ (T - z)₊ d(κ ∗ₘ ρ)(z) = ∫∫ (T - x y)₊ dκ(x) dρ(y)`
  have hhinge (κ : Measure ℝ) [SFinite κ] : ∫⁻ t in Iio T, (κ ∗ₘ ρ) (Iic t) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ ∂ρ := by
    rw [← lintegral_ofReal_sub_eq_setLIntegral_Iio, Measure.lintegral_mconv (by fun_prop)]
    exact lintegral_lintegral_swap (f := fun x y ↦ ENNReal.ofReal (T - x * y)) (by fun_prop)
  rw [hhinge μ, hhinge ν]
  refine lintegral_mono_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hρ).mono fun _ ↦ not_le.mp] with y hy
  -- for `y > 0`, `(T - x y)₊ = y (T / y - x)₊`
  have hscale (κ : Measure ℝ) : ∫⁻ x, ENNReal.ofReal (T - x * y) ∂κ =
      ENNReal.ofReal y * ∫⁻ x, ENNReal.ofReal (T / y - x) ∂κ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1 with x
    rw [← ENNReal.ofReal_mul hy.le, mul_sub, mul_div_cancel₀ _ hy.ne', mul_comm y]
  rw [hscale μ, hscale ν, lintegral_ofReal_sub_eq_setLIntegral_Iio,
    lintegral_ofReal_sub_eq_setLIntegral_Iio]
  exact mul_le_mul_right (h _) _

/-- The integrated order passes to multiplicative convolutions: if it holds between `μ₁` and `ν₁`
and between `μ₂` and `ν₂`, with `μ₂` and `ν₁` carried by `(0, ∞)`, then it holds between
`μ₁ ∗ₘ μ₂` and `ν₁ ∗ₘ ν₂`. -/
theorem setLIntegral_Iio_mconv_mconv_le {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    [SFinite ν₁] [SFinite ν₂] (hμ₂ : μ₂ (Iic 0) = 0) (hν₁ : ν₁ (Iic 0) = 0)
    (h₁ : ∀ T, ∫⁻ t in Iio T, μ₁ (Iic t) ≤ ∫⁻ t in Iio T, ν₁ (Iic t))
    (h₂ : ∀ T, ∫⁻ t in Iio T, μ₂ (Iic t) ≤ ∫⁻ t in Iio T, ν₂ (Iic t)) (T : ℝ) :
    ∫⁻ t in Iio T, (μ₁ ∗ₘ μ₂) (Iic t) ≤ ∫⁻ t in Iio T, (ν₁ ∗ₘ ν₂) (Iic t) := by
  refine (setLIntegral_Iio_mconv_le hμ₂ h₁ T).trans ?_
  rw [Measure.mconv_comm ν₁ μ₂, Measure.mconv_comm ν₁ ν₂]
  exact setLIntegral_Iio_mconv_le hν₁ h₂ T

end Convolution

end TauCeti
