/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Data.Real.Truncation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncated moments

Multiplying a squared norm by `min (c * ‖f x‖) 1` gives an integrable weight when `f` has a
finite second moment and `c ≥ 0`. Its integral tends to zero as `c` tends to zero from above.

For a real integrable function `g`, the excess `∫ (|g| - K)⁺` of `|g|` over a level `K` tends to
zero as `K → ∞`. Since `|g| ≤ (|g| - K)⁺ + K`, it controls the integral of `|g ∘ φ|` over a set
`B` by `∫ (|g| - K)⁺ + K P(B)` when `φ` carries `P` to the law of `g`: the integrals of a fixed
law over sets of vanishing mass are uniformly small.

The *truncated second moment* of a measure `μ` on `ℝ` is `L₀ x = ∫_{[-x, x]} y² dμ`. When `μ`
is finite on compacts, it is nondecreasing and increases to the second moment `∫⁻ y² dμ`, which
may be infinite. Without that hypothesis it still tends to the second moment when that is finite.

## Main definitions

* `TauCeti.truncSecondMoment μ x`: the truncated second moment `∫_{[-x, x]} y² dμ`.

## Main results

* `MeasureTheory.Measure.integral_sq_truncate`: the truncated second moment is the second moment of
  the truncation `Real.truncate x`.
* `TauCeti.monotone_truncSecondMoment`, `TauCeti.tendsto_ofReal_truncSecondMoment`: for `μ`
  finite on compacts, the truncated second moment is nondecreasing and increases to the second
  moment `∫⁻ y² dμ`.
* `TauCeti.tendsto_truncSecondMoment_of_lintegral_ne_top`,
  `TauCeti.tendsto_truncSecondMoment_atTop`: the truncated second moment tends to the second
  moment when that is finite, and, for `μ` finite on compacts, to `∞` otherwise.
* `TauCeti.truncSecondMoment_add_sq_mul_measureReal`: the layer-cake formula, for a finite measure,
  `L₀ x + x² μ {|y| > x} = ∫_0^x 2 t μ {|y| > t} dt`.
* `TauCeti.truncSecondMoment_map_sub`: the truncated second moment of a translate.
* `TauCeti.truncSecondMoment_map_mul`: the truncated second moment of a dilation.
* `TauCeti.tendsto_truncSecondMoment_nhdsGT_zero`: it tends to `0` at `0⁺` for every measure; if
  `y²` is not integrable on any `[-r, r]` with `r > 0`, the truncated second moment is `0` near
  `0⁺` by the convention for non-integrable functions.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory.Integrable

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α}
  {f : α → E}

private theorem norm_sq_mul_min_mul_one_le {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ‖r ^ 2 * min (c * r) 1‖ ≤ r ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)

/-- For a nonnegative scale, the truncated squared norm is integrable when the squared norm is
integrable. -/
theorem norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * min (c * ‖f x‖) 1) μ := by
  have hm : AEMeasurable (fun x ↦ ‖f x‖) μ := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm] using h.aemeasurable.sqrt
  exact h.mono' (h.aestronglyMeasurable.mul
    ((aemeasurable_const.mul hm).min aemeasurable_const).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc)

/-- The integral of the truncated squared norm tends to zero as the nonnegative scale tends
to zero. Integrability of the squared norm suffices. -/
theorem tendsto_integral_norm_sq_mul_min_mul_one (h : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    Tendsto (fun c : ℝ ↦ ∫ x, ‖f x‖ ^ 2 * min (c * ‖f x‖) 1 ∂μ)
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have hc : ∀ᶠ c : ℝ in 𝓝[Set.Ici 0] 0, 0 ≤ c := self_mem_nhdsWithin
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ ‖f x‖ ^ 2)
    (hc.mono fun _ hc' ↦ (h.norm_sq_mul_min_mul_one hc').aestronglyMeasurable)
    (hc.mono fun _ hc' ↦ Eventually.of_forall fun x ↦
      norm_sq_mul_min_mul_one_le (norm_nonneg (f x)) hc') h
    (Eventually.of_forall fun x ↦ by
      have ht := (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun c : ℝ ↦ c) (𝓝[Set.Ici 0] 0) (𝓝 0))
      simpa using ((ht.mul_const ‖f x‖).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (‖f x‖ ^ 2))
  simpa using hlim

end MeasureTheory.Integrable

namespace MeasureTheory

/-- **Excess over a level.** The excess `∫ (|g| - K)⁺` of an integrable real function `g` over
the level `K` tends to zero as `K → ∞`. -/
theorem Integrable.tendsto_integral_max_abs_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    Tendsto (fun K : ℝ ↦ ∫ x, max (|g x| - K) 0 ∂μ) atTop (𝓝 0) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using
    (memLp_one_iff_integrable.2 hg).tendsto_integral_max_norm_sub_rpow one_ne_zero
      ENNReal.one_ne_top

/-- **Integral over a set, bounded by the excess over a level.** If `φ` carries a finite measure
`P` to `ν` and `g` is `ν`-integrable, then the integral of `|g ∘ φ|` over a set `B` is at most
the excess `∫ (|g| - K)⁺ dν` of `|g|` over the level `K` plus `K` times the mass of `B`. -/
theorem MeasurePreserving.setIntegral_abs_comp_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure α} {φ : Ω → α}
    (hφ : MeasurePreserving φ P ν) {g : α → ℝ} (hg : Integrable g ν) (B : Set Ω) (K : ℝ) :
    ∫ x in B, |g (φ x)| ∂P ≤ ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
  have : IsFiniteMeasure ν := hφ.map_eq ▸ inferInstance
  have hgφ : Integrable (fun x ↦ g (φ x)) P := hφ.integrable_comp_of_integrable hg
  have hex : Integrable (fun y ↦ max (|g y| - K) 0) ν :=
    (hg.abs.sub (integrable_const K)).sup (integrable_zero _ _ _)
  have hexφ : Integrable (fun x ↦ max (|g (φ x)| - K) 0) P :=
    hφ.integrable_comp_of_integrable hex
  calc ∫ x in B, |g (φ x)| ∂P
      ≤ ∫ x in B, (max (|g (φ x)| - K) 0 + K) ∂P :=
        setIntegral_mono hgφ.abs.integrableOn (hexφ.add (integrable_const K)).integrableOn
          fun x ↦ by linarith [le_max_left (|g (φ x)| - K) 0]
    _ = ∫ x in B, max (|g (φ x)| - K) 0 ∂P + K * P.real B := by
        rw [integral_add hexφ.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
          mul_comm]
    _ ≤ ∫ x, max (|g (φ x)| - K) 0 ∂P + K * P.real B :=
        add_le_add_left (setIntegral_le_integral hexφ (.of_forall fun x ↦ le_max_right _ _)) _
    _ = ∫ y, max (|g y| - K) 0 ∂ν + K * P.real B := by
        rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable
          (by rw [hφ.map_eq]; exact hex.aestronglyMeasurable)]

end MeasureTheory

namespace TauCeti

open Set MeasureTheory

open scoped ENNReal

/-- The **truncated second moment** `x ↦ ∫_{[-x, x]} y² dμ` of a measure `μ` on `ℝ`; it is `0`
for `x < 0`. -/
noncomputable def truncSecondMoment (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-x) x, y ^ 2 ∂μ

variable {μ : Measure ℝ}

/-- Unfolding `TauCeti.truncSecondMoment`. -/
theorem truncSecondMoment_def (μ : Measure ℝ) (x : ℝ) :
    truncSecondMoment μ x = ∫ y in Icc (-x) x, y ^ 2 ∂μ :=
  (rfl)

/-- The second moment of the truncation `y 1{|y| ≤ x}` is the truncated second moment at `x`. -/
theorem _root_.MeasureTheory.Measure.integral_sq_truncate (μ : Measure ℝ) (x : ℝ) :
    ∫ y, Real.truncate x y ^ 2 ∂μ = truncSecondMoment μ x := by
  rw [truncSecondMoment_def, ← integral_indicator measurableSet_Icc]
  congr 1 with y
  by_cases hy : y ∈ Icc (-x) x <;> simp [Real.truncate_def, hy]

/-- The truncated second moment vanishes at negative levels, where the window is empty. -/
@[simp]
theorem truncSecondMoment_of_neg (μ : Measure ℝ) {x : ℝ} (hx : x < 0) :
    truncSecondMoment μ x = 0 := by
  rw [truncSecondMoment_def, Icc_eq_empty_of_lt (by linarith), Measure.restrict_empty,
    integral_zero_measure]

/-- The truncated second moment is nonnegative. -/
theorem truncSecondMoment_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ truncSecondMoment μ x :=
  integral_nonneg fun y ↦ sq_nonneg y

/-- A positive truncated second moment at `b` is the integral of an integrable function: `y²` is
integrable on `[-b, b]`. -/
theorem integrableOn_sq_Icc_of_truncSecondMoment_pos {b : ℝ} (hb : 0 < truncSecondMoment μ b) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ :=
  Integrable.of_integral_ne_zero (by rw [← truncSecondMoment_def]; exact hb.ne')

/-- The truncated second moment is nondecreasing up to any `b` at which `y²` is integrable on
`[-b, b]`. -/
theorem truncSecondMoment_le_of_integrableOn {a b : ℝ} (hab : a ≤ b)
    (hb : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Icc (-b) b) μ) :
    truncSecondMoment μ a ≤ truncSecondMoment μ b :=
  setIntegral_mono_set hb (Eventually.of_forall fun y ↦ sq_nonneg y)
    (Eventually.of_forall fun _ hy ↦ Icc_subset_Icc (neg_le_neg hab) hab hy)

/-- The truncated second moment is nondecreasing. -/
theorem monotone_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Monotone (truncSecondMoment μ) := fun _ _ hab ↦
  truncSecondMoment_le_of_integrableOn hab
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)

/-- The truncated second moment as a lower Lebesgue integral. -/
theorem ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] (x : ℝ) :
    ENNReal.ofReal (truncSecondMoment μ x) = ∫⁻ y in Icc (-x) x, ENNReal.ofReal (y ^ 2) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).integrableOn_Icc)
    (Eventually.of_forall fun y ↦ sq_nonneg y)

/-- The truncated second moment increases to the second moment `∫⁻ y² dμ`, which may be
infinite. -/
theorem tendsto_ofReal_truncSecondMoment [IsFiniteMeasureOnCompacts μ] :
    Tendsto (fun x ↦ ENNReal.ofReal (truncSecondMoment μ x)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ)) := by
  have hcover := aecover_Icc (μ := μ) tendsto_neg_atTop_atBot tendsto_id
  simpa only [ofReal_truncSecondMoment, id] using
    hcover.lintegral_tendsto_of_countably_generated (f := fun y ↦ ENNReal.ofReal (y ^ 2))
      (by fun_prop)

/-- With finite second moment, the truncated second moment converges to the second moment. -/
theorem tendsto_truncSecondMoment_of_lintegral_ne_top
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ∞) :
    Tendsto (truncSecondMoment μ) atTop (𝓝 (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ).toReal) := by
  have h0 : 0 ≤ᵐ[μ] fun y : ℝ ↦ y ^ 2 := Eventually.of_forall fun y ↦ sq_nonneg y
  have hi : Integrable (fun y : ℝ ↦ y ^ 2) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal h0).2 h2.lt_top⟩
  rw [← integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop)]
  exact (aecover_Icc tendsto_neg_atTop_atBot tendsto_id).integral_tendsto_of_countably_generated hi

/-- With infinite second moment, the truncated second moment tends to `∞`. -/
theorem tendsto_truncSecondMoment_atTop [IsFiniteMeasureOnCompacts μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) : Tendsto (truncSecondMoment μ) atTop atTop :=
  ENNReal.tendsto_ofReal_nhds_top.1 (h2 ▸ tendsto_ofReal_truncSecondMoment)

/-- The layer-cake formula for `(min |y| x)²`, as a lower integral. -/
private theorem lintegral_ofReal_min_abs_sq (μ : Measure ℝ) [IsFiniteMeasure μ] {x : ℝ}
    (hx : 0 ≤ x) : ∫⁻ y, ENNReal.ofReal ((min |y| x) ^ 2) ∂μ =
      ∫⁻ t in Ioo 0 x, ENNReal.ofReal (2 * t * μ.real {y | t < |y|}) := by
  have h := μ.lintegral_min_rpow_eq (f := fun y ↦ ENNReal.ofReal |y|) (by fun_prop) x.toNNReal
    two_pos
  rw [Real.coe_toNNReal x hx, ENNReal.ofNNReal_toNNReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  convert h using 1
  · refine lintegral_congr fun y ↦ ?_
    rw [← ENNReal.ofReal_min, ENNReal.ofReal_rpow_of_nonneg (le_min (abs_nonneg y) hx) zero_le_two,
      Real.rpow_two]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hset : {y : ℝ | ENNReal.ofReal t < ENNReal.ofReal |y|} = {y | t < |y|} := by
      ext y
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le
    rw [hset, ENNReal.ofReal_mul (by linarith [ht.1]), ENNReal.ofReal_mul zero_le_two,
      ofReal_measureReal, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    ring

/-- **The layer-cake formula for the truncated second moment.** For every real `x`,
`L₀ x + x² μ {|y| > x} = ∫_0^x 2 t μ {|y| > t} dt`; for `x ≥ 0` both sides are the integral of
`(min |y| x)²`. -/
theorem truncSecondMoment_add_sq_mul_measureReal (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    truncSecondMoment μ x + x ^ 2 * μ.real {y | x < |y|} =
      ∫ t in 0..x, 2 * t * μ.real {y | t < |y|} := by
  rcases lt_or_ge x 0 with hx | hx
  · -- At a negative level the window is empty and `{|y| > t}` is everything for `t < 0`.
    have huniv {t : ℝ} (ht : t < 0) : {y : ℝ | t < |y|} = univ :=
      eq_univ_of_forall fun y ↦ ht.trans_le (abs_nonneg y)
    have hprim : ∫ t in 0..x, 2 * t = x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [truncSecondMoment_of_neg μ hx, zero_add, huniv hx, ← hprim,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr_ae ((volume.ae_ne 0).mono fun t ht0 ht ↦ ?_)
    rw [uIoc_of_ge hx.le] at ht
    rw [huniv (lt_of_le_of_ne ht.2 ht0)]
  have hS : MeasurableSet {y : ℝ | x < |y|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hc : {y : ℝ | x < |y|}ᶜ = Icc (-x) x := by ext; simp [abs_le]
  have hbdd : Integrable (fun y ↦ (min |y| x) ^ 2) μ :=
    .of_bound (by fun_prop) (x ^ 2) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact min_le_right _ _)
  have hmin : ∫ y, (min |y| x) ^ 2 ∂μ = truncSecondMoment μ x + x ^ 2 * μ.real {y | x < |y|} := by
    rw [← integral_add_compl hS hbdd, hc, truncSecondMoment_def, add_comm]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      simp [min_eq_left (abs_le.2 hy)]
    · rw [setIntegral_congr_fun hS fun y (hy : x < |y|) ↦ by rw [min_eq_right hy.le],
        setIntegral_const, smul_eq_mul, mul_comm]
  have hanti : Antitone fun t : ℝ ↦ μ.real {y : ℝ | t < |y|} := fun s t hst ↦
    measureReal_mono fun y (hy : t < |y|) ↦ hst.trans_lt hy
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] fun t ↦ 2 * t * μ.real {y : ℝ | t < |y|} :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      mul_nonneg (mul_nonneg zero_le_two ht.1.le) measureReal_nonneg
  have hmeas : Measurable fun t ↦ 2 * t * μ.real {y : ℝ | t < |y|} := by
    have := hanti.measurable
    fun_prop
  rw [← hmin, integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ sq_nonneg _) hbdd.1,
    lintegral_ofReal_min_abs_sq μ hx,
    intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]

/-- The truncated second moment of a translate: the image of `μ` under `y ↦ y - c` has truncated
second moment `∫_{[c - x, c + x]} (y - c)² dμ`. -/
theorem truncSecondMoment_map_sub (μ : Measure ℝ) (c x : ℝ) :
    truncSecondMoment (μ.map (· - c)) x = ∫ y in Icc (c - x) (c + x), (y - c) ^ 2 ∂μ := by
  have he : MeasurableEmbedding (· - c : ℝ → ℝ) := (MeasurableEquiv.subRight c).measurableEmbedding
  rw [truncSecondMoment_def, he.setIntegral_map, preimage_sub_const_Icc, neg_add_eq_sub,
    add_comm x c]

/-- The truncated second moment of a dilation: the image of `μ` under `y ↦ a y` has truncated
second moment `a²` times that of `μ` at level `|a|⁻¹ * x`. -/
theorem truncSecondMoment_map_mul (μ : Measure ℝ) (a x : ℝ) :
    truncSecondMoment (μ.map (a * ·)) x = a ^ 2 * truncSecondMoment μ (|a|⁻¹ * x) := by
  by_cases ha : a = 0
  · subst a
    have h1 : μ.map ((0 : ℝ) * ·) = μ.map fun _ : ℝ => 0 := by simp
    have h2 : (0 : ℝ) ^ 2 * truncSecondMoment μ (|(0 : ℝ)|⁻¹ * x) = 0 := by
      rw [sq, zero_mul, zero_mul]
    rw [h1, h2, truncSecondMoment_def]; by_cases hx : x < 0
    · rw [Icc_eq_empty_of_lt (by linarith), Measure.restrict_empty, integral_zero_measure]
    · have h0mem : (0 : ℝ) ∈ Icc (-x) x := ⟨by linarith, by linarith⟩
      rw [setIntegral_map measurableSet_Icc (by fun_prop) measurable_const.aemeasurable,
        show (fun _ : ℝ => (0 : ℝ)) ⁻¹' Icc (-x) x = univ by ext y; simp [h0mem], integral_const]
      simp
  · have hmeas : Measurable fun y : ℝ => a * y := measurable_const.mul measurable_id
    rw [truncSecondMoment_def, truncSecondMoment_def,
      setIntegral_map measurableSet_Icc (by fun_prop) hmeas.aemeasurable]
    have hpre : (fun y : ℝ => a * y) ⁻¹' Icc (-x) x = Icc (-(|a|⁻¹ * x)) (|a|⁻¹ * x) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Icc, ← abs_le, ← abs_le, abs_mul]
      have hapos : 0 < |a| := abs_pos.mpr ha; refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [inv_mul_eq_div, le_div_iff₀ hapos]; linarith [mul_comm |y| |a|]
      · have h2 := mul_le_mul_of_nonneg_left h hapos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul] at h2
    rw [hpre, show (fun y : ℝ => (a * y) ^ 2) = fun y => a ^ 2 * y ^ 2 by funext y; ring,
      integral_const_mul]
/-- The truncated second moment tends to `0` at `0⁺`. If `y²` is not integrable on any `[-r, r]`
with `r > 0`, the truncated second moment is `0` near `0⁺` by the convention for non-integrable
functions. -/
theorem tendsto_truncSecondMoment_nhdsGT_zero (μ : Measure ℝ) :
    Tendsto (fun c : ℝ => truncSecondMoment μ c) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  by_cases h : ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun y : ℝ => y ^ 2) (Icc (-r) r) μ
  · obtain ⟨r, hr, hint⟩ := h
    simp_rw [truncSecondMoment_def]
    have hmem : ∀ᵐ x ∂μ, ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), x ∈ Icc (-c) c ↔ x ∈ ({0} : Set ℝ) := by
      refine .of_forall fun x => ?_; by_cases hx : x = 0
      · subst hx; filter_upwards [self_mem_nhdsWithin] with c hc; simp [hc.le]
      · have hpos : 0 < |x| := abs_pos.mpr hx
        filter_upwards [(tendsto_id.mono_left nhdsWithin_le_nhds).eventually
          (eventually_lt_nhds hpos)] with c hc
        have hnot : x ∉ Icc (-c) c := fun h => by
          have hc' : c < |x| := hc; linarith [abs_le.mpr ⟨h.1, h.2⟩, hc']
        simp [hnot, hx]
    have hsub : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), Icc (-c) c ⊆ Icc (-r) r := by
      filter_upwards [(tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds hr)] with c hc
      have hc' : c < r := hc
      exact fun x hx => ⟨by linarith [hx.1, hc'], by linarith [hx.2, hc']⟩
    have h := hint.tendsto_setIntegral_of_eventually_mem_iff (l := 𝓝[>] (0 : ℝ)) measurableSet_Icc
      (Eventually.of_forall fun _ => measurableSet_Icc) (measurableSet_singleton 0) hmem hsub
    simpa only [integral_singleton, sq, zero_mul, smul_zero] using h
  · have hev : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), truncSecondMoment μ c = (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hnotint : ¬ Integrable (fun y : ℝ => y ^ 2) (μ.restrict (Icc (-c) c)) := by
        intro hi; exact h ⟨c, hc, hi⟩
      rw [truncSecondMoment_def, integral_undef hnotint]
    exact tendsto_const_nhds.congr' (hev.mono fun c hc => hc.symm)
end TauCeti
