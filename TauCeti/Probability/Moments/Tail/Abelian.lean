/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.ImproperIntegral
import TauCeti.MeasureTheory.Group.Convolution.Tail
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Moments.PowerTail
import TauCeti.Probability.Quantile

/-!
# An Abelian theorem for power-law tails

Let `μ` be a finite measure on `ℝ` with `x ^ α μ (x, ∞) → c₁` and `x ^ α μ (-∞, -x) → c₂` as
`x → ∞`, and let `g` be a continuous function with values in a real normed space such that
`‖g x‖ ≤ K min (|x| ^ p, |x| ^ q)` for some `q < α < p`. Then, as `t` decreases to `0`,

`t ^ (-α) ∫ g (t x) dμ(x) → α c₁ ∫_{x > 0} x ^ (-α - 1) g(x) dx`
`  + α c₂ ∫_{x > 0} x ^ (-α - 1) g(-x) dx`.

The limit depends on `μ` only through the tail constants. So if `ν` is another finite measure with
the same constants, then `∫ g (t x) dμ(x) - ∫ g (t x) dν(x) = o(|t| ^ α)` as `t → 0`. For instance,
`g x = exp (i x) - 1` with `p = 1` and `q = 0` compares the characteristic functions of two
probability measures for `0 < α < 1`.

The two bounds on `g` cannot be merged into one: `|x| ^ p` controls `g` at the origin, where
`x ^ (-α - 1)` is not integrable, and `|x| ^ q` controls it at infinity.

## Main results

* `TauCeti.tendsto_rpow_neg_smul_integral_comp_mul`: the limit of `t ^ (-α) ∫ g (t x) dμ(x)`.
* `TauCeti.isLittleO_integral_comp_mul_sub`: the comparison of two measures with the same tail
  constants.

## Implementation notes

For a probability measure, the integral over `x > 0` is written as an integral over the levels
`y ∈ (0, 1)` of the right tail, through the quantile function. After the substitution `y = t ^ α z`
the rescaled quantiles converge pointwise to `(c₁ / z) ^ (1 / α)` and are bounded by
`(C / z) ^ (1 / α)`, so dominated convergence applies.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University Press,
  1987, §4.1 and §8.1.
-/

public section

open Asymptotics Filter MeasureTheory Measure Real Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure ℝ}
  {α p q K c c₁ c₂ : ℝ} {g : ℝ → E}

omit [NormedSpace ℝ E] in
/-- A function bounded by two different powers vanishes at the origin. -/
private theorem apply_zero_eq_zero (hqp : q < p) (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p)
    (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q) : g 0 = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa [hqp.ne] using hgq 0
  · simpa [hp] using hgp 0

/-- For continuous `g` with `g 0 = 0`, the integral over the positive half-line as an integral over
the levels of the right tail. -/
private theorem setIntegral_Ioi_eq_integral_quantile [IsProbabilityMeasure μ]
    (hg : Continuous g) (h0 : g 0 = 0) :
    ∫ x in Ioi 0, g x ∂μ = ∫ y in Ioo (0 : ℝ) 1, g (max (μ.quantile (1 - y)) 0) := by
  have h1 : ∫ x in Ioi 0, g x ∂μ = ∫ x, g (max x 0) ∂μ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    rcases lt_or_ge 0 x with hx | hx
    · simp [hx, hx.le]
    · simp [hx, h0]
  have h2 := setIntegral_comp_quantile_eq_integral μ (f := fun x ↦ g (max x 0))
    (by fun_prop : Continuous fun x : ℝ ↦ g (max x 0)).aestronglyMeasurable
  have h3 := (volume.measurePreserving_sub_left (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
    (fun u ↦ g (max (μ.quantile u) 0)) (Ioo 0 1)
  rw [h1, ← h2, ← h3]
  simp

/-- The generalized inverse of the right tail at the scale `t`: `w` lies below it exactly when
`z w ^ α < (w / t) ^ α μ (w / t, ∞)`. -/
private theorem lt_mul_max_quantile_iff [IsProbabilityMeasure μ] {t z w : ℝ} (ht : 0 < t)
    (hy : t ^ α * z ∈ Ioo 0 1) (hw : 0 < w) :
    w < t * max (μ.quantile (1 - t ^ α * z)) 0 ↔
      z * w ^ α < (w / t) ^ α * μ.real (Ioi (w / t)) := by
  have hwt : 0 < w / t := by positivity
  have hscale : w ^ α = t ^ α * (w / t) ^ α := by
    rw [← mul_rpow ht.le hwt.le, mul_div_cancel₀ w ht.ne']
  rw [← div_lt_iff₀' ht, lt_max_iff, or_iff_left hwt.not_gt, lt_quantile_one_sub_iff μ hy.1 hy.2,
    hscale, ← mul_lt_mul_iff_right₀ (rpow_pos_of_pos hwt α)]
  ring_nf

/-- A bound `C x ^ (-α)` for the right tail inverts to a bound for the rescaled inverse. -/
private theorem mul_max_quantile_le [IsProbabilityMeasure μ] (hα : 0 < α) {C t z : ℝ} (hC : 0 < C)
    (hCle : ∀ x > 0, x ^ α * μ.real (Ioi x) ≤ C) (ht : 0 < t) (hz : 0 < z)
    (hy : t ^ α * z ∈ Ioo 0 1) :
    t * max (μ.quantile (1 - t ^ α * z)) 0 ≤ (C / z) ^ α⁻¹ := by
  by_contra! hlt
  have := (lt_mul_max_quantile_iff ht hy (by positivity)).1 hlt
  rw [rpow_inv_rpow (by positivity) hα.ne', mul_div_cancel₀ _ hz.ne'] at this
  exact this.not_ge (hCle _ (by positivity))

/-- For a fixed `z > 0`, the level `t ^ α z` lies in `(0, 1)` for small `t > 0`. -/
private theorem eventually_rpow_mul_mem_Ioo (hα : 0 < α) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ α * z ∈ Ioo 0 1 := by
  filter_upwards [eventually_mul_rpow_lt_nhdsGT_zero hα z one_pos, self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  exact ⟨by positivity, by rwa [mul_comm]⟩

/-- The rescaled inverse of a power-law tail converges to the inverse of the power. -/
private theorem tendsto_mul_max_quantile [IsProbabilityMeasure μ] (hα : 0 < α)
    (h : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c)) (hc : 0 ≤ c) {z : ℝ}
    (hz : 0 < z) :
    Tendsto (fun t ↦ t * max (μ.quantile (1 - t ^ α * z)) 0) (𝓝[>] 0) (𝓝 ((c / z) ^ α⁻¹)) := by
  have hiff (w : ℝ) (hw : 0 < w) : ∀ᶠ t in 𝓝[>] 0, (w < t * max (μ.quantile (1 - t ^ α * z)) 0 ↔
      z * w ^ α < (w / t) ^ α * μ.real (Ioi (w / t))) := by
    filter_upwards [eventually_rpow_mul_mem_Ioo hα hz, self_mem_nhdsWithin] with t ht ht0
    exact lt_mul_max_quantile_iff ht0 ht hw
  have hlim (w : ℝ) (hw : 0 < w) : Tendsto (fun t ↦ (w / t) ^ α * μ.real (Ioi (w / t))) (𝓝[>] 0)
      (𝓝 c) :=
    h.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hw)
  refine tendsto_order.2 ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases lt_or_ge w 0 with hw0 | hw0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact hw0.trans_le (by positivity)
    obtain ⟨v, hwv, hv⟩ := exists_between hw
    have hv0 := hw0.trans_lt hwv
    have : z * v ^ α < c := by
      rwa [lt_rpow_inv_iff_of_pos hv0.le (by positivity) hα, lt_div_iff₀' hz] at hv
    filter_upwards [hiff v hv0, (hlim v hv0).eventually_const_lt this] with t h1 h2
    exact hwv.trans (h1.2 h2)
  · obtain ⟨v, hv, hvw⟩ := exists_between hw
    have hv0 : 0 < v := (by positivity : 0 ≤ (c / z) ^ α⁻¹).trans_lt hv
    have : c < z * v ^ α := by
      rwa [rpow_inv_lt_iff_of_pos (by positivity) hv0.le hα, div_lt_iff₀' hz] at hv
    filter_upwards [hiff v hv0, (hlim v hv0).eventually_lt_const this] with t h1 h2
    exact (not_lt.1 (h1.not.2 h2.not_gt)).trans_lt hvw

/-- For `q < α < p`, the smaller of the powers `p` and `q` of `(C / z) ^ (1 / α)` is integrable over
`z > 0`. -/
private theorem integrableOn_min_rpow (hα : 0 < α) (hq : q < α) (hp : α < p) {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun z : ℝ ↦ min (((C / z) ^ α⁻¹) ^ p) (((C / z) ^ α⁻¹) ^ q)) (Ioi 0) := by
  have hpow (r : ℝ) {z : ℝ} (hz : 0 < z) :
      ((C / z) ^ α⁻¹) ^ r = (C ^ α⁻¹) ^ r * z ^ (-(r / α)) := by
    rw [div_rpow hC hz.le, div_rpow (by positivity) (by positivity), ← rpow_mul hz.le,
      rpow_neg hz.le, div_eq_mul_inv, inv_mul_eq_div]
  refine (integrableOn_Ioi_min_rpow (A := (C ^ α⁻¹) ^ p) (B := (C ^ α⁻¹) ^ q)
    ((div_lt_one hα).2 hq) ((one_lt_div hα).2 hp) (by positivity) (by positivity)).congr_fun
    (fun z hz ↦ ?_) measurableSet_Ioi
  simp only [hpow p hz, hpow q hz]

/-- The rescaled integral over the positive half-line as an integral over the levels `z > 0`. -/
private theorem integral_indicator_comp_quantile [IsProbabilityMeasure μ] (hg : Continuous g)
    (h0 : g 0 = 0) {t : ℝ} (ht : 0 < t) :
    ∫ z in Ioi (0 : ℝ),
        (Ioo 0 1).indicator (fun y ↦ g (t * max (μ.quantile (1 - y)) 0)) (t ^ α * z) =
      t ^ (-α) • ∫ x in Ioi 0, g (t * x) ∂μ := by
  rw [integral_comp_mul_left_Ioi _ 0 (rpow_pos_of_pos ht α), mul_zero, rpow_neg ht.le,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self,
    setIntegral_Ioi_eq_integral_quantile (g := fun x ↦ g (t * x)) (by fun_prop) (by simp [h0])]

/-- The one-sided Abelian theorem for a probability measure. -/
private theorem tendsto_setIntegral_Ioi_comp_mul_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hq0 : 0 ≤ q) (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q)
    (h : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) • ∫ x in Ioi 0, g (t * x) ∂μ) (𝓝[>] 0)
      (𝓝 ((α * c) • ∫ x in Ioi 0, x ^ (-α - 1) • g x)) := by
  have hα : 0 < α := hq0.trans_lt hq
  have hp0 : 0 < p := hα.trans hp
  have h0 := apply_zero_eq_zero (hq.trans hp) hgp hgq
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hgp 1)
  have hc : 0 ≤ c := ge_of_tendsto h (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    positivity)
  obtain ⟨C, hC, hCle⟩ : ∃ C > 0, ∀ x > 0, x ^ α * μ.real (Ioi x) ≤ C := by
    obtain ⟨C, hCle⟩ := μ.exists_rpow_mul_real_Ioi_le hα.le h
    exact ⟨max C 1, by positivity, fun x hx ↦ (hCle x hx).trans (le_max_left _ _)⟩
  set R : ℝ → ℝ := fun y ↦ max (μ.quantile (1 - y)) 0
  set G : ℝ → ℝ → E := fun t z ↦ (Ioo 0 1).indicator (fun y ↦ g (t * R y)) (t ^ α * z)
  have hR : Measurable R := by fun_prop
  rw [← integral_Ioi_comp_div_rpow_inv g hα.le hc]
  refine (tendsto_integral_filter_of_dominated_convergence (F := G) _ ?_ ?_
    ((integrableOn_min_rpow hα hq hp hC.le).const_mul K) ?_).congr' ?_
  · refine .of_forall fun t ↦ ?_
    have : StronglyMeasurable fun y ↦ (Ioo (0 : ℝ) 1).indicator (fun y ↦ g (t * R y)) y :=
      (hg.comp_stronglyMeasurable (hR.const_mul t).stronglyMeasurable).indicator measurableSet_Ioo
    exact (this.comp_measurable (measurable_const_mul (t ^ α))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    by_cases hy : t ^ α * z ∈ Ioo 0 1
    swap
    · simp only [G, indicator_of_notMem hy, norm_zero]
      positivity
    simp only [G, indicator_of_mem hy]
    have hle : t * R (t ^ α * z) ≤ (C / z) ^ α⁻¹ := mul_max_quantile_le hα hC hCle ht hz hy
    have hnn : 0 ≤ t * R (t ^ α * z) := by positivity
    rw [mul_min_of_nonneg _ _ hK]
    refine le_min ((hgp _).trans ?_) ((hgq _).trans ?_) <;> rw [abs_of_nonneg hnn] <;> gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    refine ((hg.tendsto _).comp (tendsto_mul_max_quantile hα h hc hz)).congr' ?_
    filter_upwards [eventually_rpow_mul_mem_Ioo hα hz] with t ht
    exact (indicator_of_mem ht fun y ↦ g (t * R y)).symm
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact integral_indicator_comp_quantile hg h0 ht

/-- The one-sided Abelian theorem for a finite measure. -/
private theorem tendsto_setIntegral_Ioi_comp_mul [IsFiniteMeasure μ]
    (hq0 : 0 ≤ q) (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q)
    (h : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) • ∫ x in Ioi 0, g (t * x) ∂μ) (𝓝[>] 0)
      (𝓝 ((α * c) • ∫ x in Ioi 0, x ^ (-α - 1) • g x)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have : c = 0 := tendsto_nhds_unique h (by simp)
    simp [this]
  have : NeZero μ := ⟨hμ⟩
  have hm : μ.real univ ≠ 0 := by simp [measureReal_def, ENNReal.toReal_eq_zero_iff, hμ]
  have h' : Tendsto (fun x : ℝ ↦ x ^ α * ((μ univ)⁻¹ • μ).real (Ioi x)) atTop
      (𝓝 ((μ.real univ)⁻¹ * c)) := by
    refine (h.const_mul (μ.real univ)⁻¹).congr fun x ↦ ?_
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ← measureReal_def]
    ring
  have := (tendsto_setIntegral_Ioi_comp_mul_of_isProbabilityMeasure hq0 hq hp hg hgp hgq
    h').const_smul (μ.real univ)
  -- The total mass cancels against its inverse, in the limit and then in the integrals.
  have hlim : μ.real univ * (α * ((μ.real univ)⁻¹ * c)) = α * c := by field_simp
  rw [smul_smul, hlim] at this
  refine this.congr fun t ↦ ?_
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_comm (μ.real univ), smul_smul (μ.real univ), mul_inv_cancel₀ hm, one_smul]

/-- The Abelian theorem for exponents `0 ≤ q < α < p`. -/
private theorem tendsto_rpow_neg_smul_integral_comp_mul_of_nonneg [IsFiniteMeasure μ]
    (hq0 : 0 ≤ q) (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q)
    (h₁ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) • ∫ x, g (t * x) ∂μ) (𝓝[>] 0)
      (𝓝 ((α * c₁) • (∫ x in Ioi 0, x ^ (-α - 1) • g x) +
        (α * c₂) • ∫ x in Ioi 0, x ^ (-α - 1) • g (-x))) := by
  have h0 := apply_zero_eq_zero (hq.trans hp) hgp hgq
  have h₂' : Tendsto (fun x : ℝ ↦ x ^ α * (μ.map (fun x ↦ -x)).real (Ioi x)) atTop (𝓝 c₂) := by
    simpa only [Measure.map_neg_real_Ioi] using h₂
  have hneg := tendsto_setIntegral_Ioi_comp_mul (g := fun x ↦ g (-x)) hq0 hq hp (by fun_prop)
    (fun x ↦ by simpa using hgp (-x)) (fun x ↦ by simpa using hgq (-x)) h₂'
  refine ((tendsto_setIntegral_Ioi_comp_mul hq0 hq hp hg hgp hgq h₁).add hneg).congr fun t ↦ ?_
  have hint : Integrable (fun x ↦ g (t * x)) μ := by
    have hq' : Integrable (fun x ↦ |x| ^ q) μ :=
      aemeasurable_id'.integrable_abs_rpow_of_isBigO_tails hq0 hq
        (by simpa only [Ioi_def] using h₁.isBigO_one ℝ)
        (by simpa only [Iio_def] using h₂.isBigO_one ℝ)
    refine (hq'.const_mul (K * |t| ^ q)).mono'
      (by fun_prop : Continuous fun x ↦ g (t * x)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simpa [abs_mul, mul_rpow, mul_assoc] using hgq (t * x)
  have hIio : ∫ x in Ioi 0, g (-(t * x)) ∂(μ.map fun x ↦ -x) = ∫ x in Iic 0, g (t * x) ∂μ := by
    rw [setIntegral_map measurableSet_Ioi
      (by fun_prop : Continuous fun x ↦ g (-(t * x))).aestronglyMeasurable (by fun_prop)]
    simp only [mul_neg, neg_neg]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
      (fun x hx ↦ by simpa using (mem_preimage.1 hx).le) fun x hx ↦ ?_).symm
    have : x = 0 := le_antisymm hx.1 (by simpa using hx.2)
    simp [this, h0]
  rw [← smul_add, hIio, add_comm, intervalIntegral.integral_Iic_add_Ioi hint.integrableOn
    hint.integrableOn]

/-- The Abelian theorem for `α ≤ 0`, where the limit is zero. -/
private theorem tendsto_rpow_neg_smul_integral_comp_mul_of_nonpos [IsFiniteMeasure μ]
    (hα : α ≤ 0) (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) • ∫ x, g (t * x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hgq 1)
  -- `g` is bounded, by continuity near the origin and by `K` away from it.
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max C K, fun x ↦ ?_⟩
    rcases le_total |x| 1 with hx | hx
    · exact (hC x (abs_le.1 hx)).trans (le_max_left _ _)
    · exact ((hgq x).trans (mul_le_of_le_one_right hK
        (rpow_le_one_of_one_le_of_nonpos hx (hq.le.trans hα)))).trans (le_max_right _ _)
  have hint : Tendsto (fun t : ℝ ↦ ∫ x, g (t * x) ∂μ) (𝓝 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
      (F := fun t x ↦ g (t * x)) (f := fun _ ↦ 0) (fun _ ↦ C)
      (.of_forall fun t ↦ (by fun_prop : Continuous fun x ↦ g (t * x)).aestronglyMeasurable)
      (.of_forall fun t ↦ .of_forall fun x ↦ hC _) (integrable_const C)
      (.of_forall fun x ↦ by
        simpa [apply_zero_eq_zero (hq.trans hp) hgp hgq] using
          (by fun_prop : Continuous fun t ↦ g (t * x)).tendsto 0)
    simpa using this
  have hpow := (continuous_rpow_const (neg_nonneg.2 hα)).tendsto (0 : ℝ)
  simpa using (hpow.smul hint).mono_left nhdsWithin_le_nhds

/-- **An Abelian theorem for power-law tails.** Let `μ` be a finite measure on `ℝ` with
`x ^ α μ (x, ∞) → c₁` and `x ^ α μ (-∞, -x) → c₂` as `x → ∞`, and let `g` be continuous with
`‖g x‖ ≤ K |x| ^ p` and `‖g x‖ ≤ K |x| ^ q`, where `q < α < p`. Then `t ^ (-α) ∫ g (t x) dμ(x)`
converges, as `t` decreases to `0`, to the integral of `g` against the measure with density
`α c₁ x ^ (-α - 1)` on `(0, ∞)` and `α c₂ |x| ^ (-α - 1)` on `(-∞, 0)`. The constants `c₁` and `c₂`
may be zero. The theorem is of interest for `α > 0`; for `α ≤ 0` the limit is zero. -/
theorem tendsto_rpow_neg_smul_integral_comp_mul [IsFiniteMeasure μ]
    (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q)
    (h₁ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (h₂ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) :
    Tendsto (fun t : ℝ ↦ t ^ (-α) • ∫ x, g (t * x) ∂μ) (𝓝[>] 0)
      (𝓝 ((α * c₁) • (∫ x in Ioi 0, x ^ (-α - 1) • g x) +
        (α * c₂) • ∫ x in Ioi 0, x ^ (-α - 1) • g (-x))) := by
  rcases le_or_gt α 0 with hα | hα
  · have hc₁ := tendsto_nhds_unique h₁ (μ.tendsto_rpow_mul_measureReal_Ioi_of_nonpos hα)
    have hc₂ := tendsto_nhds_unique (by simpa only [Measure.map_neg_real_Ioi] using h₂)
      ((μ.map fun x ↦ -x).tendsto_rpow_mul_measureReal_Ioi_of_nonpos hα)
    simp only [hc₁, hc₂, mul_zero, zero_smul, add_zero]
    exact tendsto_rpow_neg_smul_integral_comp_mul_of_nonpos hα hq hp hg hgp hgq
  rcases le_or_gt 0 q with hq0 | hq0
  · exact tendsto_rpow_neg_smul_integral_comp_mul_of_nonneg hq0 hq hp hg hgp hgq h₁ h₂
  -- For `q < 0` the two bounds give `‖g x‖ ≤ K`.
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hgp 1)
  refine tendsto_rpow_neg_smul_integral_comp_mul_of_nonneg le_rfl hα hp hg hgp (fun x ↦ ?_) h₁ h₂
  rw [rpow_zero, mul_one]
  rcases le_total |x| 1 with hx | hx
  · exact (hgp x).trans
      (mul_le_of_le_one_right hK (rpow_le_one (abs_nonneg x) hx (hα.trans hp).le))
  · exact (hgq x).trans (mul_le_of_le_one_right hK (rpow_le_one_of_one_le_of_nonpos hx hq0.le))

/-- **Comparison of two measures with the same power-law tails.** If `x ^ α μ (x, ∞)` and
`x ^ α ν (x, ∞)` have the same limit as `x → ∞`, and likewise for the left tails, then the integrals
of `g (t x)` against `μ` and `ν` differ by `o(|t| ^ α)` as `t → 0`, for every continuous `g` with
`‖g x‖ ≤ K |x| ^ p` and `‖g x‖ ≤ K |x| ^ q`, where `q < α < p`. -/
theorem isLittleO_integral_comp_mul_sub [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hq : q < α) (hp : α < p) (hg : Continuous g)
    (hgp : ∀ x, ‖g x‖ ≤ K * |x| ^ p) (hgq : ∀ x, ‖g x‖ ≤ K * |x| ^ q)
    (hμ₁ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hμ₂ : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂))
    (hν₁ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Ioi x)) atTop (𝓝 c₁))
    (hν₂ : Tendsto (fun x : ℝ ↦ x ^ α * ν.real (Iio (-x))) atTop (𝓝 c₂)) :
    (fun t ↦ ∫ x, g (t * x) ∂μ - ∫ x, g (t * x) ∂ν) =o[𝓝 0] fun t : ℝ ↦ |t| ^ α := by
  have h0 : g 0 = 0 := apply_zero_eq_zero (hq.trans hp) hgp hgq
  -- The statement at `0` from the right, for any such `f`.
  have key (f : ℝ → E) (hf : Continuous f) (hfp : ∀ x, ‖f x‖ ≤ K * |x| ^ p)
      (hfq : ∀ x, ‖f x‖ ≤ K * |x| ^ q) :
      (fun t ↦ ∫ x, f (t * x) ∂μ - ∫ x, f (t * x) ∂ν) =o[𝓝[>] 0] fun t : ℝ ↦ |t| ^ α := by
    have h := (tendsto_rpow_neg_smul_integral_comp_mul hq hp hf hfp hfq hμ₁ hμ₂).sub
      (tendsto_rpow_neg_smul_integral_comp_mul hq hp hf hfp hfq hν₁ hν₂)
    rw [sub_self] at h
    refine isLittleO_norm_left.1
      ((isLittleO_iff_tendsto' ?_).2 ((tendsto_zero_iff_norm_tendsto_zero.1 h).congr' ?_))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      exact absurd h (by positivity)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), rpow_neg ht.le,
        abs_of_pos ht, inv_mul_eq_div]
  rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, isLittleO_sup, isLittleO_sup]
  refine ⟨⟨?_, key g hg hgp hgq⟩, isLittleO_pure.2 (by simp [h0])⟩
  have := (key (fun x ↦ g (-x)) (by fun_prop) (fun x ↦ by simpa using hgp (-x))
    (fun x ↦ by simpa using hgq (-x))).comp_tendsto
      (by simpa using tendsto_neg_nhdsLT (a := (0 : ℝ)))
  simpa [Function.comp_def] using this

end TauCeti
