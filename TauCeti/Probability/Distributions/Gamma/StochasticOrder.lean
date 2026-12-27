/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.StochasticOrder.Basic
public import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.HasLaw

/-!
# Stochastic comparison of Gamma laws

Increasing the positive shape or decreasing the positive rate makes a Gamma variable
stochastically larger. The shape comparison comes from adding an independent positive Gamma
increment; the rate comparison comes from multiplying a positive Gamma variable by a constant
at least one. Equal shapes are handled without introducing a Gamma law of shape zero.

The cdf inequalities yield ordered interior quantiles and an almost surely ordered
common-uniform quantile coupling. Its marginals are the two Gamma laws by
`MeasureTheory.Measure.isCoupling_quantileCoupling`.

Conversely, under an ordered coupling, a negative moment of the smaller variable bounds that
of the larger, and an exponential moment of the larger bounds that of the smaller. The two
integrability thresholds recover the ordering of shapes and rates.

## Main results

* `cdf_gammaMeasure_le_of_shape_le`: cdfs decrease as the shape increases.
* `cdf_gammaMeasure_le_of_rate_le`: cdfs increase as the rate increases.
* `cdf_gammaMeasure_le`: simultaneous comparison of shape and rate.
* `quantile_gammaMeasure_le`: the corresponding interior quantile inequality.
* `ae_fst_le_snd_quantileCoupling_gammaMeasure`: the common-uniform ordered coupling.
* `TauCeti.likelihoodRatioLE_gammaMeasure`: in the likelihood ratio order, Gamma laws increase
  with the shape and decrease with the rate.
* `cdf_gammaMeasure_le_iff` and `TauCeti.likelihoodRatioLE_gammaMeasure_iff`: these parameter
  inequalities characterize the usual stochastic order, both hazard rate orders and the
  likelihood ratio order for positive shapes and rates.

The cdf, quantile and coupling results use `gammaMeasure_conv_gammaMeasure` and
`gammaMeasure_map_const_mul`. The likelihood ratio comparison comes from the density criterion
`TauCeti.likelihoodRatioLE_withDensity_of_forall`, applied to the Gamma densities on `(0, ∞)`.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Chapter 1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace TauCeti.Probability

variable {a b r s u : ℝ}

/-- Increasing the positive shape at a fixed positive rate decreases the Gamma cdf. -/
theorem cdf_gammaMeasure_le_of_shape_le (ha : 0 < a) (hr : 0 < r) (hab : a ≤ b)
    (x : ℝ) : cdf (gammaMeasure b r) x ≤ cdf (gammaMeasure a r) x := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have hdiff : 0 < b - a := sub_pos.mpr hab
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_gammaMeasure hdiff hr
  have hfst : HasLaw Prod.fst (gammaMeasure a r)
      ((gammaMeasure a r).prod (gammaMeasure (b - a) r)) := measurePreserving_fst.hasLaw
  have hsum : HasLaw (fun z : ℝ × ℝ ↦ z.1 + z.2) (gammaMeasure b r)
      ((gammaMeasure a r).prod (gammaMeasure (b - a) r)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.conv, gammaMeasure_conv_gammaMeasure ha hdiff hr, add_sub_cancel]
  refine hfst.cdf_le_of_ae_le hsum ?_ x
  filter_upwards [ae_mem_prod_Ioi_gammaMeasure] with z hz
  exact le_add_of_nonneg_right hz.2.le

/-- Increasing the positive rate at a fixed positive shape increases the Gamma cdf. -/
theorem cdf_gammaMeasure_le_of_rate_le (ha : 0 < a) (hs : 0 < s) (hsr : s ≤ r)
    (x : ℝ) : cdf (gammaMeasure a s) x ≤ cdf (gammaMeasure a r) x := by
  have hr : 0 < r := hs.trans_le hsr
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  have hscale : (gammaMeasure a r).map (r / s * ·) = gammaMeasure a s := by
    rw [gammaMeasure_map_const_mul (div_pos hr hs)]
    congr 1
    field_simp
  have hscaled : HasLaw (fun y : ℝ ↦ r / s * y) (gammaMeasure a s)
      (gammaMeasure a r) := ⟨by fun_prop, hscale⟩
  refine (HasLaw.id (μ := gammaMeasure a r)).cdf_le_of_ae_le hscaled ?_ x
  filter_upwards [ae_pos_gammaMeasure a r] with y hy
  exact le_mul_of_one_le_left hy.le ((le_div_iff₀ hs).2 (by simpa using hsr))

/-- A larger shape and smaller rate give a stochastically larger Gamma law, expressed as a
reversed cdf inequality. Only the smaller shape and smaller rate need positivity hypotheses. -/
theorem cdf_gammaMeasure_le (ha : 0 < a) (hs : 0 < s) (hab : a ≤ b) (hsr : s ≤ r)
    (x : ℝ) : cdf (gammaMeasure b s) x ≤ cdf (gammaMeasure a r) x :=
  (cdf_gammaMeasure_le_of_shape_le ha hs hab x).trans
    (cdf_gammaMeasure_le_of_rate_le ha hs hsr x)

/-- Gamma interior quantiles increase with shape and decrease with rate. -/
theorem quantile_gammaMeasure_le (ha : 0 < a) (hs : 0 < s) (hab : a ≤ b) (hsr : s ≤ r)
    (hu : u ∈ Set.Ioo 0 1) :
    (gammaMeasure a r).quantile u ≤ (gammaMeasure b s).quantile u :=
  (Measure.cdf_le_iff_quantile_le _ _).1 (cdf_gammaMeasure_le ha hs hab hsr) u hu.1 hu.2

/-- The common-uniform quantile coupling orders Gamma variables when their shapes increase
and their rates decrease. Its two marginals are the indicated Gamma laws. -/
theorem ae_fst_le_snd_quantileCoupling_gammaMeasure (ha : 0 < a) (hs : 0 < s)
    (hab : a ≤ b) (hsr : s ≤ r) :
    ∀ᵐ z ∂(gammaMeasure a r).quantileCoupling (gammaMeasure b s), z.1 ≤ z.2 :=
  Measure.ae_fst_le_snd_quantileCoupling _ _ (cdf_gammaMeasure_le ha hs hab hsr)

/-- Under a stochastic comparison the shapes must increase and the rates must decrease.
The two boundary moments suffice to detect any violation. -/
theorem cdf_gammaMeasure_le_iff (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) :
    (∀ x, cdf (gammaMeasure b s) x ≤ cdf (gammaMeasure a r) x) ↔ a ≤ b ∧ s ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, hsr⟩ ↦ cdf_gammaMeasure_le ha hs hab hsr⟩
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hs
  obtain ⟨π, hπ, hle⟩ := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le _ _).mpr h
  have hX : HasLaw Prod.fst (gammaMeasure a r) π := ⟨measurable_fst.aemeasurable, hπ.fst_eq⟩
  have hY : HasLaw Prod.snd (gammaMeasure b s) π := ⟨measurable_snd.aemeasurable, hπ.snd_eq⟩
  constructor
  · by_contra! hba
    have hneg := (hX.integrable_rpow_gammaMeasure_iff ha hr (-b)).mpr (neg_lt_neg hba)
    apply lt_irrefl (-b)
    apply (hY.integrable_rpow_gammaMeasure_iff hb hs (-b)).mp
    refine hneg.mono_nonneg ?_ ?_ ?_
    · exact (show Measurable (fun z : ℝ × ℝ ↦ z.2 ^ (-b)) by fun_prop).aestronglyMeasurable
    · filter_upwards [hY.ae (ae_pos_gammaMeasure b s)] with z hz
      exact Real.rpow_nonneg hz.le _
    · filter_upwards [hX.ae (ae_pos_gammaMeasure a r), hle] with z hz hxy
      exact Real.rpow_le_rpow_of_nonpos hz hxy (neg_nonpos.mpr hb.le)
  · by_contra! hrs
    have hexp := (hY.integrable_exp_mul_gammaMeasure_iff hb hs r).mpr hrs
    apply lt_irrefl r
    apply (hX.integrable_exp_mul_gammaMeasure_iff ha hr r).mp
    refine hexp.mono_nonneg (by fun_prop) (Filter.Eventually.of_forall fun _ ↦
      (Real.exp_pos _).le) ?_
    filter_upwards [hle] with z hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hr.le)

end TauCeti.Probability

namespace TauCeti

open Real Set

/-- **Gamma laws increase in the likelihood ratio order with the shape and decrease with the
rate**: `gammaMeasure a r ≤lr gammaMeasure b s` for `0 < a ≤ b` and `0 < s ≤ r`. On `(0, ∞)` the
density ratio is a positive multiple of `x ^ (b - a) e ^ ((r - s) x)`. -/
theorem likelihoodRatioLE_gammaMeasure {a b r s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (hsr : s ≤ r) : LikelihoodRatioLE (gammaMeasure a r) (gammaMeasure b s) := by
  have := isProbabilityMeasure_gammaMeasure ha (hs.trans_le hsr)
  have := isProbabilityMeasure_gammaMeasure (ha.trans_le hab) hs
  refine likelihoodRatioLE_withDensity_of_forall (f := (Ioi 0).indicator (gammaPDF a r))
    (g := (Ioi 0).indicator (gammaPDF b s))
    ((Probability.measurable_gammaPDF a r).indicator measurableSet_Ioi).aemeasurable
    ((Probability.measurable_gammaPDF b s).indicator measurableSet_Ioi).aemeasurable
    ((Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r).trans
      (withDensity_indicator measurableSet_Ioi _).symm)
    ((Probability.gammaMeasure_eq_withDensity_restrict_Ioi b s).trans
      (withDensity_indicator measurableSet_Ioi _).symm) fun x y hxy ↦ ?_
  by_cases hx : 0 < x
  swap
  · simp [indicator_of_notMem (mt mem_Ioi.1 hx)]
  have hy : 0 < y := hx.trans_le hxy
  have hΓa := Gamma_pos_of_pos ha
  have hΓb := Gamma_pos_of_pos (ha.trans_le hab)
  have hr : 0 < r := hs.trans_le hsr
  have hC (c e z : ℝ) (hc : 0 < c) (hz : 0 < z) (hΓ : 0 < Gamma e) :
      0 ≤ c ^ e / Gamma e * z ^ (e - 1) * exp (-(c * z)) :=
    mul_nonneg (mul_nonneg (div_nonneg (rpow_nonneg hc.le e) hΓ.le) (rpow_nonneg hz.le _))
      (exp_pos _).le
  simp only [indicator_of_mem (mem_Ioi.2 hx), indicator_of_mem (mem_Ioi.2 hy),
    gammaPDF_of_nonneg hx.le, gammaPDF_of_nonneg hy.le]
  rw [← ENNReal.ofReal_mul (hC r a y hr hy hΓa),
    ← ENNReal.ofReal_mul (hC r a x hr hx hΓa)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `x ^ (b - 1) y ^ (a - 1) ≤ x ^ (a - 1) y ^ (b - 1)` and `e ^ (-r y - s x) ≤ e ^ (-r x - s y)`.
  have hpow : x ^ (b - 1) * y ^ (a - 1) ≤ x ^ (a - 1) * y ^ (b - 1) := by
    rw [show b - 1 = a - 1 + (b - a) by ring, rpow_add hx, rpow_add hy]
    have := mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hxy (sub_nonneg.2 hab))
      (mul_nonneg (rpow_nonneg hx.le (a - 1)) (rpow_nonneg hy.le (a - 1)))
    linarith
  have hexp : exp (-(r * y)) * exp (-(s * x)) ≤ exp (-(r * x)) * exp (-(s * y)) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.2 hsr) (sub_nonneg.2 hxy)]
  calc r ^ a / Gamma a * y ^ (a - 1) * exp (-(r * y)) *
        (s ^ b / Gamma b * x ^ (b - 1) * exp (-(s * x)))
      = r ^ a / Gamma a * (s ^ b / Gamma b) * (x ^ (b - 1) * y ^ (a - 1)) *
          (exp (-(r * y)) * exp (-(s * x))) := by ring
    _ ≤ r ^ a / Gamma a * (s ^ b / Gamma b) * (x ^ (a - 1) * y ^ (b - 1)) *
          (exp (-(r * x)) * exp (-(s * y))) := by gcongr
    _ = r ^ a / Gamma a * x ^ (a - 1) * exp (-(r * x)) *
          (s ^ b / Gamma b * y ^ (b - 1) * exp (-(s * y))) := by ring

variable {a b r s : ℝ}

/-- The hazard rate order for Gamma laws is equivalent to the two parameter inequalities. -/
theorem hazardRateLE_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) :
    HazardRateLE (gammaMeasure a r) (gammaMeasure b s) ↔ a ≤ b ∧ s ≤ r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hs
  exact ⟨fun h ↦ (Probability.cdf_gammaMeasure_le_iff ha hr hb hs).mp h.cdf_le,
    fun ⟨hab, hsr⟩ ↦ (likelihoodRatioLE_gammaMeasure ha hab hs hsr).hazardRateLE⟩

/-- The reversed hazard rate order has the same parameter criterion for Gamma laws. -/
theorem reversedHazardRateLE_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hs : 0 < s) :
    ReversedHazardRateLE (gammaMeasure a r) (gammaMeasure b s) ↔ a ≤ b ∧ s ≤ r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hs
  exact ⟨fun h ↦ (Probability.cdf_gammaMeasure_le_iff ha hr hb hs).mp h.cdf_le,
    fun ⟨hab, hsr⟩ ↦ (likelihoodRatioLE_gammaMeasure ha hab hs hsr).reversedHazardRateLE⟩

/-- Gamma laws are ordered by likelihood ratio exactly when shape increases and rate decreases. -/
theorem likelihoodRatioLE_gammaMeasure_iff (ha : 0 < a) (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) :
    LikelihoodRatioLE (gammaMeasure a r) (gammaMeasure b s) ↔ a ≤ b ∧ s ≤ r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  exact ⟨fun h ↦ (hazardRateLE_gammaMeasure_iff ha hr hb hs).mp h.hazardRateLE,
    fun ⟨hab, hsr⟩ ↦ likelihoodRatioLE_gammaMeasure ha hab hs hsr⟩

/-- Increasing the rate and decreasing the shape reverses the comparison. -/
example : ¬ LikelihoodRatioLE (gammaMeasure 3 1) (gammaMeasure 2 2) := by
  rw [likelihoodRatioLE_gammaMeasure_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end TauCeti
