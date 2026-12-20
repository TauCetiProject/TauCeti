/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of the quantile function

For an integrable law `μ` on `ℝ`, the quantile function `Q = μ.quantile` is integrable on the
closed interval `[0, 1]` of levels. For every law `μ`, the mean of the smaller of two independent
draws from `μ` is `2 ∫_0^1 ∫_(0,u] Q(v) dv du`: by inverse transform sampling the two draws are
`Q s` and `Q t` for independent uniform levels `s` and `t`, and the smaller one is `Q` at the
smaller level. Since `|x - y| = x + y - 2 min(x, y)`, this also gives the mean absolute difference
of the two draws from an integrable law.

## Main results

* `MeasureTheory.Measure.integrableOn_quantile_Icc`: the quantile function of an integrable law is
  integrable on `[0, 1]`.
* `MeasureTheory.Measure.integral_min_prod_self_eq`:
  `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`.
* `MeasureTheory.Measure.integral_abs_sub_prod_self_eq`:
  `∫ |x - y| d(μ ⊗ μ) = 2 ∫ x dμ - 4 ∫_0^1 ∫_(0,u] Q(v) dv du`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.Measure

/-- The quantile function of an integrable law is integrable on the closed interval `[0, 1]`. -/
theorem integrableOn_quantile_Icc (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) : IntegrableOn μ.quantile (Icc 0 1) :=
  (integrableOn_Icc_iff_integrableOn_Ioo).2 ((integrableOn_quantile_iff μ).2 hμ)

/-- For `t < 1`, the integral over `s ∈ (0, 1)` of the function that is `R s` for `s ≤ t` and `0`
otherwise is `∫_(0,t] R`. -/
private theorem setIntegral_indicator_fst_le (R : ℝ → ℝ) {t : ℝ} (ht : t < 1) :
    ∫ s in Ioo (0 : ℝ) 1, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ R p.1) (s, t) =
      ∫ s in Ioc 0 t, R s := by
  have hR : (fun s ↦ {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p ↦ R p.1) (s, t)) =
      (Iic t).indicator R := by
    ext s
    simp only [indicator_apply, mem_ofPred_eq, mem_Iic]
  rw [hR, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  congr 2
  ext v
  exact ⟨fun hv ↦ ⟨hv.2.1, hv.1⟩, fun hv ↦ ⟨hv.2, hv.1, hv.2.trans_lt ht⟩⟩

/-- Let `Q` be nondecreasing on `(0, 1)` with integrable negative part. If `t ↦ ∫_(0,t] Q` is
integrable on `(0, 1)`, then the function that is `Q s` for `s ≤ t` and `0` otherwise is integrable
on the unit square. -/
private theorem integrable_indicator_fst_le {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Ioo 0 1))
    (hneg : IntegrableOn (fun v ↦ max (-Q v) 0) (Ioo 0 1))
    (hg : IntegrableOn (fun t ↦ ∫ v in Ioc 0 t, Q v) (Ioo 0 1)) :
    Integrable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ Q p.1)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) := by
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ioo 0 1)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQ).aestronglyMeasurable
  have hle : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hN := (hneg.integrable.comp_fst (volume.restrict (Ioo 0 1))).indicator hle
  -- `Q` is integrable on `(0, t]` for every `t < 1`, since it is bounded above there.
  have hQt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : IntegrableOn Q (Ioc 0 t) := by
    have hsub : Ioc 0 t ⊆ Ioo (0 : ℝ) 1 := Ioc_subset_Ioo_right ht.2
    refine ((hneg.mono_set hsub).add (integrable_const |Q t|)).mono' (hQm.mono_set hsub) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    refine abs_le'.2 ⟨((hQ (hsub hv) ht hv.2).trans (le_abs_self _)).trans ?_, ?_⟩
    · exact le_add_of_nonneg_left (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  -- Tonelli for the positive part of `Q`.
  have hP : Integrable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator fun p ↦ max (Q p.1) 0)
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) := by
    refine (integrable_prod_iff'
      ((hQm.comp_fst.sup aestronglyMeasurable_const).indicator hle)).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpos : IntegrableOn (fun v ↦ max (Q v) 0) (Ioc 0 t) := (hQt ht).pos_part
      refine ((hpos.integrable_indicator measurableSet_Ioc).mono_measure
        Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [indicator_apply, hs.1]
    · refine (hg.integrable.add hN.integral_prod_right).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [Pi.add_apply, Pi.sup_apply, norm_indicator_eq_indicator_norm,
        Real.norm_of_nonneg (le_max_right _ _)]
      rw [setIntegral_indicator_fst_le (fun v ↦ max (-Q v) 0) ht.2,
        setIntegral_indicator_fst_le (fun v ↦ max (Q v) 0) ht.2, ← integral_add (hQt ht)
        (hneg.mono_set (Ioc_subset_Ioo_right ht.2))]
      simp only [← sub_eq_iff_eq_add.1 (max_zero_sub_eq_self _)]
  refine (hP.sub hN).congr (.of_forall fun p ↦ ?_)
  by_cases hp : p.1 ≤ p.2 <;> simp [hp]

/-- Let `Q` be nondecreasing on `(0, 1)`. If `∫_0^1 ∫_(0,u] Q(v) dv du` is not `0`, then
`(s, t) ↦ min (Q s) (Q t)` is integrable on the unit square. -/
private theorem integrable_min_of_integral_ne_zero {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Ioo 0 1))
    (h : ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, Q v ≠ 0) :
    Integrable (fun p : ℝ × ℝ ↦ min (Q p.1) (Q p.2))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) := by
  have hQm : AEStronglyMeasurable Q (volume.restrict (Ioo 0 1)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQ).aestronglyMeasurable
  -- `Q` is integrable on some `(0, u₀]`, so its negative part is integrable on `(0, 1)`.
  obtain ⟨u₀, hu₀, hne⟩ : ∃ u ∈ Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, Q v ≠ 0 := by
    by_contra! h0
    exact h (setIntegral_eq_zero_of_forall_eq_zero h0)
  have hneg : IntegrableOn (fun v ↦ max (-Q v) 0) (Ioo 0 1) := by
    have hQ₀ : IntegrableOn Q (Ioc 0 u₀) := .of_integral_ne_zero hne
    rw [← Ioc_union_Ioo_eq_Ioo hu₀.1.le hu₀.2]
    refine IntegrableOn.union hQ₀.neg.pos_part ((integrable_const |Q u₀|).mono'
      ((hQm.mono_set (Ioo_subset_Ioo_left hu₀.1.le)).neg.sup aestronglyMeasurable_const) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_neg (hQ hu₀ ⟨hu₀.1.trans hv.1, hv.2⟩ hv.1.le)).trans (neg_le_abs _))
      (abs_nonneg _)
  -- The minimum is `Q s` for `s ≤ t` and `Q t` for `t ≤ s`.
  have hF := integrable_indicator_fst_le hQ hneg (.of_integral_ne_zero h)
  refine (hF.norm.add hF.swap.norm).mono' (hQm.comp_fst.inf hQm.comp_snd) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  obtain h | h := le_total p.1 p.2
  · simp [h, hQ hp.1 hp.2 h]
  · simp [h, hQ hp.2 hp.1 h]

/-- For `Q` nondecreasing on `(0, 1)`, the integral of `(s, t) ↦ min (Q s) (Q t)` over the unit
square is `2 ∫_0^1 ∫_(0,u] Q(v) dv du`. Both sides are `0` if the minimum is not integrable. -/
private theorem integral_min_of_monotoneOn {Q : ℝ → ℝ} (hQ : MonotoneOn Q (Ioo 0 1)) :
    ∫ p, min (Q p.1) (Q p.2) ∂((volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1))) =
      2 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, Q v := by
  set U : Measure ℝ := volume.restrict (Ioo 0 1) with hUdef
  by_cases hmin : Integrable (fun p : ℝ × ℝ ↦ min (Q p.1) (Q p.2)) (U.prod U)
  swap
  · rw [integral_undef hmin, not_imp_comm.1 (integrable_min_of_integral_ne_zero hQ) hmin, mul_zero]
  have hU : ∀ᵐ p ∂U.prod U, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    rw [hUdef, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  -- The smaller of `Q s` and `Q t` is `Q s` for `s ≤ t` and `Q t` for `t < s`.
  set F : ℝ × ℝ → ℝ := {p | p.1 ≤ p.2}.indicator fun p ↦ Q p.1
  set G : ℝ × ℝ → ℝ := {p | p.2 < p.1}.indicator fun p ↦ Q p.2
  have hFi : Integrable F (U.prod U) := by
    refine (hmin.indicator (measurableSet_le measurable_fst measurable_snd)).congr ?_
    filter_upwards [hU] with p hp
    simp only [F, indicator_apply, mem_ofPred_eq]
    exact ite_congr rfl (fun h ↦ min_eq_left (hQ hp.1 hp.2 h)) fun _ ↦ rfl
  have hGi : Integrable G (U.prod U) := by
    refine (hmin.indicator (measurableSet_lt measurable_snd measurable_fst)).congr ?_
    filter_upwards [hU] with p hp
    simp only [G, indicator_apply, mem_ofPred_eq]
    exact ite_congr rfl (fun h ↦ min_eq_right (hQ hp.2 hp.1 h.le)) fun _ ↦ rfl
  have hF : ∫ p, F p ∂(U.prod U) = ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by
    rw [integral_prod_symm _ hFi]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ setIntegral_indicator_fst_le Q hu.2
  have hG : ∫ p, G p ∂(U.prod U) = ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by
    rw [integral_prod _ hGi]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hGu : (fun t ↦ G (u, t)) = (Iio u).indicator Q := by
      ext t
      simp only [G, indicator_apply, mem_ofPred_eq, mem_Iio]
    rw [hGu, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      integral_Ioc_eq_integral_Ioo]
    congr 2
    ext v
    exact ⟨fun hv ↦ ⟨hv.2.1, hv.1⟩, fun hv ↦ ⟨hv.2, hv.1, hv.2.trans hu.2⟩⟩
  calc ∫ p, min (Q p.1) (Q p.2) ∂(U.prod U) = ∫ p, (F p + G p) ∂(U.prod U) := by
        refine integral_congr_ae ?_
        filter_upwards [hU] with p hp
        obtain h | h := le_or_gt p.1 p.2
        · simp [F, G, h, hQ hp.1 hp.2 h]
        · simp [F, G, h, hQ hp.2 hp.1 h.le]
    _ = 2 * ∫ u, (∫ v in Ioc 0 u, Q v) ∂U := by rw [integral_add hFi hGi, hF, hG, two_mul]

/-- The mean of the smaller of two independent draws from a law `μ`, through its quantile function
`Q`: `∫ min(x, y) d(μ ⊗ μ) = 2 ∫_0^1 ∫_(0,u] Q(v) dv du`. No integrability is assumed: both sides
are `0` if the minimum is not integrable. -/
theorem integral_min_prod_self_eq (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    ∫ z, min z.1 z.2 ∂(μ.prod μ) =
      2 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, μ.quantile v := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  have hmp := (measurePreserving_quantile μ).prod (measurePreserving_quantile μ)
  rw [← integral_min_of_monotoneOn (monotoneOn_quantile μ)]
  conv_lhs => rw [← hmp.map_eq]
  exact integral_map hmp.aemeasurable (by fun_prop)

/-- **The mean absolute difference through the quantile function**: for an integrable law with
quantile function `Q`, `∫ |x - y| d(μ ⊗ μ) = 2 ∫ x dμ - 4 ∫_0^1 ∫_(0,u] Q(v) dv du`. -/
theorem integral_abs_sub_prod_self_eq (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ z, |z.1 - z.2| ∂(μ.prod μ) =
      2 * ∫ x, x ∂μ - 4 * ∫ u in Ioo (0 : ℝ) 1, ∫ v in Ioc 0 u, μ.quantile v := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · simp
  have h₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (μ.prod μ) := hμ.comp_fst μ
  have h₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (μ.prod μ) := hμ.comp_snd μ
  have habs (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
    rw [← max_sub_min_eq_abs', ← max_add_min x y]
    ring
  have hsum : Integrable (fun z : ℝ × ℝ ↦ z.1 + z.2) (μ.prod μ) := h₁.add h₂
  have hmin : Integrable (fun z : ℝ × ℝ ↦ 2 * min z.1 z.2) (μ.prod μ) := (h₁.inf h₂).const_mul 2
  simp_rw [habs]
  rw [integral_sub hsum hmin, integral_add h₁ h₂, integral_const_mul,
    integral_min_prod_self_eq μ, integral_fun_fst (fun x : ℝ ↦ x),
    integral_fun_snd (fun x : ℝ ↦ x)]
  simp only [probReal_univ, one_smul]
  ring

end MeasureTheory.Measure
