/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Feller's weak law of large numbers and power-scaled weak laws

For an i.i.d. sequence `X : ℕ → Ω → ℝ` with partial sums `S n = ∑ i ∈ Finset.range n, X i`:

* **General centering (`0 < p < 2`)**: `∃ a, n ^ (-p⁻¹) * S n - a n → 0` in probability iff
  `r ^ p * P(|X 0| > r) → 0` (`TauCeti.exists_tendstoInMeasure_rpow_sub_iff`), with truncated-mean
  centering `a n = n ^ (1 - p⁻¹) * E[X 0; |X 0| ≤ n ^ p⁻¹]`
  (`TauCeti.tendstoInMeasure_rpow_sub_truncMean`).
* **Feller's weak law (`p = 1`)**: `S n / n → c` in probability iff `r * P(|X 0| > r) → 0` and
  `E[X 0; |X 0| ≤ r] → c` (`TauCeti.tendstoInMeasure_weakLaw_iff`), recovering Khintchine's weak
  law (`TauCeti.tendstoInMeasure_weakLaw_of_integrable`).
* **Exponents `p ∈ (0, 2)`, `p ≠ 1`**: `n ^ (-p⁻¹) * S n → c` in probability iff `c = 0`,
  `r ^ p * P(|X 0| > r) → 0`, and `1 < p → E[X 0] = 0`
  (`TauCeti.tendstoInMeasure_rpow_weakLaw_iff`). For `1 < p < 2`, `X 0` is integrable and
  `n ^ (-p⁻¹) * S n - n ^ (1 - p⁻¹) * E[X 0] → 0`
  (`TauCeti.tendstoInMeasure_rpow_sub_mean_of_one_lt`).

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 6.17, p. 138.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Theorem 2.2.12, p. 54.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-! ### Elementary helpers -/

private abbrev trunc (r : ℝ) : ℝ → ℝ := (Icc (-r) r).indicator id
private abbrev tailSet (r : ℝ) : Set ℝ := {x | r < |x|}
private abbrev symmLaw (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map fun q : ℝ × ℝ ↦ q.fst - q.snd

private lemma measurableSet_tailSet (r : ℝ) : MeasurableSet (tailSet r) :=
  measurableSet_lt measurable_const continuous_abs.measurable
private lemma measurable_trunc (r : ℝ) : Measurable (trunc r) :=
  measurable_id.indicator measurableSet_Icc
private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Q : Measure α} [IsProbabilityMeasure Q] {f : α → β} (hf : AEMeasurable f Q) :
    IsProbabilityMeasure (Q.map f) := ⟨by
  rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]; simp⟩
private lemma abs_trunc_eq (r x : ℝ) : |trunc r x| = if |x| ≤ r then |x| else 0 := by
  by_cases hx : |x| ≤ r
  · simp [trunc, indicator_of_mem (mem_Icc.mpr (abs_le.mp hx)), hx]
  · simp [trunc, indicator_of_notMem (fun h ↦ hx (abs_le.mpr (mem_Icc.mp h))), hx]
private lemma map_tailReal_eq {Y : Ω → ℝ} (hY : AEMeasurable Y P) (r : ℝ) :
    P.real {ω | r < |Y ω|} = (P.map Y).real (tailSet r) :=
  (congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable hY (measurableSet_tailSet r))).symm
private lemma map_integral_trunc_eq {Y : Ω → ℝ} (hY : AEMeasurable Y P) (r : ℝ) :
    ∫ ω, trunc r (Y ω) ∂P = ∫ x, trunc r x ∂(P.map Y) :=
  (integral_map hY (measurable_trunc r).aestronglyMeasurable).symm
private lemma map_integral_id_eq {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    ∫ x, x ∂(P.map Y) = ∫ ω, Y ω ∂P := integral_map hY aestronglyMeasurable_id

private lemma exists_tail_bound {μ : Measure ℝ} {p δ : ℝ} (hδ : 0 < δ)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t, R ≤ t → t ^ p * μ.real (tailSet t) ≤ δ := by
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htail δ hδ
  refine ⟨max 1 R₀, le_max_left _ _, fun t ht ↦ ?_⟩
  have h := hR₀ t ((le_max_right 1 R₀).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg
    (zero_le_one.trans ((le_max_left 1 R₀).trans ht)) p) measureReal_nonneg)] at h; exact h.le

private lemma measure_tail_le_ofReal {μ : Measure ℝ} [IsFiniteMeasure μ] {p t δ : ℝ} (ht0 : 0 < t)
    (hb : t ^ p * μ.real (tailSet t) ≤ δ) : μ (tailSet t) ≤ ENNReal.ofReal (δ * t ^ (-p)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal <| by
    rwa [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 p), mul_comm]

private lemma lintegral_Ioc_mul_rpow_le {a b c α : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hα : -1 < α) : ∫⁻ t in Ioc a b, ENNReal.ofReal (c * t ^ α) ≤
      ENNReal.ofReal (c * b ^ (α + 1) / (α + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) hα).left.const_mul c)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ ht ↦
        mul_nonneg hc (Real.rpow_nonneg (ha.trans ht.left.le) _)),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hα), ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg ha (α + 1))) hc) (by linarith))

private lemma tendsto_rpow_mul_tail_of_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ}
    (hq : 0 < q) (hint : Integrable (fun x : ℝ ↦ |x| ^ q) μ) :
    Tendsto (fun r : ℝ ↦ r ^ q * μ.real (tailSet r)) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦ by positivity) ?_ (by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ by simp]
    exact tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ |x| ^ q)
      (Eventually.of_forall fun r ↦ ((continuous_abs.measurable.pow_const q).indicator
        (measurableSet_tailSet r)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _)]
        exact indicator_le_self' (fun _ _ ↦ by positivity) _)
      hint (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop |x|).mono fun _ hr ↦ (indicator_of_notMem (not_lt.mpr hr) _).symm))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [integral_indicator (measurableSet_tailSet r), mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
    (measurableSet_tailSet r) fun _ hx ↦ Real.rpow_le_rpow hr (show r < _ from hx).le hq.le

/-! ### Layer-cake tail and truncated moment estimates -/

section Layercake
variable {μ : Measure ℝ}

private lemma lintegral_abs_trunc_rpow_le [IsProbabilityMeasure μ] {p q R r δ : ℝ}
    (hq : 0 < q) (hpq : p < q) (hR0 : 0 < R) (hRr : R ≤ r) (hδ : 0 ≤ δ)
    (hbound : ∀ t, R ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) :
    ∫⁻ x, ENNReal.ofReal (|trunc r x| ^ q) ∂μ ≤
      ENNReal.ofReal (R ^ q + q * δ / (q - p) * r ^ (q - p)) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ μ {x | t < |trunc r x|} * ENNReal.ofReal (t ^ (q - 1))
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp (measurable_trunc r)).aemeasurable hq,
    show Ioi (0 : ℝ) = Ioc 0 R ∪ (Ioc R r ∪ Ioi r) by
      rw [Ioc_union_Ioi_eq_Ioi hRr, Ioc_union_Ioi_eq_Ioi hR0.le],
    lintegral_union (measurableSet_Ioc.union measurableSet_Ioi)
      (by rw [Ioc_union_Ioi_eq_Ioi hRr]; exact Ioc_disjoint_Ioi_same),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h3 : ∫⁻ t in Ioi r, g t = 0 := setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by
    suffices {x | t < |trunc r x|} = ∅ by simp [g, this]
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, abs_trunc_eq]
    split_ifs <;> linarith [mem_Ioi.mp ht]
  have h1 : ∫⁻ t in Ioc 0 R, g t ≤ ENNReal.ofReal (R ^ q / q) :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ by
      simpa [g] using mul_le_mul_left (prob_le_one (μ := μ)) _).trans <| by
        simpa [show q - 1 + 1 = q by ring] using
          lintegral_Ioc_mul_rpow_le (c := 1) (α := q - 1) le_rfl hR0.le zero_le_one (by linarith)
  have h2 : ∫⁻ t in Ioc R r, g t ≤ ENNReal.ofReal (δ * r ^ (q - p) / (q - p)) :=
    (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by
      have ht0 : 0 < t := lt_trans hR0 ht.left
      refine (mul_le_mul_left ((measure_mono fun x hx ↦ by
        simp only [mem_ofPred_eq, abs_trunc_eq] at hx; split_ifs at hx <;> [assumption; linarith]
        ).trans (measure_tail_le_ofReal ht0 (hbound t ht.left.le))) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht0,
        show -p + (q - 1) = q - 1 - p by ring]
    ).trans <| by simpa [show q - 1 - p + 1 = q - p by ring] using
      lintegral_Ioc_mul_rpow_le (α := q - 1 - p) hR0.le hRr hδ (by linarith)
  have : 0 < q - p := sub_pos.mpr hpq; have : 0 ≤ r := hR0.le.trans hRr
  exact (mul_le_mul_right (by simpa [g, h3] using add_le_add h1 h2) _).trans_eq <| by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hq.le]
    congr 1; field_simp [hq.ne']

private lemma tendsto_rpow_sub_mul_integral_abs_trunc_rpow [IsProbabilityMeasure μ] {p q : ℝ}
    (hq : 0 < q) (hpq : p < q)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - q) * ∫ x, |trunc r x| ^ q ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε * (q - p) / (2 * q); have hδ : 0 < δ := by positivity
  obtain ⟨R, hR1, hbound⟩ := exists_tail_bound hδ htail
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (show Tendsto (fun r : ℝ ↦ R ^ q * r ^ (p - q))
    atTop (𝓝 0) by simpa using ((tendsto_rpow_neg_atTop (show 0 < q - p by linarith)).const_mul
      (R ^ q)).congr fun r ↦ by congr 2; ring) (ε / 2) (by positivity)
  refine ⟨max R R₁, fun r hr ↦ ?_⟩; have hr0 : 0 < r := by linarith [(le_max_left R R₁).trans hr]
  have hle : ∫ x, |trunc r x| ^ q ∂μ ≤ R ^ q + q * δ / (q - p) * r ^ (q - p) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      (show AEStronglyMeasurable (fun x : ℝ ↦ |trunc r x| ^ q) μ from
        ((continuous_abs.measurable.comp (measurable_trunc r)).pow_const q).aestronglyMeasurable)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_abs_trunc_rpow_le hq hpq
      (by linarith) ((le_max_left R R₁).trans hr) hδ.le hbound)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hR1r := hR₁ r ((le_max_right R R₁).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR1r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
    (integral_nonneg fun _ ↦ by positivity))]
  have : r ^ (p - q) * r ^ (q - p) = 1 := by rw [← Real.rpow_add hr0]; simp
  have : q * δ / (q - p) = ε / 2 := by
    dsimp only [δ]; field_simp [(show q - p ≠ 0 by linarith), hq.ne']
  nlinarith [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr0.le (p - q))]

private lemma lintegral_abs_gt_le [IsProbabilityMeasure μ] {p r δ : ℝ}
    (hp1 : 1 < p) (hr0 : 0 < r) (hδ : 0 < δ)
    (hbound : ∀ t, r ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) :
    ∫⁻ x in tailSet r, ENNReal.ofReal |x| ∂μ ≤
      ENNReal.ofReal (δ * r ^ (1 - p) + δ / (p - 1) * r ^ (1 - p)) := by
  rw [← lintegral_indicator (measurableSet_tailSet r),
    show ∫⁻ x, (tailSet r).indicator (fun y ↦ ENNReal.ofReal |y|) x ∂μ =
      ∫⁻ x, ENNReal.ofReal ((tailSet r).indicator (fun y ↦ |y|) x) ∂μ from
        lintegral_congr fun x ↦ by by_cases hx : x ∈ tailSet r <;> simp [hx],
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _)
      _) (continuous_abs.measurable.indicator (measurableSet_tailSet r)).aemeasurable,
    show Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r from (Ioc_union_Ioi_eq_Ioi hr0.le).symm,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (((setLIntegral_mono' (g := fun _ ↦ μ (tailSet r)) measurableSet_Ioc fun t ht ↦
      measure_mono fun x hx ↦ by
        by_contra h; simp only [mem_ofPred_eq, indicator_of_notMem h] at hx; linarith [ht.left]
      ).trans_eq (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm])).trans <|
      (mul_le_mul_right (measure_tail_le_ofReal hr0 (hbound r le_rfl)) _).trans_eq <| by
        rw [← ENNReal.ofReal_mul hr0.le, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg hr0.le]
        congr 1; ring) ?_
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ (measure_mono fun x hx ↦ by
    by_cases h : x ∈ tailSet r
    · simpa [indicator_of_mem h] using hx
    · simp only [mem_ofPred_eq, indicator_of_notMem h] at hx; linarith [mem_Ioi.mp ht]
    ).trans (measure_tail_le_ofReal (lt_trans hr0 ht) (hbound t ht.le))).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by linarith) hr0).const_mul δ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
      mul_nonneg hδ.le (Real.rpow_nonneg (lt_trans hr0 ht).le _)),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr0]
  congr 1; rw [show -p + 1 = -(p - 1) by ring, neg_div_neg_eq, show -(p - 1) = 1 - p by ring]; ring

private lemma integrable_id_of_tendsto_rpow_tail [IsProbabilityMeasure μ] {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) : Integrable id μ := by
  obtain ⟨R, hR1, hbound⟩ := exists_tail_bound zero_lt_one htail
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_add_compl _ (measurableSet_tailSet R)]
  refine ENNReal.add_lt_top.mpr ⟨by simpa only [id_eq, Real.eNorm_eq_ofReal_abs] using
    (lintegral_abs_gt_le hp1 (by linarith) zero_lt_one hbound).trans_lt ENNReal.ofReal_lt_top,
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal R) (measurableSet_tailSet R).compl fun _ hx ↦
      by rw [id_eq, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hx)
      ).trans_lt (by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private lemma tendsto_rpow_sub_one_mul_integral_tail [IsProbabilityMeasure μ] {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * (∫ x, x ∂μ - ∫ x, trunc r x ∂μ)) atTop (𝓝 0) := by
  have hint := integrable_id_of_tendsto_rpow_tail hp1 htail
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε * (p - 1) / (2 * p); have hδ : 0 < δ := by positivity
  obtain ⟨R, hR1, hbound⟩ := exists_tail_bound hδ htail
  refine ⟨R, fun r hr ↦ ?_⟩; have hr0 : 0 < r := by linarith
  have hdiff : ∫ x, x ∂μ - ∫ x, trunc r x ∂μ = ∫ x in tailSet r, x ∂μ := by
    have hadd := integral_add_compl (s := Icc (-r) r) (f := id) measurableSet_Icc hint
    rw [show (Icc (-r) r)ᶜ = tailSet r by ext x; simp [← abs_le]] at hadd
    simp only [id_eq] at hadd; rw [integral_indicator measurableSet_Icc, ← hadd]
    simp only [id_eq, add_sub_cancel_left]
  have habs_le : |∫ x in tailSet r, x ∂μ| ≤ δ * r ^ (1 - p) + δ / (p - 1) * r ^ (1 - p) := by
    have hnorm := abs_integral_le_integral_abs (f := id) (μ := μ.restrict (tailSet r))
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hint.norm.integrableOn.aestronglyMeasurable] at hnorm
    exact hnorm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_abs_gt_le hp1 hr0 hδ
      fun t ht ↦ hbound t (hr.trans ht))).trans_eq (ENNReal.toReal_ofReal (by positivity)))
  have : r ^ (p - 1) * r ^ (1 - p) = 1 := by rw [← Real.rpow_add hr0]; simp
  have : δ + δ / (p - 1) = ε / 2 := by
    dsimp only [δ]; field_simp [(show p - 1 ≠ 0 by linarith), (show p ≠ 0 by linarith)]; ring
  rw [Real.dist_eq, sub_zero, hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  nlinarith [mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hr0.le (p - 1))]

private lemma tendsto_integral_trunc_iff_nat [IsProbabilityMeasure μ]
    (htail : Tendsto (fun r : ℝ ↦ r * μ.real (tailSet r)) atTop (𝓝 0)) (c : ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ x, trunc r x ∂μ) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ ↦ ∫ x, trunc n x ∂μ) atTop (𝓝 c) := by
  refine ⟨fun h ↦ h.comp tendsto_natCast_atTop_atTop, fun h ↦ ?_⟩
  have hdiff : Tendsto (fun r : ℝ ↦ ∫ x, trunc r x ∂μ - ∫ x, trunc ⌊r⌋₊ x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r : ℝ ↦ 2 * ((⌊r⌋₊ : ℝ) * μ.real (tailSet ⌊r⌋₊))) ?_
      (by simpa using (htail.comp (tendsto_natCast_atTop_atTop.comp
        tendsto_nat_floor_atTop)).const_mul 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hn1 : (1 : ℝ) ≤ ⌊r⌋₊ := Nat.one_le_cast.mpr (Nat.le_floor (by exact_mod_cast hr))
    have hnr : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
    rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
      ← setIntegral_sdiff measurableSet_Icc (Integrable.of_bound aestronglyMeasurable_id r
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦ by
          rw [Real.norm_eq_abs]; exact abs_le.mpr hx)) (Icc_subset_Icc (by linarith) hnr)]
    have hle := (norm_setIntegral_le_of_norm_le_const (C := r) (f := id)
      (s := Icc (-r) r \ Icc (-(⌊r⌋₊ : ℝ)) ⌊r⌋₊) (measure_lt_top μ _) fun _ hx ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr hx.left).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (show Icc (-r) r \ Icc (-(⌊r⌋₊ : ℝ)) ⌊r⌋₊ ⊆
        tailSet ⌊r⌋₊ from fun _ hx ↦ lt_of_not_ge fun h' ↦ hx.right (abs_le.mp h'))) (by linarith))
    have : r ≤ 2 * (⌊r⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one r]
    nlinarith [measureReal_nonneg (μ := μ) (s := tailSet ⌊r⌋₊)]
  simpa using hdiff.add (h.comp tendsto_nat_floor_atTop)

end Layercake

/-! ### Sufficiency via truncation and Chebyshev's inequality -/

private lemma measureReal_chebyshev_trunc_sum (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    P.real {ω | ε * a ≤ |∑ i ∈ Finset.range n, trunc a (X i ω) -
        (n : ℝ) * ∫ ω', trunc a (X 0 ω') ∂P|} ≤
      (n : ℝ) * (∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0))) / (ε * a) ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun i ↦ trunc a ∘ X i
  have hY (i : ℕ) : MemLp (Y i) 2 P := MemLp.of_bound ((measurable_trunc a).comp_aemeasurable
    (hident i).aemeasurable_fst).aestronglyMeasurable a (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Y, Function.comp_apply]; rw [abs_trunc_eq]
      split_ifs <;> linarith)
  have hsum : (∑ i ∈ Finset.range n, Y i) = fun ω ↦ ∑ i ∈ Finset.range n, Y i ω :=
    funext fun ω ↦ Finset.sum_apply ω (Finset.range n) Y
  have hmean : P[∑ i ∈ Finset.range n, Y i] = (n : ℝ) * ∫ ω', Y 0 ω' ∂P := by
    rw [hsum, integral_finsetSum _ fun i _ ↦ (hY i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ ((hident i).comp (measurable_trunc a)).integral_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvar : variance (∑ i ∈ Finset.range n, Y i) P ≤
      (n : ℝ) * ∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0)) := by
    rw [IndepFun.variance_sum (fun i _ ↦ hY i)
      (fun _ _ _ _ hij ↦ (hindep.comp (fun _ ↦ trunc a) (fun _ ↦ measurable_trunc a)).indepFun hij)]
    refine (Finset.sum_le_sum fun i _ ↦ variance_le_expectation_sq
      (hY i).aestronglyMeasurable).trans_eq <| (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    dsimp only [Pi.pow_apply]
    exact (((hident i).comp ((measurable_trunc a).pow_const 2)).integral_eq).trans <| by
      dsimp only [Function.comp_apply]
      rw [← integral_map (hident 0).aemeasurable_fst
        ((measurable_trunc a).pow_const 2).aestronglyMeasurable]; simp [trunc]
  have hm := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) fun i _ ↦ hY i)
    (mul_pos hε ha)
  rw [hmean, hsum] at hm; rw [hsum] at hvar; rw [measureReal_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans
    (div_le_div_of_nonneg_right hvar (sq_nonneg _))

private lemma measureReal_rpow_sum_sub_truncMean_le (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) : let a : ℝ := (n : ℝ) ^ p⁻¹
    P.real {ω | ε ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
        (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc a (X 0 ω') ∂P|} ≤
      (n : ℝ) * P.real {ω | a < |X 0 ω|} +
        a ^ (p - 2) * (∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0))) / ε ^ 2 := by
  intro a; have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have ha : 0 < a := Real.rpow_pos_of_pos hn0 p⁻¹
  have hsub : {ω | ε ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc a (X 0 ω') ∂P|} ⊆
      (⋃ i ∈ Finset.range n, {ω | a < |X i ω|}) ∪ {ω | ε * a ≤
        |∑ i ∈ Finset.range n, trunc a (X i ω) - (n : ℝ) * ∫ ω', trunc a (X 0 ω') ∂P|} := by
    intro ω hω; by_cases hbig : ∃ i ∈ Finset.range n, a < |X i ω|
    · obtain ⟨i, hi, hlt⟩ := hbig; exact Or.inl (mem_biUnion hi hlt)
    · right; push Not at hbig
      rw [mem_ofPred_eq, show ∑ i ∈ Finset.range n, X i ω = ∑ i ∈ Finset.range n, trunc a (X i ω)
        from Finset.sum_congr rfl fun i hi ↦ (indicator_of_mem (abs_le.mp (hbig i hi)) id).symm,
        Real.rpow_neg hn0.le p⁻¹, Real.rpow_sub hn0, Real.rpow_one, div_eq_inv_mul, mul_assoc,
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, le_div_iff₀ ha] at hω
      simpa only [mem_ofPred_eq, mul_comm] using hω
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add
    ((measureReal_biUnion_finset_le _ _).trans_eq <| by
      rw [Finset.sum_congr rfl fun i _ ↦ (show P.real {ω | a < |X i ω|} = P.real {ω | a < |X 0 ω|}
        by rw [map_tailReal_eq (hident i).aemeasurable_fst, (hident i).map_eq,
          ← map_tailReal_eq (hident 0).aemeasurable_fst]),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    ((measureReal_chebyshev_trunc_sum hindep hident n ha hε).trans_eq <| by
      rw [show a ^ (p - 2) = (n : ℝ) / a ^ 2 by rw [Real.rpow_sub ha, Real.rpow_two,
        show a ^ p = n by dsimp only [a]; rw [← Real.rpow_mul hn0.le, inv_mul_cancel₀ hp.ne',
          Real.rpow_one]], mul_pow]; ring))

/-- **Feller–Marcinkiewicz–Zygmund weak law with truncated-mean centering.** For `0 < p < 2` and
an i.i.d. sequence `X` with `r ^ p * P(|X 0| > r) → 0`, the scaled sums `n ^ (-p⁻¹) * S n`
centered by `n ^ (1 - p⁻¹) * E[X 0; |X 0| ≤ n ^ p⁻¹]` converge to `0` in probability. -/
theorem tendstoInMeasure_rpow_sub_truncMean (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', (Icc (-((n : ℝ) ^ p⁻¹)) ((n : ℝ) ^ p⁻¹)).indicator id (X 0 ω') ∂P)
      atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  have ha_top := (tendsto_rpow_atTop (inv_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) ^ p⁻¹ < |X 0 ω|}) atTop (𝓝 0) :=
    (htail.comp ha_top).congr' <| (eventually_ge_atTop 1).mono fun n _ ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_cancel₀ hp.ne', Real.rpow_one]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((eventually_ge_atTop 1).mono fun n hn ↦ by simpa only [sub_zero, Real.norm_eq_abs,
      Function.comp_apply] using measureReal_rpow_sum_sub_truncMean_le hindep hident hp hn hε)
    (by simpa only [zero_div, add_zero, Function.comp_apply] using h1.add <|
      ((tendsto_rpow_sub_mul_integral_abs_trunc_rpow zero_lt_two hp2
        (htail.congr fun r ↦ by rw [map_tailReal_eq (hident 0).aemeasurable_fst])).comp ha_top
        ).div_const (ε ^ 2))

/-! ### Necessity of the tail condition via characteristic functions -/

private lemma one_sub_norm_charFun_sq_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s δ : ℝ}
    (hs : |s| ≤ 1) (hδ : 0 < δ) :
    1 - ‖charFun ρ s‖ ^ 2 ≤ 2 * δ + 4 * ρ.real {x | δ ≤ |x|} := by
  let S : Set ℝ := {x | δ ≤ |x|}
  have hms : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (s * x : ℝ))) ρ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have h2 : ‖(1 : ℂ) - charFun ρ s‖ ≤ δ + 2 * ρ.real S := by
    rw [show (1 : ℂ) - charFun ρ s = ∫ x, (1 - Complex.exp (Complex.I * (s * x : ℝ))) ∂ρ by
      rw [charFun_apply_real, integral_sub (integrable_const (1 : ℂ)) hint, integral_const,
        probReal_univ, one_smul]; congr with x; congr 1; push_cast; ring]
    refine ((norm_integral_le_integral_norm _).trans (integral_mono
      ((integrable_const (1 : ℂ)).sub hint).norm
      ((integrable_const δ).add ((integrable_const (2 : ℝ)).indicator hms)) fun x ↦ ?_)).trans_eq
      (by change ∫ x, (δ + S.indicator (fun _ ↦ (2 : ℝ)) x) ∂ρ = _
          rw [integral_add (integrable_const δ) ((integrable_const (2 : ℝ)).indicator hms),
            integral_const, integral_indicator_const _ hms]; simp [mul_comm])
    change ‖1 - Complex.exp (Complex.I * (s * x : ℝ))‖ ≤ δ + S.indicator (fun _ ↦ (2 : ℝ)) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hle : ‖(1 : ℂ) - Complex.exp (Complex.I * (s * x : ℝ))‖ ≤ 2 := (norm_sub_le _ _).trans
        (by rw [norm_one, mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num)
      linarith
    · rw [indicator_of_notMem hx, add_zero, norm_sub_rev]
      have hre := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * x)
      rw [Real.norm_eq_abs, abs_mul] at hre
      nlinarith [mul_le_mul hs (lt_of_not_ge hx).le (abs_nonneg x) zero_le_one]
  nlinarith [norm_charFun_le_one (μ := ρ) s, norm_nonneg (charFun ρ s),
    show 1 - ‖charFun ρ s‖ ≤ ‖(1 : ℂ) - charFun ρ s‖ by
      simpa using norm_sub_norm_le (1 : ℂ) (charFun ρ s)]

private lemma symm_tail_le_of_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {a M : ℝ}
    (ha : 0 < a) (hM : ∀ t ∈ Icc (-a⁻¹) a⁻¹, 1 - ‖charFun μ t‖ ^ 2 ≤ M) :
    (symmLaw μ).real (tailSet (2 * a)) ≤ 2 * M := by
  have hm : Measurable (fun q : ℝ × ℝ ↦ q.fst - q.snd) := measurable_fst.sub measurable_snd
  have : IsProbabilityMeasure (symmLaw μ) := isProb_map hm.aemeasurable
  have hcf (t : ℝ) : charFun (symmLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    let f : ℝ → ℂ := fun x ↦ Complex.exp ((t * x : ℝ) * Complex.I)
    rw [show (fun q : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * ((q.fst - q.snd : ℝ) : ℂ) * Complex.I)) =
        fun q ↦ f q.fst * starRingEnd ℂ (f q.snd) by
          ext q; dsimp only [f]; rw [← Complex.exp_conj, ← Complex.exp_add]
          congr 1; simp; ring,
      integral_prod_mul (f := f) (g := fun y ↦ starRingEnd ℂ (f y)), integral_conj,
      show ∫ x, f x ∂μ = charFun μ t by
        rw [charFun_apply_real]; congr with x; dsimp only [f]; congr 1; push_cast; ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb := measureReal_abs_gt_le_integral_charFun (μ := symmLaw μ) (show 0 < 2 * a by positivity)
  rw [neg_mul, show 2 * (2 * a)⁻¹ = a⁻¹ by field_simp [ha.ne']] at hb
  refine (hb.trans (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -a⁻¹) (b := a⁻¹) (f := fun t ↦ (1 : ℂ) - charFun (symmLaw μ) t) (C := M) fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith [inv_pos.mpr ha])] at ht
      have hnn : 0 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
        nlinarith [norm_charFun_le_one (μ := μ) t, norm_nonneg (charFun μ t)]
      rw [hcf t, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hnn]
      exact hM t ⟨ht.left.le, ht.right⟩).trans_eq
    (by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)])) (by positivity))).trans_eq
    (by field_simp [ha.ne'])

private lemma exists_desymmetrize_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ M > 0, ∀ r : ℝ, M ≤ r → μ.real (tailSet (2 * r)) ≤ 2 * (symmLaw μ).real (tailSet r) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun k : ℕ ↦ {y : ℝ | |y| ≤ (k : ℝ)})
    fun _ _ hij _ hy ↦ (show |(_ : ℝ)| ≤ _ from hy).trans (Nat.cast_le.mpr hij)
  rw [show (⋃ k : ℕ, {y : ℝ | |y| ≤ (k : ℝ)}) = univ from
    eq_univ_of_forall fun y ↦ mem_iUnion.mpr (exists_nat_ge |y|), measure_univ] at h
  obtain ⟨K, hK⟩ := (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℝ≥0∞).toReal))).exists
  refine ⟨max 1 (K : ℝ), by positivity, fun r hr ↦ ?_⟩
  have hprod : μ.real (tailSet (2 * r)) * μ.real {y | |y| ≤ (K : ℝ)} ≤
      (symmLaw μ).real (tailSet r) := by
    simp only [measureReal_def, ← ENNReal.toReal_mul, ← Measure.prod_prod]
    rw [Measure.map_apply (f := fun q : ℝ × ℝ ↦ q.fst - q.snd) (measurable_fst.sub measurable_snd)
      (measurableSet_tailSet r)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      simp only [mem_preimage, mem_ofPred_eq] at hx hy ⊢
      linarith [abs_sub_abs_le_abs_sub x y, (le_max_right 1 (K : ℝ)).trans hr])
  dsimp only [Function.comp_apply] at hK; rw [← measureReal_def] at hK
  linarith [mul_le_mul_of_nonneg_left hK (measureReal_nonneg (μ := μ) (s := tailSet (2 * r)))]

private lemma norm_charFun_scaled_sum_sub (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) (r b s : ℝ) :
    ‖charFun (P.map (fun ω ↦ r * ∑ i ∈ Finset.range n, X i ω - b)) s‖ =
      ‖charFun (P.map (X 0)) (r * s)‖ ^ n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsum_m : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst
  have hprod := (hindep.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    fun i _ ↦ (hident i).aemeasurable_fst
  rw [show (fun ω ↦ r * ∑ i ∈ Finset.range n, X i ω - b) =
      (· + (-b)) ∘ (fun ω ↦ r * ∑ i ∈ Finset.range n, X i ω) by ext ω; simp [sub_eq_add_neg],
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hsum_m.const_mul r),
    charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    charFun_map_mul_comp hsum_m r s, congrFun hprod (r * s), Finset.prod_apply,
    Finset.prod_congr rfl fun i _ ↦ by rw [(hident i).map_eq],
    Finset.prod_const, Finset.card_range, norm_pow]

private lemma symm_tail_le_of_sum_tail (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p η b : ℝ} {n : ℕ} (hn : 0 < n) (hη0 : 0 < η)
    (hη : η ≤ 1 / 2)
    (htail : P.real {ω | η / 4 ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - b|} ≤ η / 8) :
    (symmLaw (P.map (X 0))).real (tailSet (2 * (n : ℝ) ^ p⁻¹)) ≤ 4 * η / n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have han : 0 < (n : ℝ) ^ p⁻¹ := by positivity
  let Dn : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - b
  have hDn_m : AEMeasurable Dn P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _).sub_const _
  have : IsProbabilityMeasure (P.map Dn) := isProb_map hDn_m
  refine (symm_tail_le_of_bound (P.map (X 0)) (M := 2 * η / n) han fun t ht ↦ ?_).trans_eq (by ring)
  set s : ℝ := (n : ℝ) ^ p⁻¹ * t; set u : ℝ := ‖charFun (P.map (X 0)) t‖ ^ 2
  set x : ℝ := (n : ℝ) * (1 - u)
  have hs : |s| ≤ 1 := abs_le.mpr
    ⟨by simpa [mul_neg, mul_inv_cancel₀ han.ne'] using mul_le_mul_of_nonneg_left ht.left han.le,
     by simpa [mul_inv_cancel₀ han.ne'] using mul_le_mul_of_nonneg_left ht.right han.le⟩
  have hpow : 1 - u ^ n ≤ η := by
    have hmap : (P.map Dn).real {x | η / 4 ≤ |x|} ≤ η / 8 := by
      simp only [measureReal_def]; rwa [Measure.map_apply_of_aemeasurable hDn_m
        (measurableSet_le measurable_const continuous_abs.measurable)]
    rw [show u ^ n = ‖charFun (P.map Dn) s‖ ^ 2 by
      dsimp only [u]; rw [← pow_mul, mul_comm 2 n, pow_mul, ← show (n : ℝ) ^ (-p⁻¹) * s = t by
        rw [Real.rpow_neg hn0.le p⁻¹]; dsimp only [s]; field_simp [han.ne'],
        ← norm_charFun_scaled_sum_sub hindep hident n _ b s]]
    linarith [one_sub_norm_charFun_sq_le (P.map Dn) hs (show 0 < η / 4 by positivity)]
  have hmul := mul_le_mul_of_nonneg_right ((show 1 - η ≤ u ^ n by linarith).trans
    ((pow_le_pow_left₀ (sq_nonneg _)
      (show u ≤ Real.exp (u - 1) by linarith [Real.add_one_le_exp (u - 1)]) n).trans_eq
      (show Real.exp (u - 1) ^ n = Real.exp (-x) by
        rw [← Real.exp_natCast_mul]; congr 1; dsimp only [x]; ring))) (Real.exp_pos x).le
  rw [show Real.exp (-x) * Real.exp x = 1 by rw [← Real.exp_add]; simp] at hmul
  rw [le_div_iff₀ hn0, mul_comm]; nlinarith [Real.add_one_le_exp x]

private lemma tendsto_nat_mul_tail_four_mul (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (hconv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n) atTop (fun _ ↦ 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (P.map (X 0)).real (tailSet (4 * (n : ℝ) ^ p⁻¹)))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μ := isProb_map (hident 0).aemeasurable_fst
  obtain ⟨M, _, hdesym⟩ := exists_desymmetrize_tail μ
  rw [Metric.tendsto_atTop]; intro ε hε
  set η : ℝ := min (1 / 2) (ε / 16); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    ((tendstoInMeasure_iff_measureReal_norm.mp hconv) (η / 4) (by positivity)) (η / 8)
    (by positivity)
  obtain ⟨N₂, hN₂⟩ := (((tendsto_rpow_atTop (inv_pos.mpr hp)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (M / 2))).exists_forall_of_atTop
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsymm := symm_tail_le_of_sum_tail hindep hident hn1 hη_pos (min_le_left _ _) (by
    have h := hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    simpa only [sub_zero, Real.norm_eq_abs] using h.le)
  have hdes : μ.real (tailSet (4 * (n : ℝ) ^ p⁻¹)) ≤ 2 * (4 * η / n) := by
    have := hdesym (2 * (n : ℝ) ^ p⁻¹) (by linarith [(show M / 2 ≤ (n : ℝ) ^ p⁻¹ from
      hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn))])
    rw [show 2 * (2 * (n : ℝ) ^ p⁻¹) = 4 * (n : ℝ) ^ p⁻¹ by ring] at this; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)]
  linarith [mul_le_mul_of_nonneg_left hdes hn0.le,
    show (n : ℝ) * (2 * (4 * η / n)) = 8 * η by field_simp [hn0.ne']; ring,
    min_le_right (1 / 2 : ℝ) (ε / 16)]

/-- **Necessity of the tail condition (all `p > 0`).** If `n ^ (-p⁻¹) * S n - a n → 0` in
probability for some centering sequence `a : ℕ → ℝ`, then `r ^ p * P(|X 0| > r) → 0` as `r → ∞`. -/
theorem tendsto_rpow_mul_tail_of_exists_tendstoInMeasure (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (hconv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n) atTop (fun _ ↦ 0)) :
    Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : Measure ℝ := P.map (X 0)
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦ by positivity) ?_
    (by simpa using ((tendsto_nat_mul_tail_four_mul hindep hident hp hconv).comp
      (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hp).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))))).const_mul (2 * (4 : ℝ) ^ p))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with r hr
  set n : ℕ := ⌊(r / 4) ^ p⌋₊
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr
    (Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by linarith) hp.le))
  have h4n_le : 4 * (n : ℝ) ^ p⁻¹ ≤ r := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.floor_le (by positivity))
      (inv_nonneg.mpr hp.le)
    rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hp.ne', Real.rpow_one] at h1; linarith
  rw [map_tailReal_eq (hident 0).aemeasurable_fst, show r ^ p = (4 : ℝ) ^ p * (r / 4) ^ p by
    rw [← Real.mul_rpow (by norm_num) (by linarith), mul_div_cancel₀ _ (by norm_num)]]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (show (r / 4) ^ p ≤ 2 * (n : ℝ) by linarith [Nat.lt_floor_add_one ((r / 4) ^ p)])
    (by positivity : 0 ≤ (4 : ℝ) ^ p))
    (measureReal_mono (μ := μ) (show tailSet r ⊆ tailSet (4 * (n : ℝ) ^ p⁻¹) from
      fun _ hx ↦ lt_of_le_of_lt h4n_le hx)) measureReal_nonneg (by positivity)).trans_eq (by ring)

/-! ### Main weak law characterizations -/

private lemma tendsto_center_of_tendstoInMeasure [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    {b : ℕ → ℝ} {c : ℝ} (hc : TendstoInMeasure P f atTop (fun _ ↦ c))
    (hb : TendstoInMeasure P (fun n ω ↦ f n ω - b n) atTop (fun _ ↦ 0)) :
    Tendsto b atTop (𝓝 c) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hc hb; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
    simpa only [add_zero] using (hc (ε / 2) (by positivity)).add (hb (ε / 2) (by positivity)))
    (1 / 2) (by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]; by_contra hge; push Not at hge
  have h1 : (1 : ℝ) ≤ P.real {ω | ε / 2 ≤ ‖f n ω - c‖} +
      P.real {ω | ε / 2 ≤ ‖f n ω - b n - 0‖} := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono fun ω _ ↦ ?_).trans (measureReal_union_le _ _)
    simp only [mem_union, mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
    by_contra hnot; push Not at hnot
    have htri := abs_sub (f n ω - c) (f n ω - b n); rw [sub_sub_sub_cancel_left] at htri
    linarith [hnot.left, hnot.right]
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt; linarith

private lemma tendstoInMeasure_add_const_of_tendsto [IsFiniteMeasure P] {f : ℕ → Ω → ℝ}
    {d : ℕ → ℝ} {c : ℝ} (hf : TendstoInMeasure P (fun n ω ↦ f n ω - d n) atTop (fun _ ↦ 0))
    (hd : Tendsto d atTop (𝓝 c)) : TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd (ε / 2) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hf (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn; refine measureReal_mono fun ω hω ↦ ?_
  simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  have htri := abs_add_le (f n ω - d n) (d n - c); rw [sub_add_sub_cancel] at htri
  linarith [show |d n - c| < ε / 2 by simpa only [Real.dist_eq] using hN n hn]

private lemma tendstoInMeasure_div_natCast_iff_rpow_one [IsFiniteMeasure P] (f : ℕ → Ω → ℝ)
    (a : ℕ → ℝ) : TendstoInMeasure P (fun (n : ℕ) ω ↦ f n ω / n - a n) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 : ℝ)⁻¹) * f n ω - a n) atTop (fun _ ↦ 0) :=
  by simp only [tendstoInMeasure_iff_measureReal_norm]; exact forall₂_congr fun _ _ ↦
    tendsto_congr' <| (eventually_ge_atTop 1).mono fun n _ ↦ by
      simp [Real.rpow_neg (Nat.cast_nonneg n), div_eq_inv_mul]

/-- **Existence of centering for `n ^ (-p⁻¹) * S n` (`0 < p < 2`).** There exist centering
constants `a : ℕ → ℝ` with `n ^ (-p⁻¹) * S n - a n → 0` in probability iff
`r ^ p * P(|X 0| > r) → 0`. -/
theorem exists_tendstoInMeasure_rpow_sub_iff (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    (∃ a : ℕ → ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n) atTop (fun _ ↦ 0)) ↔
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) :=
  ⟨fun ⟨_, ha⟩ ↦ tendsto_rpow_mul_tail_of_exists_tendstoInMeasure hindep hident hp ha,
    fun htail ↦ ⟨_, tendstoInMeasure_rpow_sub_truncMean hindep hident hp hp2 htail⟩⟩

/-- **Feller's weak law with truncated-mean centering.** If `r * P(|X 0| > r) → 0`, then
`S n / n - E[X 0; |X 0| ≤ n] → 0` in probability. -/
theorem tendstoInMeasure_weakLaw_sub_truncMean (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n -
      ∫ ω', (Icc (-(n : ℝ)) n).indicator id (X 0 ω') ∂P) atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [tendstoInMeasure_div_natCast_iff_rpow_one]
  simpa only [inv_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one] using
    tendstoInMeasure_rpow_sub_truncMean hindep hident zero_lt_one one_lt_two
      (by simpa only [Real.rpow_one] using htail)

/-- **Existence of centering in Feller's weak law.** There exist constants `a : ℕ → ℝ` such that
`S n / n - a n → 0` in probability iff `r * P(|X 0| > r) → 0`. -/
theorem exists_tendstoInMeasure_weakLaw_sub_iff (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∃ a : ℕ → ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n - a n) atTop (fun _ ↦ 0)) ↔
      Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  simp_rw [tendstoInMeasure_div_natCast_iff_rpow_one]
  simpa only [Real.rpow_one] using
    exists_tendstoInMeasure_rpow_sub_iff hindep hident zero_lt_one one_lt_two

/-- **Feller's weak law of large numbers.** For an i.i.d. sequence `X`, `S n / n → c` in
probability iff `r * P(|X 0| > r) → 0` and `E[X 0; |X 0| ≤ r] → c` as `r → ∞`. -/
theorem tendstoInMeasure_weakLaw_iff (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (c : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (fun _ ↦ c) ↔
      Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ ↦ ∫ ω, (Icc (-r) r).indicator id (X 0 ω) ∂P) atTop (𝓝 c) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  refine ⟨fun hconv ↦ ?_, fun ⟨htail, hmean⟩ ↦ tendstoInMeasure_add_const_of_tendsto
    (tendstoInMeasure_weakLaw_sub_truncMean hindep hident htail)
    (hmean.comp tendsto_natCast_atTop_atTop)⟩
  have htail := (exists_tendstoInMeasure_weakLaw_sub_iff hindep hident).mp ⟨fun _ ↦ c, by
    simpa only [tendstoInMeasure_iff_measureReal_norm, sub_zero] using hconv⟩
  refine ⟨htail, ?_⟩; simp_rw [map_integral_trunc_eq (hident 0).aemeasurable_fst]
  refine (tendsto_integral_trunc_iff_nat
    (htail.congr fun r ↦ by rw [map_tailReal_eq (hident 0).aemeasurable_fst]) c).mpr ?_
  simpa [map_integral_trunc_eq (hident 0).aemeasurable_fst] using
    tendsto_center_of_tendstoInMeasure hconv
      (tendstoInMeasure_weakLaw_sub_truncMean hindep hident htail)

/-- **Centered `n ^ (-p⁻¹)` weak law for `1 < p < 2`.** If `1 < p < 2` and
`r ^ p * P(|X 0| > r) → 0`, then `X 0` is integrable and
`n ^ (-p⁻¹) * S n - n ^ (1 - p⁻¹) * E[X 0] → 0` in probability. -/
theorem tendstoInMeasure_rpow_sub_mean_of_one_lt (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    Integrable (X 0) P ∧ TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
        (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', X 0 ω' ∂P) atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  have htm : Tendsto (fun r : ℝ ↦ r ^ p * (P.map (X 0)).real (tailSet r)) atTop (𝓝 0) :=
    htail.congr fun r ↦ by rw [map_tailReal_eq (hident 0).aemeasurable_fst]
  refine ⟨(integrable_map_measure aestronglyMeasurable_id (hident 0).aemeasurable_fst).mp
    (integrable_id_of_tendsto_rpow_tail hp1 htm), ?_⟩
  have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', X 0 ω' ∂P -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc ((n : ℝ) ^ p⁻¹) (X 0 ω') ∂P) atTop (𝓝 0) :=
    ((tendsto_rpow_sub_one_mul_integral_tail hp1 htm).comp ((tendsto_rpow_atTop
      (inv_pos.mpr (by linarith))).comp tendsto_natCast_atTop_atTop)).congr' <|
      (eventually_ge_atTop 1).mono fun n _ ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (Nat.cast_nonneg n), show p⁻¹ * (p - 1) = 1 - p⁻¹ by
          field_simp [(by linarith : p ≠ 0)], map_integral_id_eq (hident 0).aemeasurable_fst,
          map_integral_trunc_eq (hident 0).aemeasurable_fst, mul_sub]
  refine tendstoInMeasure_add_const_of_tendsto (c := 0) ?_ (by simpa using hrem.neg)
  simpa only [sub_sub_sub_cancel_right] using
    tendstoInMeasure_rpow_sub_truncMean hindep hident (by linarith) hp2 htail

private lemma tendsto_truncMean_rpow_zero_of_lt_one (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc ((n : ℝ) ^ p⁻¹) (X 0 ω') ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ ((n : ℝ) ^ p⁻¹) ^ (p - 1) *
      ∫ x, |trunc ((n : ℝ) ^ p⁻¹) x| ^ (1 : ℝ) ∂(P.map (X 0)))
    ((eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), show p⁻¹ * (p - 1) = 1 - p⁻¹ by field_simp [hp.ne'],
        map_integral_trunc_eq (hident 0).aemeasurable_fst]
      simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    ((tendsto_rpow_sub_mul_integral_abs_trunc_rpow zero_lt_one hp1
      (htail.congr fun r ↦ by rw [map_tailReal_eq (hident 0).aemeasurable_fst])).comp
      ((tendsto_rpow_atTop (inv_pos.mpr hp)).comp tendsto_natCast_atTop_atTop))

/-- **Weak laws with exponent `p ≠ 1`.** For an i.i.d. sequence `X` and `p ∈ (0, 2)`, `p ≠ 1`,
`n ^ (-p⁻¹) * S n → c` in probability iff `c = 0`, `r ^ p * P(|X 0| > r) → 0`, and, when
`1 < p`, `E[X 0] = 0`. -/
theorem tendstoInMeasure_rpow_weakLaw_iff (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hp1 : p ≠ 1) (c : ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω) atTop
        (fun _ ↦ c) ↔ c = 0 ∧ Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
        (1 < p → ∫ ω, X 0 ω ∂P = 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine ⟨fun hconv ↦ ?_, fun ⟨hc, htail, hmean⟩ ↦ ?_⟩
  · have htail := tendsto_rpow_mul_tail_of_exists_tendstoInMeasure hindep hident hp (a := fun _ ↦ c)
      (by simpa only [tendstoInMeasure_iff_measureReal_norm, sub_zero] using hconv)
    rcases lt_or_gt_of_ne hp1 with hlt1 | hgt1
    · exact ⟨tendsto_nhds_unique (tendsto_center_of_tendstoInMeasure hconv
        (tendstoInMeasure_rpow_sub_truncMean hindep hident hp hp2 htail))
        (tendsto_truncMean_rpow_zero_of_lt_one hindep hident hp hlt1 htail), htail,
        fun h ↦ absurd h (not_lt.mpr hlt1.le)⟩
    · have hlim := tendsto_center_of_tendstoInMeasure hconv
        (tendstoInMeasure_rpow_sub_mean_of_one_lt hindep hident hgt1 hp2 htail).right
      have hE0 : ∫ ω', X 0 ω' ∂P = 0 := by
        by_contra hne
        exact not_tendsto_atTop_of_tendsto_nhds hlim.abs
          ((((tendsto_rpow_atTop (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt1))).comp
            tendsto_natCast_atTop_atTop).atTop_mul_const (abs_pos.mpr hne)).congr' <|
            (eventually_ge_atTop 1).mono fun n _ ↦ by
              dsimp only [Function.comp_apply]
              rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)])
      exact ⟨(by simpa [hE0] using hlim : (0 : ℝ) = c).symm, htail, fun _ ↦ hE0⟩
  · subst hc; rcases lt_or_gt_of_ne hp1 with hlt1 | hgt1
    · exact tendstoInMeasure_add_const_of_tendsto
        (tendstoInMeasure_rpow_sub_truncMean hindep hident hp hp2 htail)
        (tendsto_truncMean_rpow_zero_of_lt_one hindep hident hp hlt1 htail)
    · simpa [hmean hgt1] using
        (tendstoInMeasure_rpow_sub_mean_of_one_lt hindep hident hgt1 hp2 htail).right

/-- **Khintchine's weak law of large numbers**, recovered from Feller's weak law: an integrable
i.i.d. sequence satisfies `S n / n → E[X 0]` in probability. -/
theorem tendstoInMeasure_weakLaw_of_integrable (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop
      (fun _ ↦ ∫ ω, X 0 ω ∂P) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hident 0).aemeasurable_fst
  refine (tendstoInMeasure_weakLaw_iff hindep hident (∫ ω, X 0 ω ∂P)).mpr ⟨?_, ?_⟩
  · exact (tendsto_rpow_mul_tail_of_integrable zero_lt_one (by
      simpa only [id_eq, Real.rpow_one] using
        ((integrable_map_measure aestronglyMeasurable_id (hident 0).aemeasurable_fst).mpr hint).abs)
      ).congr fun r ↦ by rw [Real.rpow_one, map_tailReal_eq (hident 0).aemeasurable_fst]
  · exact tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |X 0 ω|)
      (Eventually.of_forall fun r ↦ ((measurable_trunc r).comp_aemeasurable
        (hident 0).aemeasurable_fst).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_trunc_eq]; split_ifs <;> [exact le_rfl; exact abs_nonneg _])
      hint.abs (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop |X 0 ω|).mono fun _ hr ↦ (indicator_of_mem (abs_le.mp hr) _).symm)

/-! ### Sharpness examples and negative controls -/

private lemma identDistrib_infinitePi_eval (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi fun _ ↦ μ) (Measure.infinitePi fun _ ↦ μ) := ⟨(measurable_pi_apply i
  ).aemeasurable, (measurable_pi_apply 0).aemeasurable, by simp [Measure.infinitePi_map_eval]⟩

/-- Sharpness of `p < 2`: i.i.d. standard Gaussians satisfy `r ^ 2 * P(|X 0| > r) → 0` and
`E[X 0] = 0`, yet `n ^ (-2⁻¹) * S n - a n` does not converge to `0` in probability for any
centering `a : ℕ → ℝ`. -/
example : let P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    Tendsto (fun r : ℝ ↦ r ^ (2 : ℝ) * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      ∫ ω, X 0 ω ∂P = 0 ∧ ∀ a : ℕ → ℝ, ¬ TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(2 : ℝ)⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n)
        atTop (fun _ ↦ 0) := by
  intro P X; have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident := identDistrib_infinitePi_eval (gaussianReal 0 1)
  have hmap0 : P.map (X 0) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ 0
  refine ⟨(tendsto_rpow_mul_tail_of_integrable zero_lt_two (by simpa only [id_eq, Real.rpow_two,
      sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)).congr fun r ↦ by
        rw [map_tailReal_eq (hident 0).aemeasurable_fst, hmap0],
    by rw [← map_integral_id_eq (hident 0).aemeasurable_fst, hmap0, integral_id_gaussianReal],
    fun a hconv ↦ ?_⟩
  set δ : ℝ := (1 - Real.exp (-1)) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)
  obtain ⟨n, hn1, hlt⟩ := ((eventually_ge_atTop 1).and (((tendstoInMeasure_iff_measureReal_norm.mp
    hconv) δ hδ).eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))).exists
  let Dn : (ℕ → ℝ) → ℝ := fun ω ↦ (n : ℝ) ^ (-(2 : ℝ)⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n
  have hDn_m : AEMeasurable Dn P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _).sub_const _
  have := isProb_map hDn_m; have hn0 : (0 : ℝ) < n := by positivity
  have hbound := one_sub_norm_charFun_sq_le (P.map Dn) (s := 1) (by norm_num) hδ
  rw [show ‖charFun (P.map Dn) 1‖ ^ 2 = Real.exp (-1) by
    have hsq : ((n : ℝ) ^ (-(2 : ℝ)⁻¹)) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]; norm_num; exact Real.rpow_neg_one _
    rw [norm_charFun_scaled_sum_sub hindep hident n _ (a n) 1, hmap0, mul_one, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, show ((↑((n : ℝ) ^ (-(2 : ℝ)⁻¹)) : ℂ) ^ 2 / 2) = (((n : ℝ)⁻¹ / 2 : ℝ) : ℂ)
        by push_cast [← hsq]; ring, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
      ← Real.exp_natCast_mul]
    congr 1; field_simp [hn0.ne']; ring] at hbound
  have hmap_d : (P.map Dn).real {x | δ ≤ |x|} < δ / 2 := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hDn_m
      (measurableSet_le measurable_const continuous_abs.measurable)]
    exact (by simpa only [measureReal_def, sub_zero, Real.norm_eq_abs] using hlt :
      (P {ω | δ ≤ |Dn ω|}).toReal < δ / 2)
  dsimp only [δ] at hbound hmap_d; linarith

/-- Sharpness of `p ≠ 1` and of `1 < p → E[X 0] = 0`: the i.i.d. constant-`1` sequence converges
at `p = 1` to `1 ≠ 0`, and satisfies the `p = 3 / 2` tail condition without converging to `0`. -/
example : let P := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (1 : ℝ)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (fun _ ↦ 1) ∧
      Tendsto (fun r : ℝ ↦ r ^ (3 / 2 : ℝ) * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      ¬ TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, X i ω) atTop (fun _ ↦ 0) := by
  intro P X; have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident := identDistrib_infinitePi_eval (Measure.dirac (1 : ℝ))
  have hmap0 : P.map (X 0) = Measure.dirac 1 := Measure.infinitePi_map_eval _ 0
  have hE : ∫ ω, X 0 ω ∂P = 1 := by
    rw [← map_integral_id_eq (hident 0).aemeasurable_fst, hmap0, integral_dirac]
  refine ⟨by
      simpa only [hE] using tendstoInMeasure_weakLaw_of_integrable hindep hident
        ((integrable_map_measure aestronglyMeasurable_id (hident 0).aemeasurable_fst).mp
          (by rw [hmap0]; exact integrable_dirac (by simp))),
    tendsto_const_nhds.congr' <| (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      dsimp only; rw [map_tailReal_eq (hident 0).aemeasurable_fst, hmap0, measureReal_def,
        Measure.dirac_apply' _ (measurableSet_tailSet r)]; simp [not_lt.mpr hr], ?_⟩
  rw [tendstoInMeasure_rpow_weakLaw_iff hindep hident (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨_, _, hmean⟩; linarith [hmean (by norm_num)]

/-- Negative control for the tail condition: for the Pareto law `P(X > r) = r⁻¹` (`r ≥ 1`),
`r * P(|X 0| > r) = 1 ↛ 0`, so no centering `a : ℕ → ℝ` makes `S n / n - a n → 0` in probability. -/
example : let μ : Measure ℝ :=
      volume.withDensity ((Ioi (1 : ℝ)).indicator fun x ↦ ENNReal.ofReal (x ^ (-2 : ℝ)))
    let P := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ (∀ r : ℝ, 1 ≤ r → r * μ.real {x | r < |x|} = 1) ∧
      ¬ ∃ a : ℕ → ℝ, TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n - a n) atTop (fun _ ↦ 0) := by
  intro μ P X
  have hint_Ioi (r : ℝ) (hr0 : 0 < r) :
      ∫⁻ x in Ioi r, ENNReal.ofReal (x ^ (-2 : ℝ)) = ENNReal.ofReal r⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hr0)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦ Real.rpow_nonneg (hr0.trans hx).le _),
      integral_Ioi_rpow_of_lt (by norm_num) hr0]; norm_num; rw [Real.rpow_neg_one]
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Ioi, hint_Ioi 1 zero_lt_one]; norm_num⟩
  have hrm (r : ℝ) (hr : 1 ≤ r) : r * μ.real (tailSet r) = 1 := by
    have hr0 : 0 < r := by linarith
    rw [measureReal_def, withDensity_apply _ (measurableSet_tailSet r),
      setLIntegral_indicator measurableSet_Ioi, show Ioi (1 : ℝ) ∩ tailSet r = Ioi r by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi]
        exact ⟨fun ⟨hx1, hx⟩ ↦ by rwa [abs_of_pos (zero_lt_one.trans hx1)] at hx,
          fun hxr ↦ ⟨lt_of_le_of_lt hr hxr, by rwa [abs_of_pos (hr0.trans hxr)]⟩⟩,
      hint_Ioi r hr0, ENNReal.toReal_ofReal (by positivity), mul_inv_cancel₀ hr0.ne']
  refine ⟨hprob, hrm, ?_⟩
  have hident := identDistrib_infinitePi_eval μ
  rw [exists_tendstoInMeasure_weakLaw_sub_iff (show iIndepFun X P from
    iIndepFun_infinitePi fun _ ↦ measurable_id) hident]
  exact fun hlim ↦ zero_ne_one <| tendsto_nhds_unique hlim <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      dsimp only; rw [map_tailReal_eq (hident 0).aemeasurable_fst, Measure.infinitePi_map_eval _ 0,
        hrm r hr]

end TauCeti
