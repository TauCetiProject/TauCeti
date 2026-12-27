/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Wiener
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.PowerTail
import TauCeti.Probability.Moments.Tail.Basic
import TauCeti.Probability.StrongLaw

/-!
# Feller's weak law of large numbers and power-scaled weak laws

For an i.i.d. sequence `X : ℕ → Ω → ℝ` with partial sums `S n = ∑ i ∈ Finset.range n, X i`:

* **General centering (`0 < p < 2`)**: `∃ a, n ^ (-p⁻¹) * S n - a n → 0` in probability iff
  `r ^ p * P(|X 0| > r) → 0` (`TauCeti.exists_tendstoInMeasure_rpow_sub_iff`), with truncated-mean
  centering `a n = n ^ (1 - p⁻¹) * E[X 0; |X 0| ≤ n ^ p⁻¹]`
  (`TauCeti.tendstoInMeasure_rpow_sub_truncMean`, which only needs pairwise independence on a finite
  measure space).
* **Feller's weak law (`p = 1`)**: `S n / n → c` in probability iff `r * P(|X 0| > r) → 0` and
  `E[X 0; |X 0| ≤ r] → c` (`TauCeti.tendstoInMeasure_weakLaw_iff`), with truncated-mean centering
  `TauCeti.tendstoInMeasure_weakLaw_sub_truncMean` and centering characterization
  `TauCeti.exists_tendstoInMeasure_weakLaw_sub_iff`.
* **Exponents `p ∈ (0, 2)`, `p ≠ 1`**: `n ^ (-p⁻¹) * S n → c` in probability iff `c = 0`,
  `r ^ p * P(|X 0| > r) → 0`, and `1 < p → E[X 0] = 0`
  (`TauCeti.tendstoInMeasure_rpow_weakLaw_iff`). For `1 < p < 2`, `X 0` is integrable by
  `AEMeasurable.integrable_of_tendsto_weighted_tail` and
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

/-! ### Elementary helpers -/

private abbrev trunc (r : ℝ) : ℝ → ℝ := (Icc (-r) r).indicator id
private abbrev tailSet (r : ℝ) : Set ℝ := {x | r < |x|}
private abbrev symmLaw (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map fun q : ℝ × ℝ ↦ q.fst - q.snd

private lemma abs_trunc_eq (r x : ℝ) : |trunc r x| = if |x| ≤ r then |x| else 0 := by
  by_cases hx : |x| ≤ r
  · simp [trunc, indicator_of_mem (mem_Icc.mpr (abs_le.mp hx)), hx]
  · simp [trunc, indicator_of_notMem (fun h ↦ hx (abs_le.mpr (mem_Icc.mp h))), hx]

private lemma measure_tail_le_ofReal {μ : Measure ℝ} [IsFiniteMeasure μ] {p t δ : ℝ} (ht0 : 0 < t)
    (hb : t ^ p * μ.real (tailSet t) ≤ δ) : μ (tailSet t) ≤ ENNReal.ofReal (δ * t ^ (-p)) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal <| by
    rwa [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 p), mul_comm]

/-! ### Layer-cake tail and truncated moment estimates -/

section Layercake

variable {μ : Measure ℝ}

private lemma setLIntegral_Ioc_trunc_le [IsFiniteMeasure μ] {p q R δ : ℝ}
    (hpq : p < q) (hR0 : 0 ≤ R) (hbound : ∀ t, R ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) (r : ℝ) :
    ∫⁻ t in Ioc R r, μ {x | t < |trunc r x|} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (δ * r ^ (q - p) / (q - p)) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · simp [Ioc_eq_empty_of_le (hr0.trans hR0)]
  have hδ : 0 ≤ δ := (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_right R 1)) p)
    measureReal_nonneg).trans (hbound (max R 1) (le_max_left R 1))
  refine ((setLIntegral_mono' (g := fun t ↦ ENNReal.ofReal δ * ENNReal.ofReal (t ^ (q - 1 - p)))
    measurableSet_Ioc fun t ht ↦ by
      have ht0 : 0 < t := hR0.trans_lt ht.left
      refine (mul_le_mul_left ((measure_mono fun x hx ↦ by
        simp only [mem_ofPred_eq, abs_trunc_eq] at hx
        split_ifs at hx <;> [assumption; linarith]).trans
          (measure_tail_le_ofReal ht0 (hbound t ht.left.le))) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hδ, mul_assoc,
        ← Real.rpow_add ht0, show -p + (q - 1) = q - 1 - p by ring]
  ).trans (lintegral_mono_set (Ioc_subset_Ioc_left hR0))).trans_eq ?_
  rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm,
    lintegral_ofReal_rpow_Ioo (by linarith) hr0.le, ← ENNReal.ofReal_mul hδ,
    show q - 1 - p + 1 = q - p by ring, mul_div_assoc]

private lemma lintegral_abs_trunc_rpow_le [IsFiniteMeasure μ] {p q R r δ : ℝ}
    (hq : 0 < q) (hpq : p < q)
    (hbound : ∀ t, R ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) :
    ∫⁻ x, ENNReal.ofReal (|trunc r x| ^ q) ∂μ ≤
      ENNReal.ofReal (R ^ q) * μ univ + ENNReal.ofReal (q * δ / (q - p) * r ^ (q - p)) := by
  suffices h0 : ∀ R ≥ 0, (∀ t, R ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) →
      ∫⁻ x, ENNReal.ofReal (|trunc r x| ^ q) ∂μ ≤
        ENNReal.ofReal (R ^ q) * μ univ + ENNReal.ofReal (q * δ / (q - p) * r ^ (q - p)) by
    rcases le_or_gt 0 R with hR0 | hR0
    · exact h0 R hR0 hbound
    · refine (h0 0 le_rfl fun t ht ↦ hbound t (hR0.le.trans ht)).trans ?_
      rw [Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul, zero_add]
      exact le_add_self
  clear hbound R; intro R hR0 hbound
  rcases le_or_gt r R with hrR | hRr
  · refine le_trans ?_ le_self_add
    rw [← lintegral_const]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow (abs_nonneg _)
      (by rw [abs_trunc_eq]; split_ifs <;> linarith) hq.le
  let g : ℝ → ℝ≥0∞ := fun t ↦ μ {x | t < |trunc r x|} * ENNReal.ofReal (t ^ (q - 1))
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp (measurable_id.indicator measurableSet_Icc)).aemeasurable hq,
    show Ioi (0 : ℝ) = Ioc 0 R ∪ (Ioc R r ∪ Ioi r) by
      rw [Ioc_union_Ioi_eq_Ioi hRr.le, Ioc_union_Ioi_eq_Ioi hR0],
    lintegral_union (measurableSet_Ioc.union measurableSet_Ioi)
      (by rw [Ioc_union_Ioi_eq_Ioi hRr.le]; exact Ioc_disjoint_Ioi_same),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h3 : ∫⁻ t in Ioi r, g t = 0 := setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by
    have : {x | t < |trunc r x|} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      simp only [mem_ofPred_eq, abs_trunc_eq] at hx; split_ifs at hx <;> linarith [mem_Ioi.mp ht]
    simp [g, this]
  have h1 : ∫⁻ t in Ioc 0 R, g t ≤ μ univ * ENNReal.ofReal (R ^ q / q) :=
    (setLIntegral_mono' (g := fun t ↦ μ univ * ENNReal.ofReal (t ^ (q - 1))) measurableSet_Ioc
      fun _ _ ↦ mul_le_mul_left (measure_mono (subset_univ _)) _).trans_eq <| by
        rw [lintegral_const_mul _ (by fun_prop), setLIntegral_congr Ioo_ae_eq_Ioc.symm,
          lintegral_ofReal_rpow_Ioo (by linarith) hR0, sub_add_cancel]
  have h2 := setLIntegral_Ioc_trunc_le hpq hR0 hbound r
  refine (mul_le_mul_right (by simpa only [g, h3, add_zero] using add_le_add h1 h2) _).trans_eq ?_
  rw [mul_add, ← mul_assoc, mul_comm (ENNReal.ofReal q), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq.le,
    mul_div_cancel₀ _ hq.ne', mul_comm (μ univ)]
  congr 2; field_simp [hq.ne', (sub_pos.mpr hpq).ne']

private lemma tendsto_rpow_sub_mul_integral_abs_trunc_rpow_of_nonpos [IsFiniteMeasure μ]
    {p q : ℝ} (hpq : p < q) (hq : q ≤ 0) :
    Tendsto (fun r : ℝ ↦ r ^ (p - q) * ∫ x, |trunc r x| ^ q ∂μ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ r ^ (p - q)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hpq)
  rcases hq.eq_or_lt with rfl | hq
  · simpa [Real.rpow_zero] using hpow.mul_const (μ.real univ)
  by_cases hint : IntegrableOn (fun x : ℝ ↦ |x| ^ q) (Icc (-1) 1) μ
  · set F : ℝ → ℝ := (Icc (-1) 1).indicator (fun x ↦ |x| ^ q) + 1
    have hF : Integrable F μ := (integrable_indicator_iff measurableSet_Icc).mpr hint |>.add
      (integrable_const 1)
    refine squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (integral_nonneg fun _ ↦ by positivity))
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ mul_le_mul_of_nonneg_left
        (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hF (ae_of_all _ fun x ↦ ?_))
        (Real.rpow_nonneg (by linarith) _)) (by simpa using hpow.mul_const (∫ x, F x ∂μ))
    simp only [F, Pi.add_apply, Pi.one_apply, abs_trunc_eq]
    split_ifs with hxr
    · by_cases hx1 : |x| ≤ 1
      · rw [indicator_of_mem (abs_le.mp hx1)]; linarith
      · rw [indicator_of_notMem (fun h ↦ hx1 (abs_le.mpr h)), zero_add]
        exact Real.rpow_le_one_of_one_le_of_nonpos (not_le.mp hx1).le hq.le
    · rw [Real.zero_rpow hq.ne]
      exact add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) zero_le_one
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_)
    have hnot : ¬ Integrable (fun x ↦ |trunc r x| ^ q) μ := fun hi ↦ hint <|
      (hi.integrableOn (s := Icc (-1) 1)).congr_fun (fun x hx ↦ by
        simp [trunc, indicator_of_mem (Icc_subset_Icc (neg_le_neg hr) hr hx)]) measurableSet_Icc
    simp [integral_undef hnot]

private lemma tendsto_rpow_sub_mul_integral_abs_trunc_rpow [IsFiniteMeasure μ] {p q : ℝ}
    (hpq : p < q) (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - q) * ∫ x, |trunc r x| ^ q ∂μ) atTop (𝓝 0) := by
  rcases le_or_gt q 0 with hq | hq
  · exact tendsto_rpow_sub_mul_integral_abs_trunc_rpow_of_nonpos hpq hq
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε * (q - p) / (2 * q); have hδ : 0 < δ := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hδ))
  set R : ℝ := max 1 R₀
  have hbound (t : ℝ) (ht : R ≤ t) : t ^ p * μ.real (tailSet t) ≤ δ :=
    (hR₀ t ((le_max_right 1 R₀).trans ht)).le
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (show Tendsto
    (fun r : ℝ ↦ R ^ q * μ.real univ * r ^ (p - q)) atTop (𝓝 0) by
      simpa using ((tendsto_rpow_neg_atTop (show 0 < q - p by linarith)).const_mul
        (R ^ q * μ.real univ)).congr fun r ↦ by congr 2; ring) (ε / 2) (by positivity)
  refine ⟨max R R₁, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith [le_max_left (1 : ℝ) R₀, (le_max_left R R₁).trans hr]
  have hle : ∫ x, |trunc r x| ^ q ∂μ ≤ R ^ q * μ.real univ + q * δ / (q - p) * r ^ (q - p) := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ ↦ |trunc r x| ^ q)
      (ae_of_all _ fun _ ↦ by positivity)
      (((continuous_abs.measurable.comp (measurable_id.indicator measurableSet_Icc)).pow_const
        q).aestronglyMeasurable)]
    have htop : ENNReal.ofReal (R ^ q) * μ univ +
        ENNReal.ofReal (q * δ / (q - p) * r ^ (q - p)) ≠ ∞ := by finiteness
    refine (ENNReal.toReal_mono htop (lintegral_abs_trunc_rpow_le hq hpq hbound)).trans_eq ?_
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) q),
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hR1r := hR₁ r ((le_max_right R R₁).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR1r
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
    (integral_nonneg fun _ ↦ by positivity))]
  have : r ^ (p - q) * r ^ (q - p) = 1 := by rw [← Real.rpow_add hr0]; simp
  have : q * δ / (q - p) = ε / 2 := by
    dsimp only [δ]; field_simp [(show q - p ≠ 0 by linarith), hq.ne']
  nlinarith [mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr0.le (p - q))]

private lemma lintegral_abs_gt_le [IsFiniteMeasure μ] {p r δ : ℝ} (hp1 : 1 < p) (hr0 : 0 < r)
    (hbound : ∀ t, r ≤ t → t ^ p * μ.real (tailSet t) ≤ δ) :
    ∫⁻ x in tailSet r, ENNReal.ofReal |x| ∂μ ≤
      ENNReal.ofReal (δ * r ^ (1 - p) + δ / (p - 1) * r ^ (1 - p)) := by
  have hδ : 0 ≤ δ := (mul_nonneg (Real.rpow_nonneg hr0.le p) measureReal_nonneg).trans
    (hbound r le_rfl)
  have hmain := lintegral_rpow_le_of_measure_lt_le_rpow_mul (μ.restrict (tailSet r))
    (u := fun x : ℝ ↦ ENNReal.ofReal |x|) (p := 1) (ε := p) (m := r) (W := ENNReal.ofReal δ)
    zero_le_one hp1 hr0 fun t ht ↦ by
      have ht0 : 0 < t := hr0.trans ht
      have hsub : {x : ℝ | ENNReal.ofReal t < ENNReal.ofReal |x|} ⊆ tailSet t := fun x hx ↦
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp hx
      refine ((Measure.restrict_le_self _).trans ((measure_mono hsub).trans
        (measure_tail_le_ofReal ht0 (hbound t ht.le)))).trans_eq ?_
      rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
  simp only [ENNReal.rpow_one, Real.rpow_one, Measure.restrict_apply_univ] at hmain
  have hterm1 : ENNReal.ofReal r * μ (tailSet r) ≤ ENNReal.ofReal (δ * r ^ (1 - p)) :=
    (mul_le_mul_right (measure_tail_le_ofReal hr0 (hbound r le_rfl)) _).trans_eq <| by
      rw [← ENNReal.ofReal_mul hr0.le, Real.rpow_sub hr0, Real.rpow_one, Real.rpow_neg hr0.le]
      congr 1; ring
  refine hmain.trans ((add_le_add hterm1 le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma tendsto_rpow_sub_one_mul_integral_tail [IsFiniteMeasure μ] {p : ℝ} (hp1 : 1 < p)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (p - 1) * (∫ x, x ∂μ - ∫ x, trunc r x ∂μ)) atTop (𝓝 0) := by
  have hint : Integrable id μ := aemeasurable_id'.integrable_of_tendsto_weighted_tail hp1 htail
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := ε * (p - 1) / (2 * p); have hδ : 0 < δ := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hδ))
  set R : ℝ := max 1 R₀
  refine ⟨R, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left 1 R₀).trans hr)
  have hdiff : ∫ x, x ∂μ - ∫ x, trunc r x ∂μ = ∫ x in tailSet r, x ∂μ := by
    have hadd := integral_add_compl (s := Icc (-r) r) (f := id) measurableSet_Icc hint
    rw [show (Icc (-r) r)ᶜ = tailSet r by ext x; simp [← abs_le]] at hadd
    simp only [id_eq] at hadd; rw [integral_indicator measurableSet_Icc, ← hadd]
    simp only [id_eq, add_sub_cancel_left]
  have habs_le : |∫ x in tailSet r, x ∂μ| ≤ δ * r ^ (1 - p) + δ / (p - 1) * r ^ (1 - p) := by
    have hnorm := abs_integral_le_integral_abs (f := id) (μ := μ.restrict (tailSet r))
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      hint.norm.integrableOn.aestronglyMeasurable] at hnorm
    exact hnorm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_abs_gt_le hp1 hr0
      fun t ht ↦ (hR₀ t (((le_max_right 1 R₀).trans hr).trans ht)).le)).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))
  have : r ^ (p - 1) * r ^ (1 - p) = 1 := by rw [← Real.rpow_add hr0]; simp
  have : δ + δ / (p - 1) = ε / 2 := by
    dsimp only [δ]; field_simp [(show p - 1 ≠ 0 by linarith), (show p ≠ 0 by linarith)]; ring
  rw [Real.dist_eq, sub_zero, hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  nlinarith [mul_le_mul_of_nonneg_left habs_le (Real.rpow_nonneg hr0.le (p - 1))]

private lemma tendsto_truncMean_rpow_zero_of_lt_one [IsFiniteMeasure μ] {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (htail : Tendsto (fun r : ℝ ↦ r ^ p * μ.real (tailSet r)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - p⁻¹) * ∫ x, trunc ((n : ℝ) ^ p⁻¹) x ∂μ) atTop (𝓝 0) :=
  squeeze_zero_norm' (a := fun n : ℕ ↦ ((n : ℝ) ^ p⁻¹) ^ (p - 1) *
      ∫ x, |trunc ((n : ℝ) ^ p⁻¹) x| ^ (1 : ℝ) ∂μ)
    ((eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), show p⁻¹ * (p - 1) = 1 - p⁻¹ by field_simp [hp.ne']]
      simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    ((tendsto_rpow_sub_mul_integral_abs_trunc_rpow hp1 htail).comp
      ((tendsto_rpow_atTop (inv_pos.mpr hp)).comp tendsto_natCast_atTop_atTop))

private lemma tendsto_integral_trunc_iff_nat [IsFiniteMeasure μ]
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

section Sufficiency

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma measureReal_chebyshev_trunc_sum [IsFiniteMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    P.real {ω | ε * a ≤ |∑ i ∈ Finset.range n, trunc a (X i ω) -
        (n : ℝ) * ∫ ω', trunc a (X 0 ω') ∂P|} ≤
      (n : ℝ) * (∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0))) / (ε * a) ^ 2 := by
  have := (hindep zero_ne_one).isZeroOrProbabilityMeasure
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  have htrunc : Measurable (trunc a) := measurable_id.indicator measurableSet_Icc
  let Y : ℕ → Ω → ℝ := fun i ↦ trunc a ∘ X i
  have hY (i : ℕ) : MemLp (Y i) 2 P := MemLp.of_bound (htrunc.comp_aemeasurable
    (hident i).aemeasurable_fst).aestronglyMeasurable a (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Y, Function.comp_apply]; rw [abs_trunc_eq]
      split_ifs <;> linarith)
  have hsum : (∑ i ∈ Finset.range n, Y i) = fun ω ↦ ∑ i ∈ Finset.range n, Y i ω :=
    funext fun ω ↦ Finset.sum_apply ω (Finset.range n) Y
  have hmean : P[∑ i ∈ Finset.range n, Y i] = (n : ℝ) * ∫ ω', Y 0 ω' ∂P := by
    rw [hsum, integral_finsetSum _ fun i _ ↦ (hY i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦ ((hident i).comp htrunc).integral_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvar : variance (∑ i ∈ Finset.range n, Y i) P ≤
      (n : ℝ) * ∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0)) := by
    rw [IndepFun.variance_sum (fun i _ ↦ hY i)
      (fun _ _ _ _ hij ↦ (hindep hij).comp htrunc htrunc)]
    refine (Finset.sum_le_sum fun i _ ↦ variance_le_expectation_sq
      (hY i).aestronglyMeasurable).trans_eq <| (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    dsimp only [Pi.pow_apply]
    exact (((hident i).comp (htrunc.pow_const 2)).integral_eq).trans <| by
      dsimp only [Function.comp_apply]
      rw [← integral_map (hident 0).aemeasurable_fst (htrunc.pow_const 2).aestronglyMeasurable]
      simp [trunc]
  have hm := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) fun i _ ↦ hY i)
    (mul_pos hε ha)
  rw [hmean, hsum] at hm; rw [hsum] at hvar; rw [measureReal_def]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))).trans
    (div_le_div_of_nonneg_right hvar (sq_nonneg _))

private lemma measureReal_rpow_sum_sub_truncMean_le [IsFiniteMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) : let a : ℝ := (n : ℝ) ^ p⁻¹
    P.real {ω | ε ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
        (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc a (X 0 ω') ∂P|} ≤
      (n : ℝ) * P.real {ω | a < |X 0 ω|} +
        a ^ (p - 2) * (∫ x, |trunc a x| ^ (2 : ℝ) ∂(P.map (X 0))) / ε ^ 2 := by
  intro a
  have := (hindep zero_ne_one).isZeroOrProbabilityMeasure
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : trunc a = 0 := funext fun x ↦ by
      simp [a, trunc, Real.zero_rpow (inv_pos.mpr hp).ne']
    have hempty : {_ω : Ω | ε ≤ 0} = ∅ := eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hε h
    simp [h0, hempty]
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
  have hms : MeasurableSet (tailSet a) :=
    measurableSet_lt measurable_const continuous_abs.measurable
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add
    ((measureReal_biUnion_finset_le _ _).trans_eq <| by
      rw [Finset.sum_congr rfl fun i _ ↦ (show P.real {ω | a < |X i ω|} = P.real {ω | a < |X 0 ω|}
        by change P.real (X i ⁻¹' tailSet a) = P.real (X 0 ⁻¹' tailSet a)
           rw [← map_measureReal_apply_of_aemeasurable (hident i).aemeasurable_fst hms,
             (hident i).map_eq,
             map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst hms]),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    ((measureReal_chebyshev_trunc_sum hindep hident n ha hε).trans_eq <| by
      rw [show a ^ (p - 2) = (n : ℝ) / a ^ 2 by rw [Real.rpow_sub ha, Real.rpow_two,
        show a ^ p = n by dsimp only [a]; rw [← Real.rpow_mul hn0.le, inv_mul_cancel₀ hp.ne',
          Real.rpow_one]], mul_pow]; ring))

/-- **Feller–Marcinkiewicz–Zygmund weak law with truncated-mean centering.** For `0 < p < 2` and
a pairwise independent, identically distributed sequence `X` on a finite measure space with
`r ^ p * P(|X 0| > r) → 0`, the scaled sums `n ^ (-p⁻¹) * S n` centered by
`n ^ (1 - p⁻¹) * E[X 0; |X 0| ≤ n ^ p⁻¹]` converge to `0` in probability. -/
theorem tendstoInMeasure_rpow_sub_truncMean [IsFiniteMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', (Icc (-((n : ℝ) ^ p⁻¹)) ((n : ℝ) ^ p⁻¹)).indicator id (X 0 ω') ∂P)
      atTop (fun _ ↦ 0) := by
  have : IsZeroOrProbabilityMeasure P := (hindep zero_ne_one).isZeroOrProbabilityMeasure
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · intro _ _; simp
  have ha_top := (tendsto_rpow_atTop (inv_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) ^ p⁻¹ < |X 0 ω|}) atTop (𝓝 0) :=
    (htail.comp ha_top).congr' <| (eventually_ge_atTop 1).mono fun n _ ↦ by
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have htm : Tendsto (fun r : ℝ ↦ r ^ p * (P.map (X 0)).real (tailSet r)) atTop (𝓝 0) :=
    htail.congr fun r ↦ by
      rw [map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
        (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ by simpa only [sub_zero, Real.norm_eq_abs,
      Function.comp_apply] using measureReal_rpow_sum_sub_truncMean_le hindep hident hp n hε)
    (by simpa only [zero_div, add_zero, Function.comp_apply] using h1.add <|
      ((tendsto_rpow_sub_mul_integral_abs_trunc_rpow hp2 htm).comp ha_top).div_const (ε ^ 2))

end Sufficiency

/-! ### Necessity of the tail condition via characteristic functions -/

section Necessity

private lemma one_sub_norm_charFun_sq_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {s δ : ℝ}
    (hs : |s| ≤ 1) (hδ : 0 ≤ δ) :
    1 - ‖charFun ρ s‖ ^ 2 ≤ 2 * δ + 4 * ρ.real {x | δ ≤ |x|} := by
  have h2 : ‖(1 : ℂ) - charFun ρ s‖ ≤ δ + 2 * ρ.real {x | δ ≤ |x|} := by
    have h := ρ.norm_charFun_sub_charFun_le hδ 0 s
    simp only [charFun_zero, probReal_univ, Complex.ofReal_one, zero_sub, norm_neg, mul_one,
      Real.norm_eq_abs] at h
    have hmono : ρ.real {x | δ < |x|} ≤ ρ.real {x | δ ≤ |x|} :=
      measureReal_mono fun _ (hx : δ < |_|) ↦ le_of_lt hx
    nlinarith [mul_le_mul_of_nonneg_left hs hδ]
  nlinarith [norm_charFun_le_one (μ := ρ) s, norm_nonneg (charFun ρ s),
    show 1 - ‖charFun ρ s‖ ≤ ‖(1 : ℂ) - charFun ρ s‖ by
      simpa using norm_sub_norm_le (1 : ℂ) (charFun ρ s)]

private lemma symm_tail_le_of_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {a M : ℝ}
    (ha : 0 < a) (hM : ∀ t ∈ Icc (-a⁻¹) a⁻¹, 1 - ‖charFun μ t‖ ^ 2 ≤ M) :
    (symmLaw μ).real (tailSet (2 * a)) ≤ 2 * M := by
  have hb := measureReal_abs_gt_le_integral_charFun (μ := symmLaw μ) (show 0 < 2 * a by positivity)
  rw [neg_mul, show 2 * (2 * a)⁻¹ = a⁻¹ by field_simp [ha.ne']] at hb
  refine (hb.trans (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -a⁻¹) (b := a⁻¹) (f := fun t ↦ (1 : ℂ) - charFun (symmLaw μ) t) (C := M) fun t ht ↦ by
      rw [Set.uIoc_of_le (by linarith [inv_pos.mpr ha])] at ht
      have hnn : 0 ≤ 1 - ‖charFun μ t‖ ^ 2 := by
        nlinarith [norm_charFun_le_one (μ := μ) t, norm_nonneg (charFun μ t)]
      rw [Measure.charFun_map_sub_prod_self μ t, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hnn]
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
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
      simp only [mem_preimage, mem_ofPred_eq] at hx hy ⊢
      linarith [abs_sub_abs_le_abs_sub x y, (le_max_right 1 (K : ℝ)).trans hr])
  dsimp only [Function.comp_apply] at hK; rw [← measureReal_def] at hK
  linarith [mul_le_mul_of_nonneg_left hK (measureReal_nonneg (μ := μ) (s := tailSet (2 * r)))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma symm_tail_le_of_sum_tail (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p η b : ℝ} {n : ℕ} (hn : 0 < n) (hη : η ≤ 1 / 2)
    (htail : P.real {ω | η / 4 ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - b|} ≤ η / 8) :
    (symmLaw (P.map (X 0))).real (tailSet (2 * (n : ℝ) ^ p⁻¹)) ≤ 4 * η / n := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hnn : 0 ≤ P.real {ω | η / 4 ≤ |(n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - b|} :=
    measureReal_nonneg
  have hη0 : 0 ≤ η := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have han : 0 < (n : ℝ) ^ p⁻¹ := by positivity
  let Dn : Ω → ℝ := fun ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - b
  have hDn_eq : Dn = fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b * (n : ℝ) ^ p⁻¹) / (n : ℝ) ^ p⁻¹ :=
    funext fun ω ↦ by
      dsimp only [Dn]
      rw [Real.rpow_neg hn0.le p⁻¹, sub_div, mul_div_cancel_right₀ _ han.ne', div_eq_inv_mul]
  have hDn_m : AEMeasurable Dn P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _).sub_const _
  refine (symm_tail_le_of_bound (P.map (X 0)) (M := 2 * η / n) han fun t ht ↦ ?_).trans_eq (by ring)
  set s : ℝ := (n : ℝ) ^ p⁻¹ * t; set u : ℝ := ‖charFun (P.map (X 0)) t‖ ^ 2
  set x : ℝ := (n : ℝ) * (1 - u)
  have hs : |s| ≤ 1 := abs_le.mpr
    ⟨by simpa [mul_neg, mul_inv_cancel₀ han.ne'] using mul_le_mul_of_nonneg_left ht.left han.le,
     by simpa [mul_inv_cancel₀ han.ne'] using mul_le_mul_of_nonneg_left ht.right han.le⟩
  have hpow : 1 - u ^ n ≤ η := by
    have hmap : (P.map Dn).real {x | η / 4 ≤ |x|} ≤ η / 8 := by
      rwa [map_measureReal_apply_of_aemeasurable hDn_m
        (measurableSet_le measurable_const continuous_abs.measurable)]
    rw [show u ^ n = ‖charFun (P.map Dn) s‖ ^ 2 by
      dsimp only [u]
      rw [← pow_mul, mul_comm 2 n, pow_mul, hDn_eq,
        hindep.norm_charFun_map_sum_range_sub_div hident n _ _ s, mul_div_cancel_left₀ t han.ne']]
    linarith [one_sub_norm_charFun_sq_le (P.map Dn) hs (div_nonneg hη0 (by norm_num : (0 : ℝ) ≤ 4))]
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
  have hsymm := symm_tail_le_of_sum_tail hindep hident hn1 (min_le_left _ _) (by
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

/-- **Necessity of the tail condition.** If `n ^ (-p⁻¹) * S n - a n → 0` in probability for some
centering sequence `a : ℕ → ℝ`, then `r ^ p * P(|X 0| > r) → 0` as `r → ∞`. (For `p ≤ 0`, this
holds unconditionally for any real random variable on a probability space.) -/
theorem tendsto_rpow_mul_measureReal_abs_gt_of_tendstoInMeasure (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} {a : ℕ → ℝ}
    (hconv : TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n) atTop (fun _ ↦ 0)) :
    Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let μ : Measure ℝ := P.map (X 0)
  have htail_eq (r : ℝ) : P.real {ω | r < |X 0 ω|} = μ.real (tailSet r) :=
    (map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
      (measurableSet_lt measurable_const continuous_abs.measurable)).symm
  rcases le_or_gt p 0 with hp | hp
  · have hzero : Tendsto (fun n : ℕ ↦ μ.real (tailSet n)) atTop (𝓝 0) := by
      have hi : (⋂ n : ℕ, tailSet (n : ℝ)) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨n, hn⟩ := exists_nat_ge |x|; exact not_lt_of_ge hn (mem_iInter.mp hx n)
      have hμ := tendsto_measure_iInter_atTop (μ := μ)
        (fun n : ℕ ↦ (measurableSet_lt measurable_const
          continuous_abs.measurable).nullMeasurableSet)
        (fun _ _ h _ hx ↦ lt_of_le_of_lt (Nat.cast_le.mpr h) hx) ⟨0, measure_ne_top μ _⟩
      rw [hi, measure_empty] at hμ
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμ
    refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hr ↦
      mul_nonneg (Real.rpow_nonneg hr p) measureReal_nonneg)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
        rw [htail_eq]
        refine (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hr hp)
          measureReal_nonneg).trans ?_
        rw [one_mul]
        exact measureReal_mono fun _ hx ↦ lt_of_le_of_lt (Nat.floor_le (zero_le_one.trans hr)) hx)
      (hzero.comp tendsto_nat_floor_atTop)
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
  rw [htail_eq, show r ^ p = (4 : ℝ) ^ p * (r / 4) ^ p by
      rw [← Real.mul_rpow (by norm_num) (by linarith), mul_div_cancel₀ _ (by norm_num)]]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left
    (show (r / 4) ^ p ≤ 2 * (n : ℝ) by linarith [Nat.lt_floor_add_one ((r / 4) ^ p)])
    (by positivity : 0 ≤ (4 : ℝ) ^ p))
    (measureReal_mono (μ := μ) (show tailSet r ⊆ tailSet (4 * (n : ℝ) ^ p⁻¹) from
      fun _ hx ↦ lt_of_le_of_lt h4n_le hx)) measureReal_nonneg (by positivity)).trans_eq (by ring)

end Necessity

/-! ### Main weak law characterizations -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma tendsto_of_tendstoInMeasure_const [NeZero P] {b : ℕ → ℝ} {c : ℝ}
    (h : TendstoInMeasure P (fun n _ ↦ b n) atTop (fun _ ↦ c)) : Tendsto b atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hP : 0 < P univ := pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr (NeZero.ne P))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendstoInMeasure_iff_dist.mp h ε hε).eventually (gt_mem_nhds hP))
  refine ⟨N, fun n hn ↦ by_contra fun hge ↦ ?_⟩
  have huniv : {_ω : Ω | ε ≤ dist (b n) c} = univ := eq_univ_of_forall fun _ ↦ not_lt.mp hge
  exact (hN n hn).ne (by rw [huniv])

private lemma tendstoInMeasure_div_natCast_iff_rpow_one (f : ℕ → Ω → ℝ) (a : ℕ → ℝ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ f n ω / n - a n) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 : ℝ)⁻¹) * f n ω - a n) atTop
        (fun _ ↦ 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ f n ω / n - a n) =ᵐ[P] fun ω ↦ (n : ℝ) ^ (-(1 : ℝ)⁻¹) * f n ω - a n :=
    (eventually_ge_atTop 1).mono fun n _ ↦ ae_of_all _ fun _ ↦ by
      simp [Real.rpow_neg (Nat.cast_nonneg n), div_eq_inv_mul]
  exact ⟨fun h ↦ h.congr' heq EventuallyEq.rfl,
    fun h ↦ h.congr' (heq.mono fun _ hn ↦ hn.symm) EventuallyEq.rfl⟩

/-- **Existence of centering for `n ^ (-p⁻¹) * S n` (`0 < p < 2`).** There exist centering
constants `a : ℕ → ℝ` with `n ^ (-p⁻¹) * S n - a n → 0` in probability iff
`r ^ p * P(|X 0| > r) → 0`. -/
theorem exists_tendstoInMeasure_rpow_sub_iff (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    (∃ a : ℕ → ℝ, TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n) atTop (fun _ ↦ 0)) ↔
      Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) :=
  have := hindep.isProbabilityMeasure
  ⟨fun ⟨_, ha⟩ ↦ tendsto_rpow_mul_measureReal_abs_gt_of_tendstoInMeasure hindep hident ha,
    fun htail ↦ ⟨_, tendstoInMeasure_rpow_sub_truncMean (fun _ _ hij ↦ hindep.indepFun hij) hident
      hp hp2 htail⟩⟩

/-- **Feller's weak law with truncated-mean centering.** For a pairwise independent, identically
distributed sequence `X` on a finite measure space, if `r * P(|X 0| > r) → 0`, then
`S n / n - E[X 0; |X 0| ≤ n] → 0` in probability. -/
theorem tendstoInMeasure_weakLaw_sub_truncMean [IsFiniteMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (htail : Tendsto (fun r : ℝ ↦ r * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n -
      ∫ ω', (Icc (-(n : ℝ)) n).indicator id (X 0 ω') ∂P) atTop (fun _ ↦ 0) := by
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
  have hpw : Pairwise fun i j ↦ IndepFun (X i) (X j) P := fun _ _ hij ↦ hindep.indepFun hij
  refine ⟨fun hconv ↦ ?_, fun ⟨htail, hmean⟩ ↦ by
    simpa using (tendstoInMeasure_weakLaw_sub_truncMean hpw hident htail).add
      (hmean.comp tendsto_natCast_atTop_atTop).tendstoInMeasure_const⟩
  have htail := (exists_tendstoInMeasure_weakLaw_sub_iff hindep hident).mp ⟨fun _ ↦ c, by
    simpa only [tendstoInMeasure_iff_measureReal_norm, sub_zero] using hconv⟩
  refine ⟨htail, ?_⟩
  have hint_eq (r : ℝ) : ∫ ω, trunc r (X 0 ω) ∂P = ∫ x, trunc r x ∂(P.map (X 0)) :=
    (integral_map (hident 0).aemeasurable_fst
      (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable).symm
  simp_rw [hint_eq]
  refine (tendsto_integral_trunc_iff_nat (htail.congr fun r ↦ by
    rw [map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
      (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl) c).mpr ?_
  have hnat := tendsto_of_tendstoInMeasure_const (by
    simpa using hconv.sub (tendstoInMeasure_weakLaw_sub_truncMean hpw hident htail))
  simpa [hint_eq] using hnat

/-- **Centered `n ^ (-p⁻¹)` weak law for `1 < p < 2`.** For a pairwise independent, identically
distributed sequence `X` on a finite measure space with `1 < p < 2` and `r ^ p * P(|X 0| > r) → 0`,
`n ^ (-p⁻¹) * S n - n ^ (1 - p⁻¹) * E[X 0] → 0` in probability. Note that `X 0` is integrable by
`AEMeasurable.integrable_of_tendsto_weighted_tail`. -/
theorem tendstoInMeasure_rpow_sub_mean_of_one_lt [IsFiniteMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-p⁻¹) * ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', X 0 ω' ∂P) atTop (fun _ ↦ 0) := by
  have htm : Tendsto (fun r : ℝ ↦ r ^ p * (P.map (X 0)).real (tailSet r)) atTop (𝓝 0) :=
    htail.congr fun r ↦ by
      rw [map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
        (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl
  have hid_eq : ∫ x, x ∂(P.map (X 0)) = ∫ ω', X 0 ω' ∂P :=
    integral_map (hident 0).aemeasurable_fst aestronglyMeasurable_id
  have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', X 0 ω' ∂P -
      (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc ((n : ℝ) ^ p⁻¹) (X 0 ω') ∂P) atTop (𝓝 0) :=
    ((tendsto_rpow_sub_one_mul_integral_tail hp1 htm).comp ((tendsto_rpow_atTop
      (inv_pos.mpr (zero_lt_one.trans hp1))).comp tendsto_natCast_atTop_atTop)).congr' <|
      (eventually_ge_atTop 1).mono fun n _ ↦ by
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_mul (Nat.cast_nonneg n), show p⁻¹ * (p - 1) = 1 - p⁻¹ by
          field_simp [(by linarith : p ≠ 0)], hid_eq,
          integral_map (hident 0).aemeasurable_fst
            (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable, mul_sub]
  simpa using (tendstoInMeasure_rpow_sub_truncMean hindep hident (by linarith) hp2 htail).sub
    hrem.tendstoInMeasure_const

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
  have hpw : Pairwise fun i j ↦ IndepFun (X i) (X j) P := fun _ _ hij ↦ hindep.indepFun hij
  have htrunc_lim (hlt1 : p < 1)
      (htail : Tendsto (fun r : ℝ ↦ r ^ p * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0)) :
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - p⁻¹) * ∫ ω', trunc ((n : ℝ) ^ p⁻¹) (X 0 ω') ∂P)
        atTop (𝓝 0) := by
    have htm : Tendsto (fun r : ℝ ↦ r ^ p * (P.map (X 0)).real (tailSet r)) atTop (𝓝 0) :=
      htail.congr fun r ↦ by
        rw [map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
          (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl
    refine (tendsto_truncMean_rpow_zero_of_lt_one hp hlt1 htm).congr fun n ↦ by
      rw [integral_map (hident 0).aemeasurable_fst
        (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable]
  refine ⟨fun hconv ↦ ?_, fun ⟨hc, htail, hmean⟩ ↦ ?_⟩
  · have htail := tendsto_rpow_mul_measureReal_abs_gt_of_tendstoInMeasure hindep hident
      (a := fun _ ↦ c) (by simpa only [tendstoInMeasure_iff_measureReal_norm, sub_zero] using hconv)
    rcases lt_or_gt_of_ne hp1 with hlt1 | hgt1
    · exact ⟨tendsto_nhds_unique (tendsto_of_tendstoInMeasure_const (by
        simpa using hconv.sub (tendstoInMeasure_rpow_sub_truncMean hpw hident hp hp2 htail)))
        (htrunc_lim hlt1 htail), htail, fun h ↦ absurd h (not_lt.mpr hlt1.le)⟩
    · have hlim := tendsto_of_tendstoInMeasure_const (by
        simpa using hconv.sub (tendstoInMeasure_rpow_sub_mean_of_one_lt hpw hident hgt1 hp2 htail))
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
    · simpa using (tendstoInMeasure_rpow_sub_truncMean hpw hident hp hp2 htail).add
        (htrunc_lim hlt1 htail).tendstoInMeasure_const
    · simpa [hmean hgt1] using
        tendstoInMeasure_rpow_sub_mean_of_one_lt hpw hident hgt1 hp2 htail

end MainTheorems

/-! ### Sharpness examples and negative controls -/

/-- Sharpness of `p < 2`: i.i.d. standard Gaussians satisfy `r ^ 2 * P(|X 0| > r) → 0` and
`E[X 0] = 0`, yet `n ^ (-2⁻¹) * S n - a n` does not converge to `0` in probability for any
centering `a : ℕ → ℝ`. -/
example : let P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    Tendsto (fun r : ℝ ↦ r ^ (2 : ℝ) * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      ∫ ω, X 0 ω ∂P = 0 ∧ ∀ a : ℕ → ℝ, ¬ TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(2 : ℝ)⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n)
        atTop (fun _ ↦ 0) := by
  intro P X
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hident := fun i ↦ Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) i 0
  have hmap0 : P.map (X 0) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ 0
  have hint2 : Integrable (fun ω ↦ |X 0 ω| ^ (2 : ℝ)) P :=
    (integrable_map_measure (g := fun x : ℝ ↦ |x| ^ (2 : ℝ)) (by fun_prop)
      (hident 0).aemeasurable_fst).mp <| by
      rw [hmap0]; simpa only [id_eq, Real.rpow_two, sq_abs] using
        (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  refine ⟨by simpa only [one_mul] using
      TauCeti.tendsto_rpow_mul_measureReal_abs_gt zero_lt_two hint2 one_pos,
    by simpa only [id_eq, Measure.infinitePi_map_eval, integral_id_gaussianReal] using
      (integral_map (hident 0).aemeasurable_fst aestronglyMeasurable_id).symm, fun a hconv ↦ ?_⟩
  set δ : ℝ := (1 - Real.exp (-1)) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num)
  obtain ⟨n, hn1, hlt⟩ := ((eventually_ge_atTop 1).and (((tendstoInMeasure_iff_measureReal_norm.mp
    hconv) δ hδ).eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))).exists
  have hn0 : (0 : ℝ) < n := by positivity
  have han : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ)⁻¹ := by positivity
  let Dn : (ℕ → ℝ) → ℝ := fun ω ↦ (n : ℝ) ^ (-(2 : ℝ)⁻¹) * ∑ i ∈ Finset.range n, X i ω - a n
  have hDn_m : AEMeasurable Dn P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst).const_mul _).sub_const _
  have hbound := one_sub_norm_charFun_sq_le (P.map Dn) (s := 1) (by norm_num) hδ.le
  rw [show ‖charFun (P.map Dn) 1‖ ^ 2 = Real.exp (-1) by
    have hDn_eq : Dn = fun ω ↦
        (∑ i ∈ Finset.range n, X i ω - a n * (n : ℝ) ^ (2 : ℝ)⁻¹) / (n : ℝ) ^ (2 : ℝ)⁻¹ :=
      funext fun ω ↦ by
        dsimp only [Dn]
        rw [Real.rpow_neg hn0.le, sub_div, mul_div_cancel_right₀ _ han.ne', div_eq_inv_mul]
    rw [hDn_eq, hindep.norm_charFun_map_sum_range_sub_div hident n _ _ 1, hmap0,
      charFun_gaussianReal]
    have hsq : (1 / (n : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
      rw [one_div, inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]; norm_num
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, ← Complex.ofReal_pow, hsq, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal, ← Real.exp_natCast_mul]
    congr 1; field_simp [hn0.ne']; ring] at hbound
  have hmap_d : (P.map Dn).real {x | δ ≤ |x|} < δ / 2 := by
    rw [map_measureReal_apply_of_aemeasurable hDn_m
      (measurableSet_le measurable_const continuous_abs.measurable)]
    change P.real {x | δ ≤ |Dn x|} < δ / 2; simpa only [Dn, sub_zero, Real.norm_eq_abs] using hlt
  dsimp only [δ] at hbound hmap_d; linarith

/-- Sharpness of `p ≠ 1` and of `1 < p → E[X 0] = 0`: the i.i.d. constant-`1` sequence converges
at `p = 1` to `1 ≠ 0`, and satisfies the `p = 3 / 2` tail condition without converging to `0`. -/
example : let P := Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (1 : ℝ)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop (fun _ ↦ 1) ∧
      Tendsto (fun r : ℝ ↦ r ^ (3 / 2 : ℝ) * P.real {ω | r < |X 0 ω|}) atTop (𝓝 0) ∧
      ¬ TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)⁻¹) *
        ∑ i ∈ Finset.range n, X i ω) atTop (fun _ ↦ 0) := by
  intro P X
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hident := fun i ↦ Measure.identDistrib_eval_infinitePi (Measure.dirac (1 : ℝ)) i 0
  have hmap0 : P.map (X 0) = Measure.dirac 1 := Measure.infinitePi_map_eval _ 0
  have hE : ∫ ω, X 0 ω ∂P = 1 := by
    have := integral_map (hident 0).aemeasurable_fst aestronglyMeasurable_id
    rw [hmap0, integral_dirac] at this; exact this.symm
  refine ⟨by
      simpa only [div_eq_inv_mul, id_eq, integral_dirac] using
        tendstoInMeasure_sampleMean_of_iid P (Measure.dirac (1 : ℝ)) X
          (Measure.dirac (1 : ℝ)).isIndependentIdenticallyDistributed_eval_infinitePi id
          (integrable_dirac (by simp)),
    tendsto_const_nhds.congr' <| (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      dsimp only
      have hmt := map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
        (show MeasurableSet (tailSet r) from measurableSet_lt measurable_const
          continuous_abs.measurable)
      rw [hmap0, measureReal_def, Measure.dirac_apply' _ (measurableSet_lt measurable_const
        continuous_abs.measurable)] at hmt
      change 0 = r ^ (3 / 2 : ℝ) * P.real (X 0 ⁻¹' tailSet r)
      rw [← hmt]; simp [not_lt.mpr hr], ?_⟩
  rw [tendstoInMeasure_rpow_weakLaw_iff hindep hident (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨_, _, hmean⟩; linarith [hmean (by norm_num)]

/-- Negative control for the tail condition: for the Pareto law `paretoMeasure 1 1` with
`P(X > r) = r⁻¹` (`r ≥ 1`), `r * P(|X 0| > r) = 1 ↛ 0`, so no centering `a : ℕ → ℝ` makes
`S n / n - a n → 0` in probability. -/
example : let μ : Measure ℝ := paretoMeasure 1 1
    let P := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ (∀ r : ℝ, 1 ≤ r → r * μ.real {x | r < |x|} = 1) ∧
      ¬ ∃ a : ℕ → ℝ, TendstoInMeasure P
        (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n - a n) atTop (fun _ ↦ 0) := by
  intro μ P X
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hrm (r : ℝ) (hr : 1 ≤ r) : r * μ.real {x | r < |x|} = 1 := by
    rw [TauCeti.Probability.measureReal_paretoMeasure_lt_abs zero_le_one one_pos hr,
      Real.rpow_one, one_div, mul_inv_cancel₀ (by linarith)]
  refine ⟨inferInstance, hrm, ?_⟩
  have hident := fun i ↦ Measure.identDistrib_eval_infinitePi μ i 0
  rw [exists_tendstoInMeasure_weakLaw_sub_iff (TauCeti.Probability.iIndepFun_eval_infinitePi _)
    hident]
  exact fun hlim ↦ zero_ne_one <| tendsto_nhds_unique hlim <| tendsto_const_nhds.congr' <|
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by
      dsimp only
      have hmt := map_measureReal_apply_of_aemeasurable (hident 0).aemeasurable_fst
        (show MeasurableSet (tailSet r) from measurableSet_lt measurable_const
          continuous_abs.measurable)
      rw [Measure.infinitePi_map_eval _ 0] at hmt
      change 1 = r * P.real (X 0 ⁻¹' tailSet r)
      rw [← hmt, hrm r hr]

end TauCeti
