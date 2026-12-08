/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# The dual Doob inequality

Let `ℱ` be a filtration on a linearly ordered index set such that the restriction of `μ` to each
`ℱ i` is σ-finite, and let `gᵢ ≥ 0`. For `1 ≤ p ≤ ∞`, the **dual Doob inequality** states

`‖∑ᵢ E[gᵢ | ℱ i]‖ₚ ≤ p ‖∑ᵢ gᵢ‖ₚ`

for finite and for countable families. The ambient measure may be infinite and no integrability
of the summands is assumed: the conditional expectations are Mathlib's nonnegative conditional
expectations `MeasureTheory.condLExp`. For real summands the same bound holds for relative
conditional expectations `TauCeti.IsRelativeCondExp`, which agree with `condLExp` by
`TauCeti.IsRelativeCondExp.ofReal_ae_eq_condLExp`. The inequality is dual to Doob's maximal
inequality at the conjugate exponent; it bounds compensators of increasing adapted processes and
conditional projections of sequences in `Lᵖ(ℓ¹)`.

## Main results

* `TauCeti.eLpNorm_sum_condLExp_le`: the dual Doob inequality for a finite family.
* `TauCeti.eLpNorm_tsum_condLExp_le`: the dual Doob inequality for a countable family.
* `TauCeti.eLpNorm_sum_le_of_isRelativeCondExp`: the finite real form for relative conditional
  expectations.

## Implementation notes

Instead of dualizing Doob's inequality we follow Garsia's argument for increasing adapted
processes, which needs no maximal inequality. Write `aᵢ = E[gᵢ | ℱ i]` and `Aⱼ = ∑_{i ≤ j} aᵢ`.
Telescoping the convex power `x ↦ x ^ p` along the partial sums gives
`A ^ p ≤ p ∑ⱼ aⱼ Aⱼ ^ (p - 1)` pointwise. Since `Aⱼ` is `ℱ j`-measurable, the factor `aⱼ`
may be replaced by `gⱼ` under the integral, and `Aⱼ ≤ A` together with Hölder's inequality gives
`∫ A ^ p ≤ p ‖∑ᵢ gᵢ‖ₚ ‖A‖ₚ ^ (p - 1)`. To divide by the last factor we truncate `A` at a finite
height and integrate over a set of finite measure in the first conditioning σ-algebra, and then
remove both truncations by monotone convergence.

## References

* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- Telescoping the power `x ↦ min x M ^ r` along the partial sums of a finite family bounds the
truncated power of the total sum by the increments weighted with the slope at each partial
sum. -/
private theorem min_sum_rpow_le {ι : Type*} [LinearOrder ι] (s : Finset ι) (b : ι → ℝ≥0∞)
    (M : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    min (∑ i ∈ s, b i) M ^ r ≤
      ENNReal.ofReal r * ∑ j ∈ s, min (∑ i ∈ s with i ≤ j, b i) M ^ (r - 1) * b j := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < r)]
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    -- The partial sums of the earlier indices do not see the new, largest index `a`.
    have hfilter : ∀ j ∈ s, ∑ i ∈ insert a s with i ≤ j, b i = ∑ i ∈ s with i ≤ j, b i :=
      fun j hj ↦ by simp [Finset.filter_insert, not_le.2 (ha j hj)]
    have hfull : ∑ i ∈ insert a s with i ≤ a, b i = b a + ∑ i ∈ s, b i := by
      rw [Finset.filter_true_of_mem fun i hi ↦ ?_, Finset.sum_insert has]
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [le_rfl, (ha i hi).le]
    have hinc : min (b a + ∑ i ∈ s, b i) M - min (∑ i ∈ s, b i) M ≤ b a := by
      rw [tsub_le_iff_left, ← min_add_add_right]
      exact min_le_min (add_comm _ _).le le_self_add
    have hsum : ∑ j ∈ s, min (∑ i ∈ insert a s with i ≤ j, b i) M ^ (r - 1) * b j =
        ∑ j ∈ s, min (∑ i ∈ s with i ≤ j, b i) M ^ (r - 1) * b j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hfilter j hj]
    rw [Finset.sum_insert has, Finset.sum_insert has, hfull, hsum, mul_add]
    calc min (b a + ∑ i ∈ s, b i) M ^ r
        ≤ min (∑ i ∈ s, b i) M ^ r + ENNReal.ofReal r * min (b a + ∑ i ∈ s, b i) M ^ (r - 1) *
            (min (b a + ∑ i ∈ s, b i) M - min (∑ i ∈ s, b i) M) :=
          ENNReal.rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub hr _ _
      _ ≤ _ := by
          rw [add_comm, ← mul_assoc]
          gcongr

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ] {g : ι → Ω → ℝ≥0∞}

/-- Garsia's step on a set `S` measurable for every conditioning σ-algebra of the family: after
telescoping the truncated power along the partial sums, each `E[gⱼ | ℱ j]` may be replaced by `gⱼ`
because its weight, a power of the `j`-th truncated partial sum, is `ℱ j`-measurable. -/
private theorem setLIntegral_min_sum_condLExp_rpow_le_mul {s : Finset ι}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {S : Set Ω} (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S)
    (M : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω in S, min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ r ∂μ ≤ ENNReal.ofReal r *
      ∫⁻ ω in S, (∑ i ∈ s, g i ω) * min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ (r - 1) ∂μ := by
  set W : ι → Ω → ℝ≥0∞ := fun j ω ↦ min (∑ i ∈ s with i ≤ j, μ⁻[g i | ℱ i] ω) M ^ (r - 1)
  have hW : ∀ j, Measurable[ℱ j] (W j) := fun j ↦
    ((Finset.measurable_sum _ fun i hi ↦ (measurable_condLExp (ℱ i) μ (g i)).mono
      (ℱ.mono (Finset.mem_filter.1 hi).2) le_rfl).min measurable_const).pow_const _
  calc ∫⁻ ω in S, min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ r ∂μ
      ≤ ∫⁻ ω in S, ENNReal.ofReal r * ∑ j ∈ s, W j ω * μ⁻[g j | ℱ j] ω ∂μ :=
        lintegral_mono fun ω ↦ min_sum_rpow_le s (fun i ↦ μ⁻[g i | ℱ i] ω) M hr
    _ = ENNReal.ofReal r * ∑ j ∈ s, ∫⁻ ω in S, W j ω * g j ω ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun j _ ↦
          (((hW j).mono (ℱ.le j) le_rfl).fun_mul (measurable_condLExp' _ _ _)).aemeasurable]
        exact congrArg _ (Finset.sum_congr rfl fun j hj ↦
          MeasureTheory.setLIntegral_mul_condLExp (ℱ.le j) (hg j hj) (hW j) (hS j hj))
    _ ≤ _ := by
        rw [← lintegral_finsetSum' _ fun j hj ↦
          ((hW j).mono (ℱ.le j) le_rfl).aemeasurable.fun_mul (hg j hj).restrict]
        gcongr with ω
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [mul_comm]
        gcongr
        exact ENNReal.rpow_le_rpow (min_le_min_right _
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))) (by linarith)

/-- The dual Doob inequality for the truncated sum, integrated over a set of finite measure that
is measurable for every conditioning σ-algebra of the family. -/
private theorem setLIntegral_min_sum_condLExp_rpow_le {s : Finset ι}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {S : Set Ω} (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S)
    (hSμ : μ S ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω in S, min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ r ∂μ ≤
      ENNReal.ofReal r ^ r * ∫⁻ ω in S, (∑ i ∈ s, g i ω) ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  set B : Ω → ℝ≥0∞ := fun ω ↦ min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M
  set G : Ω → ℝ≥0∞ := fun ω ↦ ∑ i ∈ s, g i ω
  have hB : Measurable B :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)).min measurable_const
  -- Hölder's inequality on `S`.
  have holder : ∫⁻ ω in S, G ω * B ω ^ (r - 1) ∂μ ≤
      (∫⁻ ω in S, G ω ^ r ∂μ) ^ (1 / r) * (∫⁻ ω in S, B ω ^ r ∂μ) ^ ((r - 1) / r) := by
    rcases hr.eq_or_lt with rfl | hr1
    · simp
    rw [← one_div_div r (r - 1)]
    exact ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
      (Real.HolderConjugate.conjExponent hr1) (Finset.aemeasurable_fun_sum _ hg).restrict
      hB.aemeasurable.restrict
  -- The truncation makes `∫ B ^ r` finite, so its power `(r - 1) / r` can be cancelled.
  have hI : ∫⁻ ω in S, B ω ^ r ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le hM) hSμ)
      ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (min_le_right _ M) hr0.le).trans_eq
        (setLIntegral_const S _))
  have hcancel := ENNReal.rpow_one_sub_le_of_le_mul_rpow (by rw [div_lt_one hr0]; linarith) hI
    (((setLIntegral_min_sum_condLExp_rpow_le_mul hg hS M hr).trans
      (mul_le_mul_right holder _)).trans_eq (mul_assoc _ _ _).symm)
  have hexp : 1 - (r - 1) / r = r⁻¹ := by field_simp; ring
  rw [hexp] at hcancel
  calc ∫⁻ ω in S, B ω ^ r ∂μ = ((∫⁻ ω in S, B ω ^ r ∂μ) ^ r⁻¹) ^ r :=
        (ENNReal.rpow_inv_rpow hr0.ne' _).symm
    _ ≤ (ENNReal.ofReal r * (∫⁻ ω in S, G ω ^ r ∂μ) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hcancel hr0.le
    _ = ENNReal.ofReal r ^ r * ∫⁻ ω in S, G ω ^ r ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
          ENNReal.rpow_one]

/-- The dual Doob inequality for a finite family in integrated form. -/
private theorem lintegral_sum_condLExp_rpow_le (s : Finset ι) (hg : ∀ i ∈ s, AEMeasurable (g i) μ)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, (∑ i ∈ s, μ⁻[g i | ℱ i] ω) ^ r ∂μ ≤
      ENNReal.ofReal r ^ r * ∫⁻ ω, (∑ i ∈ s, g i ω) ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hr0]
  -- Exhaust by sets of finite measure in the first conditioning σ-algebra and by finite heights.
  set ν := μ.trim (ℱ.le (s.min' hs))
  set A : Ω → ℝ≥0∞ := fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω
  set F : ℕ → Ω → ℝ≥0∞ := fun n ↦ (spanningSets ν n).indicator fun ω ↦ min (A ω) n ^ r
  have hS : ∀ n, MeasurableSet[ℱ (s.min' hs)] (spanningSets ν n) :=
    measurableSet_spanningSets ν
  have hA : Measurable A := Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)
  have hFm : ∀ n, Measurable (F n) := fun n ↦
    ((hA.min measurable_const).pow_const r).indicator (ℱ.le _ _ (hS n))
  have hFmono : Monotone F := fun n k hnk ω ↦
    (Set.indicator_le_indicator_of_subset (monotone_spanningSets ν hnk) (fun _ ↦ by positivity)
      ω).trans (Set.indicator_le_indicator (by gcongr))
  have hFsup : ∀ ω, ⨆ n, F n ω = A ω ^ r := fun ω ↦ by
    refine iSup_eq_of_tendsto (fun n k hnk ↦ hFmono hnk ω) ?_
    obtain ⟨N, hN⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ ω)
    have hlim : Tendsto (fun n : ℕ ↦ min (A ω) n ^ r) atTop (𝓝 (A ω ^ r)) := by
      simpa using (tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top).ennrpow_const r
    refine hlim.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    exact (Set.indicator_of_mem (monotone_spanningSets ν hn hN)
      (fun ω ↦ min (A ω) (n : ℝ≥0∞) ^ r)).symm
  calc ∫⁻ ω, A ω ^ r ∂μ = ⨆ n, ∫⁻ ω, F n ω ∂μ := by
        simp_rw [← hFsup]
        exact lintegral_iSup hFm hFmono
    _ ≤ ENNReal.ofReal r ^ r * ∫⁻ ω, (∑ i ∈ s, g i ω) ^ r ∂μ := by
        refine iSup_le fun n ↦ ?_
        rw [lintegral_indicator (ℱ.le _ _ (hS n))]
        refine (setLIntegral_min_sum_condLExp_rpow_le hg (fun i hi ↦ ℱ.mono (s.min'_le i hi) _
          (hS n)) ?_ (ENNReal.natCast_ne_top n) hr).trans
          (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
        rw [← trim_measurableSet_eq (ℱ.le _) (hS n)]
        exact (measure_spanningSets_lt_top ν n).ne

/-- Passage from the integrated form to `Lᵖ` seminorms, including the exponent `∞`, at which the
inequality only asserts that `F` vanishes almost everywhere when `G` does. -/
private theorem eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le {F G : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ)
    (h : ∀ r : ℝ, 1 ≤ r → ∫⁻ ω, F ω ^ r ∂μ ≤ ENNReal.ofReal r ^ r * ∫⁻ ω, G ω ^ r ∂μ)
    (h0 : G =ᵐ[μ] 0 → F =ᵐ[μ] 0) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm F p μ ≤ p * eLpNorm G p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne (eLpNorm G p μ) 0 with hG0 | hG0
  · rw [eLpNorm_congr_ae (h0 ((eLpNorm_eq_zero_iff hp0).1 hG0)), eLpNorm_zero]
    exact zero_le
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [ENNReal.top_mul hG0]
    exact le_top
  have hr : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hr0 : 0 < p.toReal := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ ω, F ω ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal p.toReal ^ p.toReal * ∫⁻ ω, G ω ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (h _ hr) (by positivity)
    _ = p * (∫⁻ ω, G ω ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one, ENNReal.ofReal_toReal hp_top]

/-- **The dual Doob inequality.** For a finite family of nonnegative functions `gᵢ` and
`1 ≤ p ≤ ∞`, the sum of the conditional expectations `E[gᵢ | ℱ i]` has `Lᵖ` seminorm at most `p`
times that of `∑ᵢ gᵢ`. The measure need not be finite and the `gᵢ` need not be integrable. -/
theorem eLpNorm_sum_condLExp_le {s : Finset ι} (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le
    (Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)).aemeasurable
    (Finset.aemeasurable_fun_sum _ hg) (fun r hr ↦ lintegral_sum_condLExp_rpow_le s hg hr)
    (fun hG ↦ ?_) hp
  -- If `∑ᵢ gᵢ` vanishes, so does every `gᵢ` and hence every conditional expectation.
  have hgi : ∀ i ∈ s, μ⁻[g i | ℱ i] =ᵐ[μ] 0 := fun i hi ↦
    (condLExp_congr_ae (hG.mono fun ω hω ↦ nonpos_iff_eq_zero.1
      ((Finset.single_le_sum (fun j _ ↦ zero_le) hi).trans_eq hω))).trans
      (condLExp_zero μ).eventuallyEq
  filter_upwards [(eventually_all_finset s).2 hgi] with ω hω
  exact Finset.sum_eq_zero hω

/-- **The dual Doob inequality for countable families.** For a countable family of nonnegative
functions `gᵢ` and `1 ≤ p ≤ ∞`, the sum of the conditional expectations `E[gᵢ | ℱ i]` has `Lᵖ`
seminorm at most `p` times that of `∑ᵢ gᵢ`. -/
theorem eLpNorm_tsum_condLExp_le [Countable ι] (hg : ∀ i, AEMeasurable (g i) μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑' i, μ⁻[g i | ℱ i] ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑' i, g i ω) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le
    (Measurable.tsum fun i ↦ measurable_condLExp' (ℱ i) μ (g i)).aemeasurable
    (AEMeasurable.tsum hg) (fun r hr ↦ ?_) (fun hG ↦ ?_) hp
  · -- Monotone convergence along the directed family of finite partial sums.
    have hr0 : 0 < r := by linarith
    simp_rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hr0]
    rw [lintegral_iSup_directed (fun s ↦ ((Finset.measurable_sum s fun i _ ↦
      measurable_condLExp' (ℱ i) μ (g i)).pow_const r).aemeasurable)
      (Monotone.directed_le fun s t hst ω ↦ by gcongr)]
    refine iSup_le fun s ↦ (lintegral_sum_condLExp_rpow_le s (fun i _ ↦ hg i) hr).trans ?_
    gcongr with ω
    exact le_iSup (fun t : Finset ι ↦ (∑ i ∈ t, g i ω) ^ r) s
  · have hgi : ∀ i, μ⁻[g i | ℱ i] =ᵐ[μ] 0 := fun i ↦
      (condLExp_congr_ae (hG.mono fun ω hω ↦ nonpos_iff_eq_zero.1
        ((le_tsum (fun j ↦ g j ω) i).trans_eq hω))).trans (condLExp_zero μ).eventuallyEq
    filter_upwards [ae_all_iff.2 hgi] with ω hω
    simp [hω]

/-- **The dual Doob inequality for relative conditional expectations.** If `hᵢ` is a relative
conditional expectation of an almost everywhere nonnegative real function `fᵢ` with respect to
`ℱ i` for each `i` in a finite set, and `1 ≤ p ≤ ∞`, then `‖∑ᵢ hᵢ‖ₚ ≤ p ‖∑ᵢ fᵢ‖ₚ`. No
integrability of the `fᵢ` is assumed. -/
theorem eLpNorm_sum_le_of_isRelativeCondExp {s : Finset ι} {f h : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) (hf0 : ∀ i ∈ s, 0 ≤ᵐ[μ] f i)
    (hh : ∀ i ∈ s, IsRelativeCondExp (ℱ.le i) μ (f i) (h i)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, h i ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  rcases eq_top_or_lt_top (eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ) with hF | hF
  · rw [hF, ENNReal.mul_top (zero_lt_one.trans_le hp).ne']
    exact le_top
  -- Each `fᵢ` lies below the sum, hence in `Lᵖ`, hence is σ-integrable for `ℱ i`.
  have hσ : ∀ i ∈ s, SigmaIntegrable (ℱ i) (f i) μ := fun i hi ↦ by
    refine MemLp.sigmaIntegrable (ℱ.le i) hp (memLp_iff.2 ((eLpNorm_mono_ae (hf i hi) ?_).trans_lt
      hF))
    filter_upwards [(eventually_all_finset s).2 hf0] with ω hω
    rw [Real.norm_of_nonneg (hω i hi), Real.norm_of_nonneg (Finset.sum_nonneg hω)]
    exact Finset.single_le_sum hω hi
  have hh0 : ∀ i ∈ s, 0 ≤ᵐ[μ] h i := fun i hi ↦ (hh i hi).ae_nonneg (hσ i hi) (hf0 i hi)
  have hcond : ∀ i ∈ s, (fun ω ↦ ENNReal.ofReal (h i ω)) =ᵐ[μ]
      μ⁻[fun ω ↦ ENNReal.ofReal (f i ω) | ℱ i] := fun i hi ↦
    (hh i hi).ofReal_ae_eq_condLExp (hσ i hi) (hf0 i hi)
  calc eLpNorm (fun ω ↦ ∑ i ∈ s, h i ω) p μ
      = eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[fun ω ↦ ENNReal.ofReal (f i ω) | ℱ i] ω) p μ := by
        refine eLpNorm_congr_eNorm_ae (Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦
          (hh i hi).aestronglyMeasurable.mono (ℱ.le i))
          (Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' _ _ _).aestronglyMeasurable ?_
        filter_upwards [(eventually_all_finset s).2 hh0, (eventually_all_finset s).2 hcond]
          with ω h0 hω
        rw [Real.eNorm_of_nonneg (Finset.sum_nonneg h0), ENNReal.ofReal_sum_of_nonneg h0,
          eNorm_eq_self]
        exact Finset.sum_congr rfl hω
    _ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, ENNReal.ofReal (f i ω)) p μ :=
        eLpNorm_sum_condLExp_le (fun i hi ↦ (hf i hi).aemeasurable.ennreal_ofReal) hp
    _ = p * eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
        refine congrArg _ (eLpNorm_congr_eNorm_ae
          (Finset.aemeasurable_fun_sum _ fun i hi ↦
            (hf i hi).aemeasurable.ennreal_ofReal).aestronglyMeasurable
          (Finset.aestronglyMeasurable_fun_sum _ hf) ?_)
        filter_upwards [(eventually_all_finset s).2 hf0] with ω hω
        rw [Real.eNorm_of_nonneg (Finset.sum_nonneg hω), ENNReal.ofReal_sum_of_nonneg hω,
          eNorm_eq_self]

end TauCeti
