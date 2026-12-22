/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Algebra.Order.BigOperators.Sum.TsubByParts
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# The dual Doob inequality

Let `ℱ` be a filtration on a linearly ordered index set such that the restriction of `μ` to each
`ℱ i` is σ-finite, and let `gᵢ ≥ 0`. For `1 ≤ p < ∞`, the **dual Doob inequality** states

`‖∑ᵢ E[gᵢ | ℱ i]‖ₚ ≤ p ‖∑ᵢ gᵢ‖ₚ`

for finite and for countable families. The statements also allow `p = ∞`, but there the constant
is infinite and the inequality only asserts that the left side vanishes when `∑ᵢ gᵢ` does. The
ambient measure may be infinite and no integrability
of the summands is assumed: the conditional expectations are Mathlib's nonnegative conditional
expectations `MeasureTheory.condLExp`. For real summands the same bound holds for relative
conditional expectations `TauCeti.IsRelativeCondExp`, which agree with `condLExp` by
`TauCeti.IsRelativeCondExp.ofReal_ae_eq_condLExp`. The inequality is dual to Doob's maximal
inequality at the conjugate exponent; it bounds compensators of increasing adapted processes and
conditional projections of sequences in `Lᵖ(ℓ¹)`.

The same argument gives **Garsia's lemma** for an increasing process `A` with `A 0 = 0` that is
predictable for a filtration indexed by `ℕ`. If for a horizon `n` the conditional tails are
dominated by a fixed `ξ ≥ 0`, that is, `∫_s (A n - A j) ≤ ∫_s ξ` for every `j < n` and every
`ℱ j`-measurable set `s`, then `‖A n‖ₚ ≤ p ‖ξ‖ₚ` for `1 ≤ p ≤ ∞`, provided the measure is
σ-finite on the first σ-algebra of the filtration. This turns conditional `L¹` estimates, such as
the Davis inequality applied on the events of the filtration, into `Lᵖ` estimates.

## Main results

* `TauCeti.setLIntegral_min_sum_condLExp_rpow_mul_le`: Garsia's inequality tested against a weight,
  on a set measurable for every conditioning σ-algebra of the family.
* `TauCeti.eLpNorm_sum_condLExp_le`: the dual Doob inequality for a finite family.
* `TauCeti.eLpNorm_tsum_condLExp_le`: the dual Doob inequality for a countable family.
* `TauCeti.lintegral_rpow_le_ofReal_mul_lintegral_rpow_sub_one_mul`,
  `TauCeti.eLpNorm_le_mul_eLpNorm_of_forall_setLIntegral_tsub_le`: Garsia's lemma, in integrated
  form and for `Lᵖ` seminorms.
* `TauCeti.eLpNorm_sum_le_of_isRelativeCondExp`: the finite real form for relative conditional
  expectations.
* `TauCeti.eLpNorm_tsum_ofReal_le_of_isRelativeCondExp`: the countable form for relative
  conditional expectations, with both series summed in `ℝ≥0∞`.

## Implementation notes

Instead of dualizing Doob's inequality we follow Garsia's argument for increasing adapted
processes, which needs no maximal inequality. Write `aᵢ = E[gᵢ | ℱ i]` and `Aⱼ = ∑_{i ≤ j} aᵢ`.
Telescoping the convex power `x ↦ x ^ p` along the partial sums gives
`A ^ p ≤ p ∑ⱼ aⱼ Aⱼ ^ (p - 1)` pointwise. Since `Aⱼ` is `ℱ j`-measurable, the factor `aⱼ`
may be replaced by `gⱼ` under the integral, and `Aⱼ ≤ A` together with Hölder's inequality gives
`∫ A ^ p ≤ p ‖∑ᵢ gᵢ‖ₚ ‖A‖ₚ ^ (p - 1)`. To divide by the last factor we truncate `A` at a finite
height and integrate over a set of finite measure in the first conditioning σ-algebra, and then
remove both truncations by monotone convergence.

For Garsia's lemma the increments of `A` are not conditional expectations, but their tails are
dominated. After telescoping the power along `A`, summation by parts with truncated subtraction
(`TauCeti.sum_range_mul_tsub_eq`) trades the increments `A (j + 1) - A j` for the tails
`A n - A j`, weighted by the increments of the predictable slopes `A j ^ (p - 1)`. Testing the
hypothesis against these weights
(`MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le`) gives
`∫ (A n) ^ p ≤ p ∫ (A n) ^ (p - 1) ξ`, and the rest of the argument is unchanged.

## References

* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι]
  {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ] {g : ι → Ω → ℝ≥0∞}

/-- **Garsia's inequality with a weight.** Let `S` be measurable for every conditioning σ-algebra
of a finite family of times, `M` a truncation height, `1 ≤ r` and `w` a nonnegative weight. Write
`A = ∑ᵢ E[gᵢ | ℱ i]`. Then

`∫_S min (A, M) ^ r · w ≤ r ∫_S (∑ᵢ gᵢ) · min (A, M) ^ (r - 1) · ⨆ᵢ E[w | ℱ i]`.

The height `M` may be `∞`. For `w = 1` the last factor is at most one (it is one when the family
is nonempty). The dual Doob inequality in mixed norms takes `w = (1_S Φ) ^ (r - 1)`, where `Φ` is
the sum over the coordinates of the `q`-th powers of the truncated sums. -/
theorem setLIntegral_min_sum_condLExp_rpow_mul_le {s : Finset ι}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {S : Set Ω} (hS : ∀ i ∈ s, MeasurableSet[ℱ i] S)
    (M : ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) {w : Ω → ℝ≥0∞} (hw : AEMeasurable w μ) :
    ∫⁻ ω in S, min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ r * w ω ∂μ ≤ ENNReal.ofReal r *
      ∫⁻ ω in S, (∑ i ∈ s, g i ω) * min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ (r - 1) *
        ⨆ i ∈ s, μ⁻[w | ℱ i] ω ∂μ := by
  set W : ι → Ω → ℝ≥0∞ := fun j ω ↦ min (∑ i ∈ s with i ≤ j, μ⁻[g i | ℱ i] ω) M ^ (r - 1)
  have hW : ∀ j, Measurable[ℱ j] (W j) := fun j ↦
    ((Finset.measurable_sum _ fun i hi ↦ (measurable_condLExp (ℱ i) μ (g i)).mono
      (ℱ.mono (Finset.mem_filter.1 hi).2) le_rfl).min measurable_const).pow_const _
  have hE : ∀ j, Measurable[ℱ j] μ⁻[g j | ℱ j] := fun j ↦ measurable_condLExp _ _ _
  have hEw : ∀ j, Measurable[ℱ j] μ⁻[w | ℱ j] := fun j ↦ measurable_condLExp _ _ _
  calc ∫⁻ ω in S, min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ r * w ω ∂μ
      ≤ ∫⁻ ω in S, ENNReal.ofReal r * ∑ j ∈ s, W j ω * μ⁻[g j | ℱ j] ω * w ω ∂μ :=
        lintegral_mono fun ω ↦ by
          rw [← Finset.sum_mul, ← mul_assoc]
          gcongr
          exact ENNReal.min_sum_rpow_le s (fun i ↦ μ⁻[g i | ℱ i] ω) M hr
    _ = ENNReal.ofReal r * ∑ j ∈ s, ∫⁻ ω in S, W j ω * μ⁻[w | ℱ j] ω * g j ω ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun j _ ↦
          (((hW j).mono (ℱ.le j) le_rfl).fun_mul (measurable_condLExp' _ _ _)).aemeasurable.fun_mul
            hw.restrict]
        refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
        -- Replace `w` by `E[w | ℱ j]`, then `E[gⱼ | ℱ j]` by `gⱼ`, testing on `S`.
        calc ∫⁻ ω in S, W j ω * μ⁻[g j | ℱ j] ω * w ω ∂μ
            = ∫⁻ ω in S, W j ω * μ⁻[g j | ℱ j] ω * μ⁻[w | ℱ j] ω ∂μ :=
              (MeasureTheory.setLIntegral_mul_condLExp (ℱ.le j) hw ((hW j).mul (hE j))
                (hS j hj)).symm
          _ = ∫⁻ ω in S, W j ω * μ⁻[w | ℱ j] ω * μ⁻[g j | ℱ j] ω ∂μ := by
              simp only [mul_right_comm]
          _ = _ := MeasureTheory.setLIntegral_mul_condLExp (ℱ.le j) (hg j hj)
              ((hW j).mul (hEw j)) (hS j hj)
    _ ≤ _ := by
        rw [← lintegral_finsetSum' _ fun j hj ↦ ((((hW j).mono (ℱ.le j) le_rfl).fun_mul
          (measurable_condLExp' _ _ _)).aemeasurable.fun_mul (hg j hj)).restrict]
        gcongr with ω
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        calc W j ω * μ⁻[w | ℱ j] ω * g j ω = g j ω * (W j ω * μ⁻[w | ℱ j] ω) := by ac_rfl
          _ ≤ g j ω * (min (∑ i ∈ s, μ⁻[g i | ℱ i] ω) M ^ (r - 1) * ⨆ i ∈ s, μ⁻[w | ℱ i] ω) := by
            gcongr
            · exact ENNReal.rpow_le_rpow (min_le_min_right _
                (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))) (by linarith)
            · exact le_iSup₂_of_le (f := fun i (_ : i ∈ s) ↦ μ⁻[w | ℱ i] ω) j hj le_rfl
          _ = _ := (mul_assoc _ _ _).symm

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
  -- Garsia's inequality with the unit weight, whose conditional expectations are one.
  have hgarsia : ∫⁻ ω in S, B ω ^ r ∂μ ≤ ENNReal.ofReal r * ∫⁻ ω in S, G ω * B ω ^ (r - 1) ∂μ := by
    have h := setLIntegral_min_sum_condLExp_rpow_mul_le hg hS M hr (w := 1) aemeasurable_const
    simp only [Pi.one_apply, mul_one] at h
    refine h.trans (mul_le_mul_right (lintegral_mono fun ω ↦ ?_) _)
    exact mul_le_of_le_one_right zero_le
      (iSup₂_le fun i _ ↦ by rw [condLExp_one (ℱ.le i) μ]; exact le_rfl)
  have hcancel := ENNReal.rpow_one_sub_le_of_le_mul_rpow (by rw [div_lt_one hr0]; linarith) hI
    ((hgarsia.trans (mul_le_mul_right holder _)).trans_eq (mul_assoc _ _ _).symm)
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
  -- Truncate at finite heights, then test on the sets of finite measure of the first
  -- conditioning σ-algebra (`MeasureTheory.lintegral_le_of_forall_fin_meas_trim_le`).
  set A : Ω → ℝ≥0∞ := fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω
  have hA : Measurable A := Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)
  rw [lintegral_congr fun ω ↦ ENNReal.rpow_eq_iSup_min_natCast_rpow (A ω) hr0,
    lintegral_iSup (fun n ↦ (hA.min measurable_const).pow_const r)
      fun n k hnk ω ↦ by dsimp only; gcongr]
  refine iSup_le fun n ↦ lintegral_le_of_forall_fin_meas_trim_le (ℱ.le (s.min' hs)) _
    fun S hS hSμ ↦ ?_
  exact (setLIntegral_min_sum_condLExp_rpow_le hg (fun i hi ↦ ℱ.mono (s.min'_le i hi) _ hS) hSμ
    (ENNReal.natCast_ne_top n) hr).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

/-- Passage from the integrated form to `Lᵖ` seminorms, including the exponent `∞`, at which the
inequality only asserts that `F` vanishes almost everywhere when `G` does. -/
private theorem eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le {F G : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ)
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
  have h' := eLpNorm_le_eLpNorm_of_lintegral_rpow_le (w := G) (ν := μ) ENNReal.toReal_nonneg hp_top
    hF.aestronglyMeasurable
    (by simpa [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg] using h _ hr)
  rwa [ENNReal.ofReal_toReal hp_top] at h'

/-- **The dual Doob inequality.** For a finite family of nonnegative functions `gᵢ` and
`1 ≤ p ≤ ∞`, the sum of the conditional expectations `E[gᵢ | ℱ i]` has `Lᵖ` seminorm at most `p`
times that of `∑ᵢ gᵢ`. The measure need not be finite and the `gᵢ` need not be integrable. At
`p = ∞` the factor `p` is infinite, so the bound only asserts that the left side vanishes when
`∑ᵢ gᵢ` does. -/
theorem eLpNorm_sum_condLExp_le {s : Finset ι} (hg : ∀ i ∈ s, AEMeasurable (g i) μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[g i | ℱ i] ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le
    (Finset.measurable_sum _ fun i _ ↦ measurable_condLExp' (ℱ i) μ (g i)).aemeasurable
    (fun r hr ↦ lintegral_sum_condLExp_rpow_le s hg hr)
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
seminorm at most `p` times that of `∑ᵢ gᵢ`. At `p = ∞` the factor `p` is infinite, so the bound
only asserts that the left side vanishes when `∑ᵢ gᵢ` does. -/
theorem eLpNorm_tsum_condLExp_le [Countable ι] (hg : ∀ i, AEMeasurable (g i) μ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑' i, μ⁻[g i | ℱ i] ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑' i, g i ω) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le
    (Measurable.tsum fun i ↦ measurable_condLExp' (ℱ i) μ (g i)).aemeasurable
    (fun r hr ↦ ?_) (fun hG ↦ ?_) hp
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
integrability of the `fᵢ` is assumed. At `p = ∞` the factor `p` is infinite, so the bound only
asserts that `∑ᵢ hᵢ` vanishes almost everywhere when `∑ᵢ fᵢ` does. -/
theorem eLpNorm_sum_le_of_isRelativeCondExp {s : Finset ι} {f h : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) (hf0 : ∀ i ∈ s, 0 ≤ᵐ[μ] f i)
    (hh : ∀ i ∈ s, IsRelativeCondExp (ℱ.le i) μ (f i) (h i)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, h i ω) p μ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  rcases eq_top_or_lt_top (eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ) with hF | hF
  · rw [hF, ENNReal.mul_top (zero_lt_one.trans_le hp).ne']
    exact le_top
  -- Each `fᵢ` lies below the sum, hence in `Lᵖ`, hence is σ-integrable for `ℱ i`.
  have hσ : ∀ i ∈ s, SigmaIntegrable (ℱ i) (f i) μ := fun i hi ↦ by
    refine MemLp.sigmaIntegrable (ℱ.le i) hp ((memLp_iff_eLpNorm_of_ne_zero
      (zero_lt_one.trans_le hp).ne').2 ((eLpNorm_mono_ae (hf i hi) ?_).trans_lt hF))
    filter_upwards [(eventually_all_finset s).2 hf0] with ω hω
    rw [Real.norm_of_nonneg (hω i hi), Real.norm_of_nonneg (Finset.sum_nonneg hω)]
    exact Finset.single_le_sum hω hi
  have hh0 : ∀ i ∈ s, 0 ≤ᵐ[μ] h i := fun i hi ↦ (hh i hi).ae_nonneg (hσ i hi) (hf0 i hi)
  have hcond : ∀ i ∈ s, (fun ω ↦ ENNReal.ofReal (h i ω)) =ᵐ[μ]
      μ⁻[fun ω ↦ ENNReal.ofReal (f i ω) | ℱ i] := fun i hi ↦
    (hh i hi).ofReal_ae_eq_condLExp (hσ i hi) (hf0 i hi)
  calc eLpNorm (fun ω ↦ ∑ i ∈ s, h i ω) p μ
      = eLpNorm (fun ω ↦ ∑ i ∈ s, μ⁻[fun ω ↦ ENNReal.ofReal (f i ω) | ℱ i] ω) p μ := by
        rw [← eLpNorm_sum_ofReal hh0]
        refine eLpNorm_congr_ae ?_
        filter_upwards [(eventually_all_finset s).2 hcond] with ω hω
        exact Finset.sum_congr rfl hω
    _ ≤ p * eLpNorm (fun ω ↦ ∑ i ∈ s, ENNReal.ofReal (f i ω)) p μ :=
        eLpNorm_sum_condLExp_le (fun i hi ↦ (hf i hi).aemeasurable.ennreal_ofReal) hp
    _ = p * eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
        rw [eLpNorm_sum_ofReal hf0]

/-- **The dual Doob inequality for countable families of relative conditional expectations.** If
`hᵢ` is a relative conditional expectation of an almost everywhere nonnegative real function `fᵢ`
with respect to `ℱ i` for each `i` in a countable index set, and `1 ≤ p ≤ ∞`, then
`‖∑ᵢ hᵢ‖ₚ ≤ p ‖∑ᵢ fᵢ‖ₚ`, where both series are summed in `ℝ≥0∞`, so no summability is
assumed. No integrability of the `fᵢ` is assumed either. At `p = ∞` the factor `p` is infinite, so
the bound only asserts that `∑ᵢ hᵢ` vanishes almost everywhere when `∑ᵢ fᵢ` does. -/
theorem eLpNorm_tsum_ofReal_le_of_isRelativeCondExp [Countable ι] {f h : ι → Ω → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hf0 : ∀ i, 0 ≤ᵐ[μ] f i)
    (hh : ∀ i, IsRelativeCondExp (ℱ.le i) μ (f i) (h i)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ ∑' i, ENNReal.ofReal (h i ω)) p μ ≤
      p * eLpNorm (fun ω ↦ ∑' i, ENNReal.ofReal (f i ω)) p μ := by
  rcases eq_top_or_lt_top (eLpNorm (fun ω ↦ ∑' i, ENNReal.ofReal (f i ω)) p μ) with hF | hF
  · rw [hF, ENNReal.mul_top (zero_lt_one.trans_le hp).ne']
    exact le_top
  -- Each `fᵢ` lies below the series, hence in `Lᵖ`, hence is σ-integrable for `ℱ i`.
  have hσ : ∀ i, SigmaIntegrable (ℱ i) (f i) μ := fun i ↦ by
    refine MemLp.sigmaIntegrable (ℱ.le i) hp ((memLp_iff_eLpNorm_of_ne_zero
      (zero_lt_one.trans_le hp).ne').2 ((eLpNorm_mono_eNorm_ae (hf i)
      ((hf0 i).mono fun ω hω ↦ ?_)).trans_lt hF))
    rw [Real.eNorm_of_nonneg hω, eNorm_eq_self]
    exact le_tsum (fun j ↦ ENNReal.ofReal (f j ω)) i
  calc eLpNorm (fun ω ↦ ∑' i, ENNReal.ofReal (h i ω)) p μ
      = eLpNorm (fun ω ↦ ∑' i, μ⁻[fun ω ↦ ENNReal.ofReal (f i ω) | ℱ i] ω) p μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 fun i ↦ (hh i).ofReal_ae_eq_condLExp (hσ i) (hf0 i)]
          with ω hω
        exact tsum_congr hω
    _ ≤ p * eLpNorm (fun ω ↦ ∑' i, ENNReal.ofReal (f i ω)) p μ :=
        eLpNorm_tsum_condLExp_le (fun i ↦ (hf i).aemeasurable.ennreal_ofReal) hp

/-! ### Garsia's lemma for increasing predictable processes -/

section Garsia

variable {𝒢 : Filtration ℕ m₀} {A : ℕ → Ω → ℝ≥0∞} {ξ : Ω → ℝ≥0∞} {n : ℕ}

/-- Garsia's pointwise inequality: telescoping the power `x ↦ x ^ r` along an increasing sequence
starting at `0` and summing by parts trades the increments of the sequence for its tails
`a n - a i`, weighted by the increments of the slopes `a i ^ (r - 1)`. -/
private theorem rpow_le_ofReal_mul_add_sum_tsub_mul_tsub {a : ℕ → ℝ≥0∞} (ha : Monotone a)
    (ha0 : a 0 = 0) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    a n ^ r ≤ ENNReal.ofReal r * (a 0 ^ (r - 1) * (a n - a 0) +
      ∑ i ∈ Finset.range n, (a (i + 1) ^ (r - 1) - a i ^ (r - 1)) * (a n - a i)) := by
  -- Telescope the power along `a`, with the tangent line at the right endpoint of each step.
  have htel : a n ^ r ≤ a 0 ^ r +
      ENNReal.ofReal r * ∑ j ∈ Finset.range n, a (j + 1) ^ (r - 1) * (a (j + 1) - a j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc a (n + 1) ^ r
          ≤ a n ^ r + ENNReal.ofReal r * a (n + 1) ^ (r - 1) * (a (n + 1) - a n) :=
            ENNReal.rpow_le_rpow_add_ofReal_mul_rpow_sub_one_mul_tsub hr _ _
        _ ≤ _ := by
            rw [Finset.sum_range_succ, mul_add, ← add_assoc, mul_assoc]
            gcongr
  rw [ha0, ENNReal.zero_rpow_of_pos (by linarith), zero_add,
    sum_range_mul_tsub_eq (v := fun j ↦ a j ^ (r - 1))
      (fun i j hij ↦ ENNReal.rpow_le_rpow (ha hij) (by linarith)) ha n] at htel
  exact htel

/-- **Garsia's lemma in integrated form.** Let `A` be an increasing process with `A 0 = 0` that is
predictable for a filtration `𝒢` indexed by `ℕ`: `A (j + 1)` is `𝒢 j`-measurable. If for a
horizon `n` the conditional tails are dominated by `ξ`, that is, `∫_s (A n - A j) ≤ ∫_s ξ` for
every `j < n` and every `𝒢 j`-measurable set `s`, then `∫ (A n) ^ r ≤ r ∫ (A n) ^ (r - 1) ξ` for
every `1 ≤ r`. No σ-finiteness of the measure is needed. -/
theorem lintegral_rpow_le_ofReal_mul_lintegral_rpow_sub_one_mul (hA0 : A 0 = 0)
    (hA : ∀ ω, Monotone fun j ↦ A j ω) (hpred : ∀ j, Measurable[𝒢 j] (A (j + 1)))
    (hξ : AEMeasurable ξ μ)
    (h : ∀ j < n, ∀ s, MeasurableSet[𝒢 j] s → ∫⁻ ω in s, (A n ω - A j ω) ∂μ ≤ ∫⁻ ω in s, ξ ω ∂μ)
    {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ ω, A n ω ^ r ∂μ ≤ ENNReal.ofReal r * ∫⁻ ω, A n ω ^ (r - 1) * ξ ω ∂μ := by
  have hr0 : 0 < r := by linarith
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hA0, ENNReal.zero_rpow_of_pos hr0]
  have hmeas (j : ℕ) : Measurable[𝒢 j] (A j) := by
    cases j with
    | zero => rw [hA0]; exact measurable_const
    | succ j => exact (hpred j).mono (𝒢.mono j.le_succ) le_rfl
  -- The slopes `A j ^ (r - 1)` increase, and their increments are predictable weights.
  set v : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ A j ω ^ (r - 1)
  have hvmono (ω : Ω) : Monotone fun j ↦ v j ω := fun i j hij ↦
    ENNReal.rpow_le_rpow (hA ω hij) (by linarith)
  have hw (i : ℕ) : Measurable[𝒢 i] fun ω ↦ v (i + 1) ω - v i ω :=
    ((hpred i).pow_const _).sub ((hmeas i).pow_const _)
  have hw0 : Measurable[𝒢 0] (v 0) := (hmeas 0).pow_const _
  have htail (i : ℕ) : Measurable fun ω ↦ A n ω - A i ω :=
    ((hmeas n).mono (𝒢.le n) le_rfl).sub ((hmeas i).mono (𝒢.le i) le_rfl)
  have hwm (i : ℕ) : Measurable fun ω ↦ v (i + 1) ω - v i ω := (hw i).mono (𝒢.le i) le_rfl
  have hw0m : Measurable (v 0) := hw0.mono (𝒢.le 0) le_rfl
  have hpt (ω : Ω) := rpow_le_ofReal_mul_add_sum_tsub_mul_tsub (hA ω) (congrFun hA0 ω) hr n
  -- Each tail, tested against its predictable weight, is dominated by `ξ`.
  calc ∫⁻ ω, A n ω ^ r ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal r * (v 0 ω * (A n ω - A 0 ω) +
          ∑ i ∈ Finset.range n, (v (i + 1) ω - v i ω) * (A n ω - A i ω)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal r * (∫⁻ ω, v 0 ω * (A n ω - A 0 ω) ∂μ +
          ∑ i ∈ Finset.range n, ∫⁻ ω, (v (i + 1) ω - v i ω) * (A n ω - A i ω) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (hw0m.fun_mul (htail 0)),
          lintegral_finsetSum _ fun i _ ↦ (hwm i).fun_mul (htail i)]
    _ ≤ ENNReal.ofReal r * (∫⁻ ω, v 0 ω * ξ ω ∂μ +
          ∑ i ∈ Finset.range n, ∫⁻ ω, (v (i + 1) ω - v i ω) * ξ ω ∂μ) := by
        gcongr ENNReal.ofReal r * (?_ + ∑ i ∈ Finset.range n, ?_) with i hi
        · exact MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (𝒢.le 0)
            (htail 0).aemeasurable hξ hw0 (h 0 hn)
        · exact MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (𝒢.le i)
            (htail i).aemeasurable hξ (hw i) (h i (Finset.mem_range.1 hi))
    _ = ENNReal.ofReal r * ∫⁻ ω, A n ω ^ (r - 1) * ξ ω ∂μ := by
        rw [← lintegral_finsetSum' _ fun i _ ↦ ((hwm i).aemeasurable.fun_mul hξ),
          ← lintegral_add_left' (hw0m.aemeasurable.fun_mul hξ)]
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        rw [← Finset.sum_mul, ← add_mul, add_sum_range_tsub (hvmono ω)]

/-- Garsia's inequality for the truncation `min (A n) M` on a set `S` of finite measure in the
first σ-algebra of the filtration, where the truncated power has finite integral. -/
private theorem setLIntegral_min_rpow_le_of_forall_setLIntegral_tsub_le (hA0 : A 0 = 0)
    (hA : ∀ ω, Monotone fun j ↦ A j ω) (hpred : ∀ j, Measurable[𝒢 j] (A (j + 1)))
    (hξ : AEMeasurable ξ μ)
    (h : ∀ j < n, ∀ s, MeasurableSet[𝒢 j] s → ∫⁻ ω in s, (A n ω - A j ω) ∂μ ≤ ∫⁻ ω in s, ξ ω ∂μ)
    {S : Set Ω} (hS : MeasurableSet[𝒢 0] S) (hSμ : μ S ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫⁻ ω in S, min (A n ω) M ^ r ∂μ ≤ ENNReal.ofReal r ^ r * ∫⁻ ω in S, ξ ω ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSμ
  set B : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ min (A j ω) M with hB
  have hBn : Measurable (B n) := by
    cases n with
    | zero => simp only [hB, hA0, Pi.zero_apply]; exact measurable_const
    | succ n => exact ((hpred n).mono (𝒢.le n) le_rfl).min measurable_const
  -- The truncation keeps the hypotheses, now for the restriction of `μ` to `S`.
  have hgarsia := lintegral_rpow_le_ofReal_mul_lintegral_rpow_sub_one_mul (μ := μ.restrict S)
    (𝒢 := 𝒢) (A := B) (n := n) (by ext ω; simp [hB, hA0])
    (fun ω i j hij ↦ min_le_min_right M (hA ω hij))
    (fun j ↦ (hpred j).min measurable_const) hξ.restrict (fun j hj s hs ↦ by
      have hsS : MeasurableSet[𝒢 j] (s ∩ S) := hs.inter (𝒢.mono (Nat.zero_le j) _ hS)
      rw [Measure.restrict_restrict (𝒢.le j _ hs)]
      refine le_trans (lintegral_mono fun ω ↦ ?_) (h j hj _ hsS)
      rw [hB, tsub_le_iff_right, ← min_add_add_left]
      exact min_le_min le_tsub_add le_add_self) hr
  -- Hölder's inequality and cancellation of the finite factor.
  have holder : ∫⁻ ω in S, B n ω ^ (r - 1) * ξ ω ∂μ ≤
      (∫⁻ ω in S, ξ ω ^ r ∂μ) ^ (1 / r) * (∫⁻ ω in S, B n ω ^ r ∂μ) ^ ((r - 1) / r) := by
    rcases hr.eq_or_lt with rfl | hr1
    · simp
    simp_rw [mul_comm (B n _ ^ (r - 1))]
    rw [← one_div_div r (r - 1)]
    exact ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow
      (Real.HolderConjugate.conjExponent hr1) hξ.restrict hBn.aemeasurable
  have hI : ∫⁻ ω in S, B n ω ^ r ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le hM) hSμ)
      ((lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (min_le_right _ M) hr0.le).trans_eq
        (setLIntegral_const S _))
  have hcancel := ENNReal.rpow_one_sub_le_of_le_mul_rpow (by rw [div_lt_one hr0]; linarith) hI
    ((hgarsia.trans (mul_le_mul_right holder _)).trans_eq (mul_assoc _ _ _).symm)
  have hexp : 1 - (r - 1) / r = r⁻¹ := by field_simp; ring
  rw [hexp] at hcancel
  calc ∫⁻ ω in S, B n ω ^ r ∂μ = ((∫⁻ ω in S, B n ω ^ r ∂μ) ^ r⁻¹) ^ r :=
        (ENNReal.rpow_inv_rpow hr0.ne' _).symm
    _ ≤ (ENNReal.ofReal r * (∫⁻ ω in S, ξ ω ^ r ∂μ) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hcancel hr0.le
    _ = ENNReal.ofReal r ^ r * ∫⁻ ω in S, ξ ω ^ r ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
          ENNReal.rpow_one]

/-- **Garsia's lemma.** Let `A` be an increasing process with `A 0 = 0` that is predictable for
a filtration `𝒢` indexed by `ℕ`, on whose first σ-algebra the measure is σ-finite:
`A (j + 1)` is `𝒢 j`-measurable. If for a horizon `n` the conditional tails are dominated by
`ξ`, that is, `∫_s (A n - A j) ≤ ∫_s ξ` for every `j < n` and every `𝒢 j`-measurable set `s`, then
`‖A n‖ₚ ≤ p ‖ξ‖ₚ` for every `1 ≤ p ≤ ∞`. At `p = ∞` the factor `p` is infinite, so the bound
only asserts that `A n` vanishes almost everywhere when `ξ` does. The measure may be infinite and
no integrability is assumed. -/
theorem eLpNorm_le_mul_eLpNorm_of_forall_setLIntegral_tsub_le [SigmaFinite (μ.trim (𝒢.le 0))]
    (hA0 : A 0 = 0)
    (hA : ∀ ω, Monotone fun j ↦ A j ω) (hpred : ∀ j, Measurable[𝒢 j] (A (j + 1)))
    (hξ : AEMeasurable ξ μ)
    (h : ∀ j < n, ∀ s, MeasurableSet[𝒢 j] s → ∫⁻ ω in s, (A n ω - A j ω) ∂μ ≤ ∫⁻ ω in s, ξ ω ∂μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (A n) p μ ≤ p * eLpNorm ξ p μ := by
  have hAn : Measurable (A n) := by
    cases n with
    | zero => rw [hA0]; exact measurable_const
    | succ n => exact (hpred n).mono (𝒢.le n) le_rfl
  refine eLpNorm_le_mul_eLpNorm_of_lintegral_rpow_le hAn.aemeasurable (fun r hr ↦ ?_)
    (fun hξ0 ↦ ?_) hp
  · -- Truncate at finite heights, then test on the sets of finite measure of `𝒢 0`.
    have hr0 : 0 < r := by linarith
    rw [lintegral_congr fun ω ↦ ENNReal.rpow_eq_iSup_min_natCast_rpow (A n ω) hr0,
      lintegral_iSup (fun k ↦ (hAn.min measurable_const).pow_const r)
        fun k l hkl ω ↦ by dsimp only; gcongr]
    refine iSup_le fun k ↦ lintegral_le_of_forall_fin_meas_trim_le (𝒢.le 0) _ fun S hS hSμ ↦ ?_
    exact (setLIntegral_min_rpow_le_of_forall_setLIntegral_tsub_le hA0 hA hpred hξ h hS hSμ
      (ENNReal.natCast_ne_top k) hr).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  · -- If `ξ` vanishes, the first tail inequality forces `A n` to vanish.
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [hA0]
    have h0 := h 0 hn Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ, hA0, Pi.zero_apply, tsub_zero] at h0
    rw [lintegral_congr_ae hξ0] at h0
    simp only [Pi.zero_apply, lintegral_zero, nonpos_iff_eq_zero] at h0
    exact (lintegral_eq_zero_iff hAn).1 h0

end Garsia

end TauCeti
