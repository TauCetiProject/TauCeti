/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Summable series of integer weights

A series of integrable integer weights with summable masses has a measurable integer
representative and converges to it almost everywhere
(`MeasureTheory.exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top`). More generally, a
series of real functions with summable masses can be integrated term by term against a bounded
measurable function (`MeasureTheory.hasSum_integral_mul_of_tsum_lintegral_ne_top`).

The integer representative is adapted from Riccardo Brasca's integer-series theorem in
[ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/4f5e339e4671d3e42f371a465b8ecc0b03c22abe/ForTauCeti/Analysis/Distribution/Rectifiable/TopDegreeSeries.lean
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

/-- The sum of a series of integer weights with summable `L¹` norms is represented
almost everywhere by a measurable integrable integer weight. -/
theorem exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top
    {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X} {w : ι → X → ℤ}
    (hw : ∀ i, AEMeasurable (w i) μ)
    (hfin : (∑' i, ∫⁻ x, ‖(w i x : ℝ)‖ₑ ∂μ) ≠ ∞) :
    ∃ v : X → ℤ, Measurable v ∧ Integrable (fun x ↦ (v x : ℝ)) μ ∧
      ∀ᵐ x ∂μ, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ) := by
  have hw' (i : ι) : AEStronglyMeasurable (fun x ↦ (w i x : ℝ)) μ :=
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable (hw i)).aestronglyMeasurable
  have hwlp (i : ι) : MemLp (fun x ↦ (w i x : ℝ)) 1 μ := by
    apply memLp_one_iff_integrable.mpr
    exact ⟨hw' i, (le_tsum _ i).trans_lt hfin.lt_top⟩
  let F (i : ι) : Lp ℝ 1 μ := (hwlp i).toLp _
  have hnorm : (∑' i, ‖F i‖ₑ) ≠ ∞ := by
    simpa only [F, Lp.eNorm_toLp, eLpNorm_one_eq_lintegral_eNorm (hw' _)] using hfin
  let v : Lp ℝ 1 μ := ∑' i, F i
  have hsum : ∀ᵐ x ∂μ, HasSum (fun i ↦ (w i x : ℝ)) (v x) := by
    filter_upwards [Lp.hasSum_coeFn_tsum hnorm,
      ae_all_iff.2 (fun i ↦ (hwlp i).coeFn_toLp)] with x hx hx'
    convert hx using 1
    exact funext fun i ↦ (hx' i).symm
  have hz : ∀ᵐ x ∂μ, (⌊v x⌋ : ℝ) = v x := by
    filter_upwards [hsum] with x hx
    obtain ⟨z, hz⟩ := Real.isClosed_range_intCast.mem_of_tendsto hx
      (.of_forall fun s ↦ ⟨∑ i ∈ s, w i x, by simp only [Int.cast_sum]⟩)
    rw [← hz, Int.floor_intCast]
  refine ⟨fun x ↦ ⌊v x⌋, Int.measurable_floor.comp (Lp.stronglyMeasurable v).measurable,
    (integrable_congr hz).2 (memLp_one_iff_integrable.mp (Lp.memLp v)), ?_⟩
  filter_upwards [hsum, hz] with x hx hx'
  rwa [hx']

/-- An absolutely integrable series of real functions can be integrated term by term
against an almost everywhere bounded, almost everywhere strongly measurable real function. -/
theorem hasSum_integral_mul_of_tsum_lintegral_ne_top
    {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X} {w : ι → X → ℝ}
    {v : X → ℝ} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (hmass : (∑' i, ∫⁻ y, ‖w i y‖ₑ ∂μ) ≠ ∞)
    (hv : ∀ᵐ y ∂μ, HasSum (fun i ↦ w i y) (v y))
    {g : X → ℝ} (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) :
    HasSum (fun i ↦ ∫ y, w i y * g y ∂μ) (∫ y, v y * g y ∂μ) := by
  have hright (i : ι) : Integrable (fun y ↦ w i y * g y) μ :=
    (show Integrable (w i) μ from ⟨hw i, (le_tsum _ i).trans_lt hmass.lt_top⟩).mul_bdd hg hC
  have hmass' : (∑' i : ι, ∫⁻ y, ‖w i y * g y‖ₑ ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (b := ‖C‖ₑ) hmass eNorm_ne_top) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun i ↦ ?_
    rw [mul_comm, ← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono_ae (hC.mono fun x hx ↦ ?_)
    rw [eNorm_mul, mul_comm]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hx.trans (Real.le_norm_self C))
  have habs : Summable (fun i : ι ↦ ∫ y, ‖w i y * g y‖ ∂μ) := by
    have he : Summable (fun i : ι ↦ ‖∫ y, ‖w i y * g y‖ ∂μ‖) :=
      tsum_eNorm_ne_top_iff_summable_norm.mp (by
        simpa only [eNorm_integral_norm_eq_lintegral_eNorm (hright _)] using hmass')
    simpa only [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))] using he
  convert hasSum_integral_of_summable_integral_norm hright habs using 1
  exact integral_congr_ae (hv.mono fun y hy ↦ (hy.mul_right (g y)).tsum_eq.symm)

end MeasureTheory
