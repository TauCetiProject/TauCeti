/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Summable series of integer weights

A series of integrable integer weights with summable masses has a measurable integer
representative and converges to it almost everywhere.

Adapted from Riccardo Brasca's integer-series theorem in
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

end MeasureTheory
