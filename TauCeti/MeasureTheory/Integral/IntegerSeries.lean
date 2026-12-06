/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Summable series of integer weights

A series of integrable integer weights with summable masses has a measurable integer
representative and converges to it almost everywhere. The same construction gives a locally
integrable representative when the mass series is finite on compact subsets of an open set.
The measure of the union of the supports is bounded by the sum of the masses.

Adapted from Riccardo Brasca's integer-series theorem in
[ColdingMinicozziTheory][source].

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/4f5e339e4671d3e42f371a465b8ecc0b03c22abe/ForTauCeti/Analysis/Distribution/Rectifiable/TopDegreeSeries.lean
-/

public section

open Filter Set
open scoped ENNReal Topology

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

/-- The measure of the union of the nonzero sets of integer weights, intersected with `K`,
is at most the sum of the integrals of their absolute values on `K`. -/
theorem measure_iUnion_int_support_inter_le_tsum_lintegral {X ι : Type*}
    [MeasurableSpace X] [Countable ι] {μ : Measure X} {θ : ι → X → ℤ} {K : Set X}
    (hθ : ∀ i, MeasurableSet {x | θ i x ≠ 0}) :
    μ ((⋃ i, {x | θ i x ≠ 0}) ∩ K) ≤ ∑' i, ∫⁻ x in K, ‖(θ i x : ℝ)‖ₑ ∂μ := by
  let S (i : ι) := {x | θ i x ≠ 0}
  let ν := μ.restrict K
  have hb (i : ι) : ν (S i) ≤ ∫⁻ x, ‖(θ i x : ℝ)‖ₑ ∂ν := by
    have he : ν (S i) = ∫⁻ _ in S i, (1 : ℝ≥0∞) ∂ν := by simp
    rw [he]
    refine (setLIntegral_mono' (hθ i) fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  calc
    μ ((⋃ i, S i) ∩ K) = ν (⋃ i, S i) := (Measure.restrict_apply (MeasurableSet.iUnion hθ)).symm
    _ ≤ ∑' i, ν (S i) := measure_iUnion_le _
    _ ≤ _ := tsum_le_tsum hb

/-- Integer weights whose absolute integrals have finite sum on each compact subset of an
open set have a measurable locally integrable sum. The representative vanishes wherever all
summands vanish and gives the pointwise sum almost everywhere on each such compact subset. -/
theorem exists_locallyIntegrableOn_intCast_hasSum {X ι : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {w : ι → X → ℤ} {U : Set X} (hU : IsOpen U)
    (hwt : ∀ i, Measurable (w i))
    (hwfin : ∀ K, IsCompact K → K ⊆ U →
      (∑' i, ∫⁻ x in K, ‖(w i x : ℝ)‖ₑ ∂μ) ≠ ∞) :
    ∃ v : X → ℤ, Measurable v ∧ (∀ x, (∀ i, w i x = 0) → v x = 0) ∧
      LocallyIntegrableOn (fun x ↦ (v x : ℝ)) U μ ∧
      ∀ K, IsCompact K → K ⊆ U →
        ∀ᵐ x ∂μ.restrict K, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ 0, measurable_const, by simp, ?_, fun _ _ _ ↦ .of_forall fun _ ↦ by simp⟩
    simpa only [Int.cast_zero] using (locallyIntegrableOn_zero (s := U) (μ := μ) (ε'' := ℝ))
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  let I (n : ℕ) := (Finset.range n).image s
  have hI : Tendsto I atTop atTop := by
    apply ((Finset.image_mono s).comp Finset.range_mono).tendsto_atTop_finset
    intro i
    obtain ⟨j, rfl⟩ := hs i
    exact ⟨j + 1, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩⟩
  let v (x : X) := ⌊limsup (fun n ↦ ∑ i ∈ I n, (w i x : ℝ)) atTop⌋
  have hwmeas (i : ι) : Measurable (fun x ↦ (w i x : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (hwt i)
  have hvm : Measurable v := Int.measurable_floor.comp
    (Measurable.limsup (fun n ↦ Finset.measurable_sum _ fun i _ ↦ hwmeas i))
  have hloc (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) :
      IntegrableOn (fun x ↦ (v x : ℝ)) K μ ∧
        ∀ᵐ x ∂μ.restrict K, HasSum (fun i ↦ (w i x : ℝ)) (v x : ℝ) := by
    obtain ⟨z, _, hzi, hz⟩ := exists_integrable_intCast_hasSum_of_tsum_lintegral_ne_top
      (fun i ↦ (hwt i).aemeasurable) (hwfin K hK hKU)
    have heq : ∀ᵐ x ∂μ.restrict K, v x = z x := by
      filter_upwards [hz] with x hx
      -- Sample the finite partial sums in `HasSum` along the exhaustion `I`.
      have hp : Tendsto (fun J : Finset ι ↦ ∑ i ∈ J, (w i x : ℝ)) atTop (𝓝 (z x : ℝ)) := hx
      have ht : Tendsto (fun n ↦ ∑ i ∈ I n, (w i x : ℝ)) atTop (𝓝 (z x : ℝ)) := hp.comp hI
      simp [v, ht.limsup_eq]
    exact ⟨hzi.congr (heq.mono fun _ hx ↦ congrArg (Int.cast : ℤ → ℝ) hx.symm),
      hz.mp (heq.mono fun _ hx hz ↦ hx.symm ▸ hz)⟩
  refine ⟨v, hvm, fun x hx ↦ ?_, ?_, fun K hK hKU ↦ (hloc K hK hKU).2⟩
  · simp [v, hx]
  · exact (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hKU hK ↦ (hloc K hK hKU).1

end MeasureTheory
