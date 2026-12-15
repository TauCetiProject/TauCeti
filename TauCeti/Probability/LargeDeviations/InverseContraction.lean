/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.LargestTerm
import TauCeti.Data.EReal.Operations

/-!
# The inverse contraction principle

The contraction principle carries a large deviation principle forward along a continuous map.
The inverse contraction principle carries one back along a continuous injection `f : X → Y` into
a Hausdorff space: if the family `μ i` is exponentially tight and the pushforwards `(μ i).map f`
satisfy a weak large deviation principle with rate function `J`, then the family `μ i` satisfies
the large deviation principle with the rate function `J ∘ f`, and this rate function is good.

On a compact set `K` the injection `f` is a homeomorphism onto its image. So the image of a
compact set is compact, which gives the upper bound on compact sets, and exponential tightness
extends it to closed sets. For the lower bound at a point `x` of an open set `G`, the image of
the compact set `K \ G` is closed and misses `f x`, so its complement is an open set of `Y` whose
preimage lies in `G ∪ Kᶜ`; the mass of `Kᶜ` is negligible for a suitable `K`.

## Main results

* `TauCeti.Probability.IsExponentiallyTight.hasLDP_of_map`: the inverse contraction principle.
* `TauCeti.Probability.IsExponentiallyTight.isGoodRateFunction_comp_of_map`: its rate function
  `J ∘ f` is good.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 4.2.4.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  Theorem 24.11 (ii).
-/

public section

open Filter Topology MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {ι X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
  {μ : ι → Measure X} {f : X → Y} {J : Y → ℝ≥0∞}

namespace IsExponentiallyTight

/-- The lower bound of the inverse contraction principle at a point `x` of an open set `G`. -/
private theorem neg_le_liminf_of_map [T2Space Y] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hf : Continuous f) (hinj : Function.Injective f)
    (hfm : ∀ᶠ i in l, AEMeasurable f (μ i))
    (hlower : ∀ U : Set Y, IsOpen U → -((⨅ y ∈ U, J y : ℝ≥0∞) : EReal) ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((μ i).map f U)) l)
    {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) :
    -(J (f x) : EReal) ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l := by
  by_contra! hlt
  obtain ⟨y, -, hy⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨K, hK, hKL⟩ := isExponentiallyTight_iff.1 ht (-y)
  rw [← EReal.coe_neg, neg_neg] at hKL
  -- The image of the compact set `insert x K \ G` is closed and misses `f x`.
  have hC : IsCompact (f '' (insert x K \ G)) := ((hK.insert x).diff hG).image hf
  have hxU : f x ∈ (f '' (insert x K \ G))ᶜ := by
    rintro ⟨z, hz, hzx⟩
    exact hz.2 (hinj hzx ▸ hx)
  -- The preimage of its complement lies in `G ∪ Kᶜ`.
  have hsub : f ⁻¹' (f '' (insert x K \ G))ᶜ ⊆ G ∪ Kᶜ := fun z hz => by
    by_contra hzG
    rw [mem_union, not_or, mem_compl_iff, not_not] at hzG
    exact hz ⟨z, ⟨mem_insert_of_mem x hzG.2, hzG.1⟩, rfl⟩
  have hle : ∀ᶠ i in l, (μ i).map f (f '' (insert x K \ G))ᶜ ≤ μ i G + μ i Kᶜ := by
    filter_upwards [hfm] with i hi
    rw [Measure.map_apply_of_aemeasurable hi hC.isClosed.isOpen_compl.measurableSet]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  refine lt_irrefl (-(J (f x) : EReal)) ?_
  calc -(J (f x) : EReal)
      ≤ -((⨅ y ∈ (f '' (insert x K \ G))ᶜ, J y : ℝ≥0∞) : EReal) :=
        EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le _ hxU))
    _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) *
          ENNReal.log ((μ i).map f (f '' (insert x K \ G))ᶜ)) l :=
        hlower _ hC.isClosed.isOpen_compl
    _ ≤ liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G + μ i Kᶜ)) l :=
        ENNReal.liminf_coe_mul_log_mono hle
    _ ≤ max (liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i G)) l)
          (limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i Kᶜ)) l) :=
        ENNReal.liminf_coe_mul_log_add_le _ _ hε
    _ < -(J (f x) : EReal) := max_lt hlt (hKL.trans_lt hy)

/-- **The inverse contraction principle.** Let `f : X → Y` be a continuous injection into a
Hausdorff space, measurable for eventually every `μ i`, and let the inverse speed tend to `0`.
If the family `μ i` is exponentially tight and the pushforwards `(μ i).map f` satisfy a weak large
deviation principle with rate function `J`, then the family `μ i` satisfies the large deviation
principle with the rate function `J ∘ f`. -/
theorem hasLDP_of_map [T2Space Y] (ht : IsExponentiallyTight l ε μ) (hε : Tendsto ε l (𝓝 0))
    (hf : Continuous f) (hinj : Function.Injective f) (hfm : ∀ᶠ i in l, AEMeasurable f (μ i))
    (h : HasWeakLDP l ε (fun i => (μ i).map f) J) : HasLDP l ε μ (J ∘ f) := by
  refine ⟨LowerSemicontinuous.comp h.lowerSemicontinuous hf, fun G hG => ?_, fun F hF =>
    ht.limsup_coe_mul_log_le_of_isClosed hε (fun K hK => ?_) hF⟩
  · exact TauCeti.EReal.neg_coe_ennreal_biInf_le_iff.2 fun x hx =>
      ht.neg_le_liminf_of_map hε hf hinj hfm h.lower_bound hG hx
  -- A compact set has no more mass than its compact image under the pushforward.
  · have hle : ∀ᶠ i in l, μ i K ≤ (μ i).map f (f '' K) := by
      filter_upwards [hfm] with i hi
      exact (measure_mono (subset_preimage_image f K)).trans (Measure.le_map_apply hi _)
    calc limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (μ i K)) l
        ≤ limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log ((μ i).map f (f '' K))) l :=
          ENNReal.limsup_coe_mul_log_mono hle
      _ ≤ -((⨅ y ∈ f '' K, J y : ℝ≥0∞) : EReal) := h.upper_bound _ (hK.image hf)
      _ = -((⨅ x ∈ K, (J ∘ f) x : ℝ≥0∞) : EReal) := by
          simp only [iInf_image, Function.comp_apply]

/-- The rate function `J ∘ f` of the inverse contraction principle is good, along a nontrivial
filter. -/
theorem isGoodRateFunction_comp_of_map [T2Space Y] [l.NeBot] (ht : IsExponentiallyTight l ε μ)
    (hε : Tendsto ε l (𝓝 0)) (hf : Continuous f) (hinj : Function.Injective f)
    (hfm : ∀ᶠ i in l, AEMeasurable f (μ i))
    (h : HasWeakLDP l ε (fun i => (μ i).map f) J) : IsGoodRateFunction (J ∘ f) := by
  -- A space with a continuous injection into a Hausdorff space is Hausdorff.
  have : T2Space X := .of_injective_continuous hinj hf
  have hLDP := ht.hasLDP_of_map hε hf hinj hfm h
  exact ht.isGoodRateFunction hLDP.lowerSemicontinuous hLDP.lower_bound

end IsExponentiallyTight

end TauCeti.Probability
