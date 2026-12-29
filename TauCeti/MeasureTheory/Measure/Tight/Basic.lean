/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Tight sets of measures

A tight set of measures has a common σ-compact carrier: compact sets `K j` whose complements have
mass at most `j⁻¹` under every measure of the set, so that the union of the `K j` carries every
measure of the set.

Mathlib's `MeasureTheory.isTightMeasureSet_singleton` says that a single finite measure on a
complete second-countable pseudo-metrizable space is tight, and `IsTightMeasureSet.union` says
that tightness survives a binary union. Together they give tightness of any *finite* set of
finite measures, which is the form the Prokhorov extraction arguments need in order to discard
the finitely many exceptional members of a family for which a uniform tail bound is unavailable.

## Main declarations

* `MeasureTheory.IsTightMeasureSet.exists_seq_isCompact_measure_compl_le`: a tight set of measures
  has compact sets `K j` with uniform tail bounds `j⁻¹` whose union carries every measure of the
  set.
* `IsProperMap.isTightMeasureSet_of_map`: a set of measures is tight if its image under a proper
  map is.
* `TauCeti.isTightMeasureSet_of_forall_exists_isCompact`: a set of measures is tight if countably
  many events of arbitrarily small mass can be removed so that what remains lies in a compact set.
  `TauCeti.isTightMeasureSet_of_forall_exists_isCompact_closure` is the case where what remains is
  relatively compact.
* `TauCeti.isTightMeasureSet_of_forall_map`: a set of measures is tight if its images under
  countably many almost everywhere measurable maps are, provided that the points sent by all these
  maps into given compact sets lie in a compact set.
* `TauCeti.isTightMeasureSet_of_forall_exists_finset_compl_closedBall_le`: in a complete
  pseudometric space, a set of measures is tight if for every `r > 0` and `ε > 0` finitely many
  closed `r`-balls leave mass at most `ε` uniformly.
* `TopologicalSpace.IsSeparable.isTightMeasureSet_singleton`: a finite Borel measure on a
  completely pseudometrizable space carried by a separable set is tight.
* `TauCeti.isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton`: a finite set of
  individually tight measures is tight in any topological space.
* `TauCeti.isTightMeasureSet_of_finite`: a finite set of finite measures is tight.
* `TauCeti.isTightMeasureSet_range_of_finite`: a family of finite measures indexed by a finite type
  has tight range.
* `TauCeti.isTightMeasureSet_range_of_eventually_eq`: a family of finite measures that is equal to
  a fixed measure off finitely many indices has tight range.
* `MeasureTheory.IsTightMeasureSet.map_of_r1Space`: the images of a tight set of measures under a
  continuous map to an R₁ space, for instance a pseudo-metrizable one, are tight.
* `MeasureTheory.IsTightMeasureSet.of_map`: a set of measures is tight if its images under a map
  that tends to infinity at infinity, such as a closed embedding, are tight.
* `MeasureTheory.IsTightMeasureSet.exists_isCompact_forall_mem_of_dirac`,
  `TauCeti.isTightMeasureSet_range_dirac_iff`: a family of Dirac masses is tight if and only if
  their atoms lie in one compact set.
* `MeasureTheory.IsTightMeasureSet.range_map_of_aemeasurable`: a family of image measures is tight
  if its subfamily given by the almost everywhere measurable maps is.
* `Filter.Tendsto.isTightMeasureSet_range_dirac`: the Dirac masses at the terms of a convergent
  sequence form a tight set.
* `TauCeti.not_isTightMeasureSet_range_dirac_of_pairwise_le_dist`: the Dirac masses at infinitely
  many points with mutual distances bounded below do not form a tight set.
* `MeasureTheory.IsTightMeasureSet.ae_exists_mapClusterPt`: random elements with tight laws almost
  surely have a cluster point along a nontrivial countably generated filter.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α]

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **A tight set of measures has a common σ-compact carrier.** There are compact sets `K j` whose
complements have mass at most `j⁻¹` under every measure of the set, and their union carries every
measure of the set. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.exists_seq_isCompact_measure_compl_le
    {S : Set (Measure α)} (hS : IsTightMeasureSet S) :
    ∃ K : ℕ → Set α, (∀ j, IsCompact (K j)) ∧ (∀ j, ∀ μ ∈ S, μ (K j)ᶜ ≤ (j : ℝ≥0∞)⁻¹) ∧
      ∀ μ ∈ S, μ (⋃ j, K j)ᶜ = 0 := by
  choose K hKc hKS using fun j : ℕ ↦ isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    hS (j : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
  refine ⟨K, hKc, hKS, fun μ hμ ↦ nonpos_iff_eq_zero.mp <|
    ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun j ↦ ?_⟩
  exact (measure_mono (compl_subset_compl.2 (subset_iUnion K j))).trans (hKS j μ hμ)

/-- **Tightness is reflected by proper maps.** If the images of the measures of `S` under a proper
map `f`, almost everywhere measurable for each of them, form a tight set, then `S` is tight. This
applies to closed embeddings. -/
theorem _root_.IsProperMap.isTightMeasureSet_of_map {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f)
    {S : Set (Measure X)} (hfm : ∀ μ ∈ S, AEMeasurable f μ)
    (hS : IsTightMeasureSet (Measure.map f '' S)) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun μ hμ ↦
    (Measure.le_map_apply (hfm μ hμ) Kᶜ).trans (hKS _ (mem_image_of_mem _ hμ))⟩

/-- **Tightness by removing countably many events.** A set `S` of measures is tight if, for every
family of positive bounds `ε i` indexed by a countable type, there are events `B i` with
`P (B i) ≤ ε i` for every `P ∈ S` such that the complement of their union is contained in a compact
set. -/
theorem isTightMeasureSet_of_forall_exists_isCompact {ι β : Type*} [Countable ι]
    [MeasurableSpace β] [TopologicalSpace β] {S : Set (Measure β)}
    (h : ∀ ε : ι → ℝ≥0∞, (∀ i, 0 < ε i) → ∃ B : ι → Set β,
      (∀ P ∈ S, ∀ i, P (B i) ≤ ε i) ∧ ∃ C, IsCompact C ∧ (⋃ i, B i)ᶜ ⊆ C) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun η hη ↦ ?_
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hη.ne' ι
  obtain ⟨B, hBS, C, hC, hBC⟩ := h ε hε
  refine ⟨C, hC, fun P hP ↦ ?_⟩
  calc P Cᶜ ≤ P (⋃ i, B i) := measure_mono (compl_subset_comm.1 hBC)
    _ ≤ ∑' i, P (B i) := measure_iUnion_le B
    _ ≤ ∑' i, ε i := tsum_le_tsum (hBS P hP)
    _ ≤ η := hsum.le

/-- **Tightness by removing countably many events, with a relatively compact complement.** This is
`TauCeti.isTightMeasureSet_of_forall_exists_isCompact` when the complement of the union of the
events `B i` has compact closure. -/
theorem isTightMeasureSet_of_forall_exists_isCompact_closure {ι β : Type*} [Countable ι]
    [MeasurableSpace β] [TopologicalSpace β] {S : Set (Measure β)}
    (h : ∀ ε : ι → ℝ≥0∞, (∀ i, 0 < ε i) → ∃ B : ι → Set β,
      (∀ P ∈ S, ∀ i, P (B i) ≤ ε i) ∧ IsCompact (closure (⋃ i, B i)ᶜ)) :
    IsTightMeasureSet S :=
  isTightMeasureSet_of_forall_exists_isCompact fun ε hε ↦
    (h ε hε).imp fun _ hB ↦ ⟨hB.1, _, hB.2, subset_closure⟩

/-- **Tightness from countably many images.** Let `g k` be countably many maps, almost everywhere
measurable for every measure of a set `S`, such that the points sent by every `g k` into a compact
set `K k` lie in a compact set, whatever the `K k`. If the images of `S` under every `g k` are
tight, then so is `S`. The condition holds for a single proper map, and for the coordinates of a
countable product. -/
theorem isTightMeasureSet_of_forall_map {κ β : Type*} {γ : κ → Type*} [Countable κ]
    [MeasurableSpace β] [TopologicalSpace β] [∀ k, MeasurableSpace (γ k)]
    [∀ k, TopologicalSpace (γ k)] {g : ∀ k, β → γ k} {S : Set (Measure β)}
    (hgm : ∀ k, ∀ P ∈ S, AEMeasurable (g k) P)
    (hg : ∀ K : ∀ k, Set (γ k), (∀ k, IsCompact (K k)) →
      ∃ C, IsCompact C ∧ ⋂ k, g k ⁻¹' K k ⊆ C)
    (hS : ∀ k, IsTightMeasureSet (Measure.map (g k) '' S)) : IsTightMeasureSet S := by
  refine isTightMeasureSet_of_forall_exists_isCompact (ι := κ) fun ε hε ↦ ?_
  choose K hK hKS using fun k ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hS k) (ε k) (hε k)
  refine ⟨fun k ↦ g k ⁻¹' (K k)ᶜ, fun P hP k ↦
    (Measure.le_map_apply (hgm k P hP) _).trans (hKS k _ (mem_image_of_mem _ hP)), ?_⟩
  simpa only [compl_iUnion, preimage_compl, compl_compl] using hg K hK

/-- **Tightness from uniform finite closed-ball covers.** In a complete pseudometric space, a set
`S` of measures is tight if for every radius `r > 0` and tolerance `ε > 0` there is a finite set
`F` whose closed `r`-balls leave mass at most `ε` under every measure in `S`. -/
theorem isTightMeasureSet_of_forall_exists_finset_compl_closedBall_le {β : Type*}
    [MeasurableSpace β] [PseudoMetricSpace β] [CompleteSpace β] {S : Set (Measure β)}
    (h : ∀ r > 0, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ F : Finset β, ∀ μ ∈ S, μ (⋃ x ∈ F, Metric.closedBall x r)ᶜ ≤ ε) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_of_forall_exists_isCompact_closure (ι := ℕ) fun ε hε ↦ ?_
  choose F hF using fun m : ℕ ↦ h (1 / ((m : ℝ) + 1)) (by positivity) (ε m) (hε m)
  refine ⟨fun m ↦ (⋃ x ∈ F m, Metric.closedBall x (1 / ((m : ℝ) + 1)))ᶜ, fun μ hμ m ↦ hF m μ hμ,
    ?_⟩
  rw [compl_iUnion]
  simp only [compl_compl]
  refine (Metric.uniformity_basis_dist_le_inv_nat_succ.totallyBounded_iff.2 fun m _ ↦
    ⟨(F m : Set β), (F m).finite_toSet, (iInter_subset _ m).trans fun y hy ↦ by
      simpa only [mem_iUnion, exists_prop, Finset.mem_coe, mem_ofPred_eq,
        Metric.mem_closedBall] using hy⟩).closure.isCompact_of_isClosed isClosed_closure

/-- A finite Borel measure on a completely pseudometrizable space concentrated on a separable set
`T` (meaning `ρ T = ρ univ`) is tight. -/
theorem _root_.TopologicalSpace.IsSeparable.isTightMeasureSet_singleton {β : Type*}
    [TopologicalSpace β] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {ρ : Measure β} [IsFiniteMeasure ρ] {T : Set β}
    (hT : TopologicalSpace.IsSeparable T) (hρT : ρ T = ρ univ) :
    IsTightMeasureSet {ρ} := by
  have hρcl_eq : ρ (closure T) = ρ univ :=
    le_antisymm (measure_mono (subset_univ _)) (hρT ▸ measure_mono subset_closure)
  have hρcl : ρ (closure T)ᶜ = 0 := by
    rw [measure_compl isClosed_closure.measurableSet (measure_ne_top ρ _), hρcl_eq, tsub_self]
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (closure T) :=
    isClosed_closure.isCompletelyPseudoMetrizableSpace
  have : SecondCountableTopology (closure T) := hT.closure.secondCountableTopology
  let ν : Measure (closure T) := ρ.comap Subtype.val
  have hmap : ν.map Subtype.val = ρ := by
    rw [map_comap_subtypeVal isClosed_closure.measurableSet,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hρcl)]
  refine isTightMeasureSet_singleton_of_innerRegularWRT fun s hs r hr ↦ ?_
  have hreg := innerRegular_isCompact_isClosed_measurableSet_of_finite ν
  rw [← hmap, Measure.map_apply measurable_subtypeVal hs] at hr
  obtain ⟨K, hKs, ⟨hKc, hKcl⟩, hKμ⟩ := hreg (hs.preimage measurable_subtypeVal) r hr
  have hcl : IsClosed ((Subtype.val : closure T → β) '' K) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap K hKcl
  refine ⟨Subtype.val '' K, image_subset_iff.2 hKs, ⟨hKc.image continuous_subtypeVal, hcl⟩, ?_⟩
  rw [← hmap, Measure.map_apply measurable_subtypeVal hcl.measurableSet,
    preimage_image_eq _ Subtype.val_injective]
  exact hKμ

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **A finite set of individually tight measures is tight** in any topological space. -/
theorem isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton {S : Set (Measure α)}
    (hS : S.Finite) (htight : ∀ ν ∈ S, IsTightMeasureSet {ν}) : IsTightMeasureSet S := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
      exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun _ _ ↦
        ⟨∅, isCompact_empty, fun _ h ↦ h.elim⟩
  | @insert ν S _ _ ih =>
      exact (htight ν (mem_insert _ _)).union (ih fun ρ hρ ↦ htight ρ (mem_insert_of_mem _ hρ))

/-- **A finite set of finite measures is tight.** -/
theorem isTightMeasureSet_of_finite {S : Set (Measure α)} (hS : S.Finite)
    (hfin : ∀ ν ∈ S, IsFiniteMeasure ν) : IsTightMeasureSet S :=
  isTightMeasureSet_of_finite_of_isTightMeasureSet_singleton hS fun ν hν ↦
    have := hfin ν hν
    isTightMeasureSet_singleton

/-- **A family of finite measures indexed by a finite type has tight range.** -/
theorem isTightMeasureSet_range_of_finite {ι : Type*} [Finite ι] (μ : ι → Measure α)
    [∀ i, IsFiniteMeasure (μ i)] : IsTightMeasureSet (range μ) :=
  isTightMeasureSet_of_finite (finite_range μ) (by rintro _ ⟨i, rfl⟩; infer_instance)

omit [TopologicalSpace.IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α]
  [BorelSpace α] in
/-- **Tightness is reflected by maps that tend to infinity at infinity**, for instance by closed
embeddings (`Topology.IsClosedEmbedding.tendsto_cocompact`). If `g` is such a map, almost everywhere
measurable for every measure of a set `S`, and the images under `g` of the measures of `S` are
tight, then `S` is tight. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.of_map {β : Type*} [TopologicalSpace β]
    [MeasurableSpace β] {g : α → β} {S : Set (Measure α)}
    (hS : IsTightMeasureSet (Measure.map g '' S)) (hgm : ∀ ν ∈ S, AEMeasurable g ν)
    (hg : Tendsto g (cocompact α) (cocompact β)) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  obtain ⟨K', hK', hsub⟩ := mem_cocompact.1 (hg hK.compl_mem_cocompact)
  exact ⟨K', hK', fun ν hν ↦ (measure_mono hsub).trans <|
    (Measure.le_map_apply (hgm ν hν) Kᶜ).trans (hKS _ (mem_image_of_mem _ hν))⟩

/-- The images of a tight set of measures under a continuous map to an R₁ space are tight. Mathlib's
`MeasureTheory.IsTightMeasureSet.map` is the case of a Hausdorff space. The open sets of the domain
need not be measurable: the image of `P ≠ 0` under a map that is not a.e.-measurable for `P` is by
convention the Dirac mass at a point that does not depend on `P`. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.map_of_r1Space {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {S : Set (Measure X)} (hS : IsTightMeasureSet S) {f : X → Y}
    (hf : Continuous f) : IsTightMeasureSet (Measure.map f '' S) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS ⊢
  intro ε hε
  obtain ⟨K, hK, hKS⟩ := hS ε hε
  cases isEmpty_or_nonempty Y
  · exact ⟨∅, isCompact_empty, by simp [Measure.eq_zero_of_isEmpty]⟩
  let z : Y := Classical.ofNonempty
  have hsub : insert z (f '' K) ⊆ closure (insert z (f '' K)) := subset_closure
  refine ⟨closure (insert z (f '' K)), ((hK.image hf).insert z).closure,
    forall_mem_image.2 fun P hP ↦ ?_⟩
  have hm := (isClosed_closure (s := insert z (f '' K))).measurableSet.compl
  by_cases hfP : AEMeasurable f P
  · rw [Measure.map_apply_of_aemeasurable hfP hm, preimage_compl]
    refine (measure_mono (compl_subset_compl.2 fun x hx ↦ ?_)).trans (hKS P hP)
    exact hsub (mem_insert_of_mem z (mem_image_of_mem f hx))
  · obtain rfl | hP0 := eq_or_ne P 0
    · simp
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hfP hP0, Measure.dirac_apply' _ hm,
        indicator_of_notMem (notMem_compl_iff.2 (hsub (mem_insert z _)))]
      exact zero_le

/-- **Eventually constant families of finite measures are tight.** A family of finite measures
that equals a fixed measure `ν` off finitely many indices has finite range, so it is tight. No
finiteness assumption on `ν` is needed: `ν` lies in the range only if it is one of the `μ i`. -/
theorem isTightMeasureSet_range_of_eventually_eq {ι : Type*} {μ : ι → Measure α}
    [∀ i, IsFiniteMeasure (μ i)] {ν : Measure α} (h : ∀ᶠ i in cofinite, μ i = ν) :
    IsTightMeasureSet (range μ) := by
  refine isTightMeasureSet_of_finite (((eventually_cofinite.1 h).image μ).insert ν |>.subset ?_)
    (by rintro _ ⟨i, rfl⟩; infer_instance)
  rintro _ ⟨i, rfl⟩
  exact (em (μ i = ν)).imp id fun hi ↦ ⟨i, hi, rfl⟩

/-- If a family of Dirac masses is tight, then their atoms lie in one compact set. No separation
or measurability hypothesis is needed. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.exists_isCompact_forall_mem_of_dirac {ι β : Type*}
    [MeasurableSpace β] [TopologicalSpace β] {x : ι → β}
    (h : IsTightMeasureSet (range fun i ↦ Measure.dirac (x i))) :
    ∃ K, IsCompact K ∧ ∀ i, x i ∈ K := by
  obtain ⟨K, hK, hKx⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h 2⁻¹ (by simp)
  refine ⟨K, hK, fun i ↦ by_contra fun hi ↦ ?_⟩
  have := hKx _ (mem_range_self i)
  rw [Measure.dirac_apply_of_mem hi] at this
  exact ENNReal.one_half_lt_one.not_ge this

/-- **Tight families of Dirac masses.** A family of Dirac masses is tight if and only if their
atoms lie in one compact set. -/
theorem isTightMeasureSet_range_dirac_iff {ι β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [R1Space β] [OpensMeasurableSpace β] {x : ι → β} :
    IsTightMeasureSet (range fun i ↦ Measure.dirac (x i)) ↔ ∃ K, IsCompact K ∧ ∀ i, x i ∈ K := by
  refine ⟨fun h ↦ h.exists_isCompact_forall_mem_of_dirac, fun ⟨K, hK, hKx⟩ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦ ⟨closure K, hK.closure, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  simp [Measure.dirac_apply' _ isClosed_closure.measurableSet.compl, subset_closure (hKx i)]

/-- **Tight families of image measures.** A family of image measures `(μ i).map (X i)` is tight if
its subfamily for which `X i` is almost everywhere measurable is. The other image measures are all
equal to one Dirac mass, by the convention for `MeasureTheory.Measure.map`. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.range_map_of_aemeasurable {ι β : Type*}
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} [MeasurableSpace β] [TopologicalSpace β]
    [R0Space β] [OpensMeasurableSpace β] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → β}
    (h : IsTightMeasureSet ((fun i ↦ (μ i).map (X i)) '' {i | AEMeasurable (X i) (μ i)})) :
    IsTightMeasureSet (range fun i ↦ (μ i).map (X i)) := by
  by_cases hX : ∀ i, AEMeasurable (X i) (μ i)
  · simpa [hX] using h
  · obtain ⟨j, hj⟩ := not_forall.1 hX
    have : Nonempty β := Measure.nonempty_of_not_aemeasurable hj
    -- In an R₀ space the closure of a point is compact.
    have hdirac : IsTightMeasureSet {Measure.dirac (Classical.ofNonempty : β)} :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε _ ↦
        ⟨closure {Classical.ofNonempty}, isCompact_closure_singleton, by
          simp [Measure.dirac_apply' _ isClosed_closure.measurableSet.compl,
            subset_closure (mem_singleton _)]⟩
    refine (h.union hdirac).subset (range_subset_iff.2 fun i ↦ ?_)
    by_cases hi : AEMeasurable (X i) (μ i)
    · exact .inl (mem_image_of_mem _ hi)
    · have hμ : μ i ≠ 0 := fun h0 ↦ hi (h0 ▸ aemeasurable_zero_measure)
      exact .inr (Measure.map_of_not_aemeasurable_of_ne_zero hi hμ)

/-- The Dirac masses at the terms of a convergent sequence form a tight set of measures. -/
theorem _root_.Filter.Tendsto.isTightMeasureSet_range_dirac {β : Type*} [MeasurableSpace β]
    [TopologicalSpace β] [R1Space β] [OpensMeasurableSpace β] {x : ℕ → β} {y : β}
    (h : Tendsto x atTop (𝓝 y)) : IsTightMeasureSet (range fun n ↦ Measure.dirac (x n)) :=
  isTightMeasureSet_range_dirac_iff.2 ⟨_, h.isCompact_insert_range,
    fun n ↦ mem_insert_of_mem _ (mem_range_self n)⟩

/-- The Dirac masses at infinitely many points with mutual distances bounded below by a positive
constant do not form a tight set of measures. -/
theorem not_isTightMeasureSet_range_dirac_of_pairwise_le_dist {ι β : Type*} [MeasurableSpace β]
    [PseudoMetricSpace β] [Infinite ι] {x : ι → β} {ε : ℝ} (hε : 0 < ε)
    (hx : Pairwise fun i j ↦ ε ≤ dist (x i) (x j)) :
    ¬IsTightMeasureSet (range fun i ↦ Measure.dirac (x i)) := by
  intro h
  obtain ⟨K, hK, hKx⟩ := h.exists_isCompact_forall_mem_of_dirac
  -- With the discrete topology on `ι`, the map `x` into the metric quotient of the space is a
  -- closed embedding, hence proper.
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hfin := (Metric.isClosedEmbedding_of_pairwise_le_dist (f := SeparationQuotient.mk ∘ x) hε
    (by simpa only [Function.comp_apply, SeparationQuotient.dist_mk] using hx)).isCompact_preimage
    (hK.image SeparationQuotient.continuous_mk)
  rw [eq_univ_of_forall (s := SeparationQuotient.mk ∘ x ⁻¹' _) fun i ↦ mem_image_of_mem _ (hKx i),
    isCompact_iff_finite] at hfin
  exact infinite_univ hfin

/-- **Random elements with tight laws almost surely have a cluster point.** Let the laws of the
random elements `Z i` be tight, and let `l` be a nontrivial countably generated filter on the index
set. Then for almost every `ω` the family `Z i ω` has a cluster point along `l`. -/
theorem _root_.MeasureTheory.IsTightMeasureSet.ae_exists_mapClusterPt {ι Ω β : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace β] [TopologicalSpace β]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {Z : ι → Ω → β}
    (h : IsTightMeasureSet (range fun i ↦ μ.map (Z i))) (hZ : ∀ i, AEMeasurable (Z i) μ) :
    ∀ᵐ ω ∂μ, ∃ x, MapClusterPt x l fun i ↦ Z i ω := by
  rw [ae_iff]
  by_contra hne
  obtain ⟨η, hη, hlt⟩ := exists_between (pos_iff_ne_zero.2 hne)
  obtain ⟨K, hK, hKη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h η hη
  -- Without a cluster point, the family eventually leaves the compact set `K`.
  have hev (ω) (hω : ¬∃ x, MapClusterPt x l fun i ↦ Z i ω) : ∀ᶠ i in l, Z i ω ∈ Kᶜ := by
    by_contra hfr
    obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt_of_frequently
      ((not_eventually.1 hfr).mono fun i hi ↦ not_not.1 hi)
    exact hω ⟨x, hx⟩
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  obtain ⟨N, hN⟩ := exists_lt_measure_inter_setOf_forall_ge
    (G := fun n ↦ {ω | (¬∃ x, MapClusterPt x l fun i ↦ Z i ω) → Z (u n) ω ∈ Kᶜ})
    (.of_forall fun ω ↦ eventually_imp_distrib_left.2 fun hω ↦ hu.eventually (hev ω hω)) hlt
  have hsub : {ω | ¬∃ x, MapClusterPt x l fun i ↦ Z i ω} ∩ {ω | ∀ n ≥ N,
      (¬∃ x, MapClusterPt x l fun i ↦ Z i ω) → Z (u n) ω ∈ Kᶜ} ⊆ Z (u N) ⁻¹' Kᶜ :=
    fun ω hω ↦ hω.2 N le_rfl hω.1
  exact (hN.trans_le <| (measure_mono hsub).trans <|
    (Measure.le_map_apply (hZ (u N)) Kᶜ).trans (hKη _ (mem_range_self (u N)))).false

end TauCeti

end
