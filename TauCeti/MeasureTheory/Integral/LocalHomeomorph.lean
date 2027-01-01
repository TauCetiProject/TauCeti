/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Covering.DisjointCover
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.InfiniteSum.Extend
import TauCeti.Topology.Maps.IsOpenMap

/-!
# Integration along the fibres of a local homeomorphism

Let `f : X → Y` be a local homeomorphism out of a Lindelöf space, and let `μ` and `ν` be Borel
measures on `X` and `Y` that `f` matches locally: every point of `X` has a neighbourhood `U` such
that `μ s = ν (f '' s)` for all measurable `s ⊆ U`. Then

`∫⁻ x, g x ∂μ = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ν`

for every measurable `g : X → [0, ∞]`
(`IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`). The map `f` need not be injective, proper
or surjective, and its fibres, which are countable, may be infinite. Near each point `f` is
injective, and the formula is the change of variables along a measurable embedding. The local
formulas glue by `MeasureTheory.tsum_fiber_comparison_of_forall_mem_exists_isOpen`.

## Main results

* `IsLocalHomeomorph.lintegral_map`: integration against the pushforward of
  any measure along a local homeomorphism, without a measurability assumption on the weight.
* `IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber`: the integral of `g` is the integral of its
  fibre sums.
* `MeasurableEmbedding.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict`: the same over a
  measurable set on which `f` restricts to a measurable embedding matching the measures.
* `IsLocalHomeomorph.measurable_tsum_fiber`: the fibre sums of a measurable function along a local
  homeomorphism are measurable.
* `IsLocalHomeomorph.exists_disjoint_cover_measurableEmbedding`: a countable disjoint cover by Borel
  sets on which a local homeomorphism restricts to measurable embeddings.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

/-- A Lindelöf space is a countable disjoint union of Borel sets on which a given local
homeomorphism restricts to a measurable embedding. -/
theorem IsLocalHomeomorph.exists_disjoint_cover_measurableEmbedding {X Y : Type*}
    [TopologicalSpace X] [LindelofSpace X] [TopologicalSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    ∃ W : ℕ → Set X, (∀ n, MeasurableSet (W n)) ∧ Pairwise (Disjoint on W) ∧ ⋃ n, W n = univ ∧
      ∀ n, MeasurableEmbedding ((W n).domRestrict f) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ ↦ ∅, fun _ ↦ .empty, fun _ _ _ ↦ disjoint_bot_left, Subsingleton.elim _ _,
      fun _ ↦ ⟨injective_of_subsingleton _, measurable_of_empty _, fun {s} _ ↦ ?_⟩⟩
    rw [Subsingleton.elim s ∅, image_empty]
    exact .empty
  choose U hU hmem hinj using hf.isLocallyInjective
  obtain ⟨W, hW, hd, hcov, hsub⟩ := TauCeti.exists_disjoint_measurableSet_cover_of_mem_nhds
    univ_nonempty isLindelof_univ U (fun x _ ↦ (hU x).mem_nhds (hmem x))
    (fun x _ ↦ (hU x).measurableSet)
  refine ⟨W, hW, hd, univ_subset_iff.1 hcov, fun n ↦ ?_⟩
  obtain ⟨x, _, hx⟩ := hsub n
  have he := hf.isOpenMap.isOpenEmbedding_domRestrict hf.continuous.continuousOn (hU x) (hinj x)
  exact he.measurableEmbedding.comp ((hW n).measurableEmbedding_inclusion hx)

/-- Change of variables for a local homeomorphism from a Lindelöf Borel space. The nonnegative
integrand `f` need not be measurable. -/
theorem IsLocalHomeomorph.lintegral_map {α β : Type*} [TopologicalSpace α]
    [LindelofSpace α] [TopologicalSpace β] [MeasurableSpace α] [BorelSpace α]
    [MeasurableSpace β] [BorelSpace β] {q : α → β} (hq : IsLocalHomeomorph q)
    (μ : Measure α) (f : β → ℝ≥0∞) :
    ∫⁻ y, f y ∂μ.map q = ∫⁻ x, f (q x) ∂μ := by
  obtain ⟨W, hw, hd, hcov, hlocal⟩ := hq.exists_disjoint_cover_measurableEmbedding
  have hsum : Measure.sum (fun n ↦ μ.restrict (W n)) = μ := by
    rw [← Measure.restrict_iUnion hd hw, hcov, Measure.restrict_univ]
  conv_lhs => rw [← hsum, Measure.map_sum hq.continuous.measurable.aemeasurable,
    lintegral_sum_measure]
  conv_rhs => rw [← hsum, lintegral_sum_measure]
  congr 1
  funext n
  exact lintegral_map_of_measurableEmbedding_domRestrict (ae_restrict_mem (hw n)) (hlocal n) f

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Change of variables on one sheet.** If `f` restricts to a measurable embedding of the
measurable set `D`, on whose measurable subsets `μ s = ν (f '' s)`, then the integral of `g` over
`D` is the integral of the sums of `g` over the fibres of `f` in `D`. -/
theorem MeasurableEmbedding.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict {f : X → Y}
    {D : Set X} (hf : MeasurableEmbedding (D.domRestrict f)) (hD : MeasurableSet D)
    {μ : Measure X} {ν : Measure Y} (h : ∀ s ⊆ D, MeasurableSet s → μ s = ν (f '' s))
    (g : X → ℝ≥0∞) :
    ∫⁻ x in D, g x ∂μ = ∫⁻ y, ∑' x : ↥(D ∩ f ⁻¹' {y}), g x ∂ν := by
  -- The measures `μ` and `ν` pull back to the same measure on `D`.
  have hcomap : μ.comap (Subtype.val : D → X) = ν.comap (D.domRestrict f) := by
    ext s hs
    rw [(MeasurableEmbedding.subtypeVal hD).comap_apply, hf.comap_apply,
      h _ (Subtype.coe_image_subset D s) ((MeasurableEmbedding.subtypeVal hD).measurableSet_image.2
        hs), image_image, domRestrict_eq, image_comp, image_image]
  -- The fibre sum over `D` is `g` read on `f '' D` and extended by `0`.
  rw [funext ((injOn_iff_injective.2 hf.injective).tsum_fiber_eq_extend g),
    ← lintegral_subtype_comap hD, hcomap,
    ← setLIntegral_eq_of_support_subset (s := range (D.domRestrict f)) (fun y hy ↦ ?_),
    ← hf.map_comap, hf.lintegral_map]
  · exact lintegral_congr fun x ↦ (hf.injective.extend_apply (fun x : D ↦ g x) 0 x).symm
  · by_contra hy'
    exact hy (extend_apply' _ _ _ hy')

/-- **Integration along the fibres of a local homeomorphism.** Let `f : X → Y` be a local
homeomorphism out of a Lindelöf space, and let `μ` and `ν` be measures such that every point of `X`
has a neighbourhood `U` with `μ s = ν (f '' s)` for all measurable `s ⊆ U`. Then the integral of a
measurable function `g : X → [0, ∞]` is the integral over `Y` of its sums over the fibres of `f`. -/
theorem IsLocalHomeomorph.lintegral_eq_lintegral_tsum_fiber [TopologicalSpace X] [BorelSpace X]
    [LindelofSpace X] [TopologicalSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {μ : Measure X} {ν : Measure Y}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ s ⊆ U, MeasurableSet s → μ s = ν (f '' s)) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∫⁻ y, ∑' x : f ⁻¹' {y}, g x ∂ν := by
  have key := tsum_fiber_comparison_of_forall_mem_exists_isOpen (μ := μ) (ν := ν) (s := univ)
    (f := f) (w := g) (J := g) (k := 1) .univ isLindelof_univ fun x _ ↦ ?_
  · have huniv (y : Y) : ∑' x : ↥(univ ∩ f ⁻¹' {y}), g x = ∑' x : f ⁻¹' {y}, g x := by
      rw [univ_inter]
    simp only [one_mul, huniv, setLIntegral_univ] at key
    exact le_antisymm key.2.2 key.2.1
  -- Near `x` the map `f` is injective and matches the measures.
  obtain ⟨U, hU, hUs⟩ := h x
  obtain ⟨e, hxe, rfl⟩ := hf x
  have hP : IsOpen (e.source ∩ interior U) := e.open_source.inter isOpen_interior
  refine ⟨_, hP, ⟨hxe, mem_interior_iff_mem_nhds.2 hU⟩, fun D hDP hD ↦ ?_⟩
  have hemb : MeasurableEmbedding (D.domRestrict e) :=
    e.isOpenEmbedding_restrict.measurableEmbedding.comp
      (hD.measurableEmbedding_inclusion (hDP.trans inter_subset_left))
  have heq := hemb.setLIntegral_eq_lintegral_tsum_fiber_of_domRestrict hD (μ := μ) (ν := ν)
    (fun s hs ↦ hUs s (hs.trans (hDP.trans (inter_subset_right.trans interior_subset)))) g
  rw [univ_inter, one_mul, one_mul]
  exact ⟨(hemb.measurable_tsum_fiber_of_domRestrict hg).aemeasurable, heq.ge, heq.le⟩

/-- The sums of a measurable function `g : X → [0, ∞]` over the fibres of a local homeomorphism out
of a Lindelöf space form a measurable function. -/
theorem IsLocalHomeomorph.measurable_tsum_fiber [TopologicalSpace X] [BorelSpace X]
    [LindelofSpace X] [TopologicalSpace Y] [BorelSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f)
    {g : X → ℝ≥0∞} (hg : Measurable g) : Measurable fun y ↦ ∑' x : f ⁻¹' {y}, g x := by
  obtain ⟨W, -, hd, hcov, he⟩ := hf.exists_disjoint_cover_measurableEmbedding
  have hsum (y : Y) : ∑' x : f ⁻¹' {y}, g x = ∑' n, ∑' x : ↥(W n ∩ f ⁻¹' {y}), g x := by
    rw [← tsum_fiber_iUnion f g W hd y, hcov, univ_inter]
  simp only [hsum]
  exact .tsum fun n ↦ (he n).measurable_tsum_fiber_of_domRestrict hg
