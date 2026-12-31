/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Borel measurability and proper pushforwards

For an inducing map `f : α → β` between Borel spaces, the Borel σ-algebra of `α` is the
pullback of the Borel σ-algebra of `β` along `f`. Hence a map `g` into `α` is measurable exactly
when `f ∘ g` is, and likewise for almost everywhere measurability. Unlike
`MeasurableEmbedding.measurable_comp_iff`, this needs no measurability of the range of `f`: a
topological embedding with non-measurable range still detects measurability of maps into its
domain. If only the open sets of `β` are measurable, a measurable inducing map `f` makes the open
sets of `α` measurable.

The units of a topological group with zero with continuous inversion embed into it, so the
measurable structure that Mathlib puts on them, pulled back along `Units.val`, is their Borel
structure. For any measurable structure with measurable singletons on a group with zero,
`Units.val` is a measurable embedding, since its range is the complement of `0`.

Pushforward along a proper map preserves finiteness on compact sets. In particular,
proper embeddings and translations can transport locally finite measures.

An open partial homeomorphism maps measurable subsets of its source to measurable sets. Hence a
local homeomorphism out of a Lindelöf space maps measurable sets to measurable sets: the image is a
countable union of images under open partial homeomorphisms. If it is surjective, a map
out of its codomain is therefore measurable exactly when its composite with it is, and it has
a measurable section, given over the target of each of countably many charts by the inverse chart.

In a monoid with zero whose units form an open subspace with continuous inversion (`IsOpenUnits`),
`Ring.inverse` is Borel measurable, being continuous on the open set of units and zero outside.

σ-compact sets in Hausdorff spaces are measurable. In particular, the saturation
`{g • s p | g ∈ G, p ∈ U}` of a map continuous on an open subset of a locally compact
second-countable space, under a continuous action of a σ-compact space `G`, is measurable.

## Main results

* `IsSigmaCompact.measurableSet`
* `ContinuousOn.measurable_indicator`
* `ContinuousOn.measurableSet_preimage_inter`
* `ContinuousOn.measurableSet_sep_lt`
* `ContinuousOn.measurableSet_setOf_mem_and_comp_mem`
* `IsOpen.measurableSet_setOf_smul`
* `Topology.IsInducing.comap_borel`
* `Topology.IsInducing.opensMeasurableSpace`
* `Topology.IsInducing.measurable_comp_iff`
* `Topology.IsInducing.aemeasurable_comp_iff`
* `Units.borelSpace₀`
* `Units.measurableEmbedding_val₀`
* `OpenPartialHomeomorph.measurableSet_image_of_subset_source`
* `IsLocalHomeomorph.measurableSet_image`
* `IsLocalHomeomorph.measurable_comp_iff`
* `MulAction.measurableSet_orbit` and `AddAction.measurableSet_orbit` show that an orbit
  parametrized continuously by a σ-compact space is measurable in a Hausdorff space with
  measurable open sets. No action laws are required.
* `ContinuousVAdd.measurableVAdd₂`: a jointly continuous additive action is jointly measurable if
  the acting type or the space is second countable.
* `IsLocalHomeomorph.exists_measurable_rightInverse`
* `IsOpenUnits.measurable_ringInverse`
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_of_isProperMap`
-/

public section

open MeasureTheory Topology

/-- A jointly continuous additive action is jointly measurable if the acting type or the space is
second countable. This is the additive form of `ContinuousSMul.measurableSMul₂`. -/
instance (priority := 100) ContinuousVAdd.measurableVAdd₂ {M α : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [TopologicalSpace α]
    [SecondCountableTopologyEither M α] [MeasurableSpace α] [BorelSpace α] [VAdd M α]
    [ContinuousVAdd M α] : MeasurableVAdd₂ M α :=
  ⟨continuous_vadd.measurable⟩

attribute [to_additive existing ContinuousVAdd.measurableVAdd₂] ContinuousSMul.measurableSMul₂

/-- Every σ-compact set in a Hausdorff space with measurable open sets is measurable. -/
theorem IsSigmaCompact.measurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  obtain ⟨K, hK, hk⟩ := hs
  rw [← hk]
  exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet

/-- A function that is continuous on a measurable set, extended by zero, is measurable. -/
theorem ContinuousOn.measurable_indicator {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {f : X → Y} {s : Set X} (hf : ContinuousOn f s) (hs : MeasurableSet s) :
    Measurable (s.indicator f) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const hs

/-- The preimage of a measurable set under a map continuous on a measurable carrier is
measurable after intersecting with that carrier. -/
theorem ContinuousOn.measurableSet_preimage_inter {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} {s : Set X} {A : Set Y} (hc : ContinuousOn f s)
    (hs : MeasurableSet s) (hA : MeasurableSet A) : MeasurableSet (f ⁻¹' A ∩ s) := by
  rw [Set.inter_comm, ← Subtype.image_preimage_coe]
  apply (MeasurableEmbedding.subtypeVal hs).measurableSet_image.mpr
  rw [← Set.preimage_comp, ← Set.domRestrict_eq]
  exact hc.domRestrict.measurable hA

/-- The part `{x ∈ U | f x < t}` of a measurable set `U` is measurable when `f` is continuous on
`U`. No measurable structure on the codomain is needed. -/
theorem ContinuousOn.measurableSet_sep_lt {X α : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace α] [LinearOrder α] [ClosedIciTopology α] {U : Set X}
    {f : X → α} (hf : ContinuousOn f U) (hU : MeasurableSet U) (t : α) :
    MeasurableSet {x ∈ U | f x < t} := by
  obtain ⟨V, hV, h⟩ := continuousOn_iff'.1 hf _ (isOpen_Iio (a := t))
  have : {x ∈ U | f x < t} = V ∩ U := by rw [← h, Set.inter_comm]; rfl
  exact this ▸ hV.measurableSet.inter hU

/-- For a map `s` continuous on a measurable set `U` and a measurable map `K`, the points `p` with
`K p ∈ U` and `s (K p)` in a measurable set `D` form a measurable set. -/
theorem ContinuousOn.measurableSet_setOf_mem_and_comp_mem {X Y Z : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {s : Y → Z} {U : Set Y} {D : Set Z} {K : X → Y}
    (hs : ContinuousOn s U) (hU : MeasurableSet U) (hD : MeasurableSet D) (hK : Measurable K) :
    MeasurableSet {p | K p ∈ U ∧ s (K p) ∈ D} := by
  convert hK (hs.measurableSet_preimage_inter hU hD) using 1
  ext
  simp [and_comm]

/-- **The saturation of a continuous partial map under a σ-compact group is measurable.** For a
map `s` continuous on an open subset `U` of a locally compact second-countable space, and a
continuous action of a σ-compact space `G` on a Hausdorff space, the saturation
`{g • s p | g ∈ G, p ∈ U}` is σ-compact, hence measurable. -/
theorem IsOpen.measurableSet_setOf_smul {G M P : Type*} [TopologicalSpace G] [SigmaCompactSpace G]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] [SMul G M]
    [ContinuousSMul G M] [TopologicalSpace P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {U : Set P} {s : P → M} (hU : IsOpen U) (hs : ContinuousOn s U) :
    MeasurableSet {x | ∃ g : G, ∃ p ∈ U, g • s p = x} := by
  -- An open subset of a locally compact second-countable space is σ-compact, and so is its
  -- product with `G`; the saturation is the image of that product under a continuous map.
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hc : Continuous fun w : G × U ↦ w.1 • s w.2 :=
    continuous_fst.smul (hs.domRestrict.comp continuous_snd)
  convert (isSigmaCompact_univ.image hc).measurableSet using 1
  ext x
  simp [eq_comm]

/-- The Borel σ-algebra of the domain of an inducing map is the pullback of the Borel σ-algebra
of its codomain. -/
theorem Topology.IsInducing.comap_borel {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : IsInducing f) : (borel β).comap f = borel α := by
  rw [← borel_comap, hf.eq_induced]

/-- If the open sets of `β` are measurable and `f : α → β` is a measurable inducing map, then the
open sets of `α` are measurable: they are the preimages under `f` of the open sets of `β`. -/
theorem Topology.IsInducing.opensMeasurableSpace {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {f : α → β} (hf : IsInducing f) (hfm : Measurable f) : OpensMeasurableSpace α :=
  ⟨hf.comap_borel ▸ (MeasurableSpace.comap_mono OpensMeasurableSpace.borel_le).trans hfm.comap_le⟩

/-- For an inducing map `f` between Borel spaces, a map `g` into the domain of `f` is measurable
exactly when `f ∘ g` is. -/
theorem Topology.IsInducing.measurable_comp_iff {α β γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [MeasurableSpace γ] {f : α → β} (hf : IsInducing f) {g : γ → α} :
    Measurable (f ∘ g) ↔ Measurable g := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le, ← MeasurableSpace.comap_comp,
    BorelSpace.measurable_eq (X := α), BorelSpace.measurable_eq (X := β), hf.comap_borel]

/-- For an inducing map `f` between Borel spaces, a map `g` into the domain of `f` is almost
everywhere measurable exactly when `f ∘ g` is. The range of `f` need not be measurable. -/
theorem Topology.IsInducing.aemeasurable_comp_iff {α β γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    [MeasurableSpace γ] {μ : Measure γ} {f : α → β} (hf : IsInducing f) {g : γ → α} :
    AEMeasurable (f ∘ g) μ ↔ AEMeasurable g μ := by
  refine TauCeti.aemeasurable_comp_iff_of_eq_comap ?_
  rw [BorelSpace.measurable_eq (X := α), BorelSpace.measurable_eq (X := β), hf.comap_borel]

/-- The measurable structure on the units of a topological group with zero with continuous
inversion, pulled back along `Units.val`, is the Borel structure: `Units.val` is a topological
embedding (`Units.isEmbedding_val₀`). -/
instance Units.borelSpace₀ {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousInv₀ G₀] [MeasurableSpace G₀] [BorelSpace G₀] : BorelSpace G₀ˣ :=
  ⟨by rw [← Units.isEmbedding_val₀.isInducing.comap_borel, ← BorelSpace.measurable_eq]; rfl⟩

/-- The inclusion `Units.val : G₀ˣ → G₀` of the units of a group with zero is a measurable
embedding, for the measurable structure on `G₀ˣ` pulled back along it: its range is the
complement of `0`. -/
theorem Units.measurableEmbedding_val₀ {G₀ : Type*} [GroupWithZero G₀] [MeasurableSpace G₀]
    [MeasurableSingletonClass G₀] : MeasurableEmbedding (Units.val : G₀ˣ → G₀) where
  injective := Units.val_injective
  measurable := Measurable.of_comap_le le_rfl
  measurableSet_image' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.image_preimage_eq_inter_range, Units.range_val_eq_compl_zero]
    exact ht.inter (measurableSet_singleton 0).compl

/-- An open partial homeomorphism maps measurable subsets of its source to measurable sets. -/
theorem OpenPartialHomeomorph.measurableSet_image_of_subset_source {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] (e : OpenPartialHomeomorph α β) {s : Set α}
    (hs : MeasurableSet s) (hse : s ⊆ e.source) : MeasurableSet (e '' s) :=
  e.isOpenEmbedding_restrict.measurableEmbedding.measurableSet_image_of_domRestrict hs hse

/-- A local homeomorphism out of a Lindelöf space maps measurable sets to measurable sets. -/
theorem IsLocalHomeomorph.measurableSet_image {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [LindelofSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] {f : α → β} (hf : IsLocalHomeomorph f) {s : Set α}
    (hs : MeasurableSet s) : MeasurableSet (f '' s) := by
  choose e he hfe using hf
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x ↦ (e x).source)
    fun x ↦ (e x).open_source.mem_nhds (he x)
  rw [← Set.inter_univ s, ← hcover, Set.inter_iUnion₂, Set.image_iUnion₂]
  refine .biUnion ht fun x _ ↦ ?_
  rw [hfe x]
  exact (e x).measurableSet_image_of_subset_source (hs.inter (e x).open_source.measurableSet)
    Set.inter_subset_right

/-- For a surjective local homeomorphism `f` out of a Lindelöf space, a map `g` out of the
codomain of `f` is measurable exactly when `g ∘ f` is. -/
theorem IsLocalHomeomorph.measurable_comp_iff {α β γ : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [LindelofSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [MeasurableSpace γ] {f : α → β}
    (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f) {g : β → γ} :
    Measurable (g ∘ f) ↔ Measurable g := by
  refine ⟨fun hg s hs ↦ ?_, fun hg ↦ hg.comp hf.continuous.measurable⟩
  rw [← hsurj.image_preimage (g ⁻¹' s)]
  exact hf.measurableSet_image (hg hs)

/-- A surjective local homeomorphism out of a Lindelöf space has a measurable section: a
measurable map `s` with `f (s y) = y` for every `y`. -/
theorem IsLocalHomeomorph.exists_measurable_rightInverse {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [LindelofSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] {f : α → β} (hf : IsLocalHomeomorph f)
    (hsurj : Function.Surjective f) :
    ∃ s : β → α, Measurable s ∧ Function.RightInverse s f := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ =>
    have : IsEmpty β := ⟨fun y ↦ isEmptyElim (hsurj y).choose⟩
    exact ⟨isEmptyElim, measurable_of_subsingleton_codomain _, isEmptyElim⟩
  | inr hα =>
    obtain ⟨x₀⟩ := hα
    choose e he hfe using hf
    -- Countably many chart sources `(e (c n)).source` cover `α`, so their targets cover `β`.
    obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun x ↦ (e x).source)
      fun x ↦ (e x).open_source.mem_nhds (he x)
    obtain ⟨c, rfl⟩ : ∃ c : ℕ → α, t = Set.range c := by
      obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (hcover.ge (Set.mem_univ x₀))
      exact ht.exists_eq_range ⟨x, hx⟩
    have hmem (y : β) : ∃ n, y ∈ (e (c n)).target := by
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨n, hn⟩ : ∃ n, x ∈ (e (c n)).source := by
        simpa using hcover.ge (Set.mem_univ x)
      exact ⟨n, hfe (c n) ▸ (e (c n)).map_source hn⟩
    -- Over the target of the first chart containing `y`, take the inverse of that chart.
    refine ⟨fun y ↦ (e (c (Nat.find (hmem y)))).target.piecewise (e (c (Nat.find (hmem y)))).symm
      (fun _ ↦ x₀) y, ?_, fun y ↦ ?_⟩
    · exact Measurable.find (fun n ↦ (e (c n)).continuousOn_symm.measurable_piecewise
        continuousOn_const (e (c n)).open_target.measurableSet)
        (fun n ↦ (e (c n)).open_target.measurableSet) hmem
    · have hy := Nat.find_spec (hmem y)
      simp only [Set.piecewise_eq_of_mem _ _ _ hy]
      rw [hfe (c (Nat.find (hmem y)))]
      exact (e _).right_inv hy

/-- In a monoid with zero whose units are open with continuous inversion, `Ring.inverse` is
Borel measurable. -/
theorem IsOpenUnits.measurable_ringInverse {R : Type*} [MonoidWithZero R]
    [TopologicalSpace R] [IsOpenUnits R] [MeasurableSpace R] [BorelSpace R] :
    Measurable (Ring.inverse : R → R) := by
  classical
  have hcont : ContinuousOn (Ring.inverse : R → R) {x : R | IsUnit x} :=
    fun _ ⟨u, hu⟩ => hu ▸ (IsOpenUnits.continuousAt_ringInverse u).continuousWithinAt
  have hpiece : ({x : R | IsUnit x}).piecewise (Ring.inverse : R → R) (fun _ ↦ 0) = Ring.inverse :=
    funext fun x => by by_cases hx : IsUnit x <;> simp [Set.piecewise, hx, Ring.inverse_non_unit]
  exact hpiece ▸ hcont.measurable_piecewise continuousOn_const
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.measurableSet

namespace MeasureTheory.Measure

/-- Finiteness on compact sets of a continuous almost everywhere measurable pushforward
implies finiteness on compact sets of the original measure. -/
theorem isFiniteMeasureOnCompacts_of_map {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Continuous f) (hfm : AEMeasurable f μ)
    [IsFiniteMeasureOnCompacts (μ.map f)] : IsFiniteMeasureOnCompacts μ where
  lt_top_of_isCompact K hK :=
    (measure_mono (Set.subset_preimage_image _ K)).trans_lt
      ((le_map_apply hfm _).trans_lt (hK.image hf).measure_lt_top)

/-- A proper continuous pushforward preserves finiteness on compact sets. -/
theorem isFiniteMeasureOnCompacts_map_of_isProperMap {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [T2Space Y]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {f : X → Y} (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (μ.map f) where
  lt_top_of_isCompact K hK := by
    by_cases hfm : AEMeasurable f μ
    · rw [Measure.map_apply_of_aemeasurable hfm hK.measurableSet]
      exact (hf.isCompact_preimage hK).measure_lt_top
    · by_cases hμ : μ = 0
      · simp [hμ]
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero hfm hμ]
        exact @measure_lt_top _ _ _ isFiniteMeasure_dirac _

end MeasureTheory.Measure

/-- The orbit of a point in a Hausdorff space with measurable open sets is measurable
if its orbit map from a σ-compact space of scalars is continuous. -/
@[to_additive
/-- The additive orbit of a point in a Hausdorff space with measurable open sets is measurable
if its orbit map from a σ-compact space is continuous. -/]
theorem MulAction.measurableSet_orbit (G : Type*) {X : Type*} [TopologicalSpace G]
    [SigmaCompactSpace G] [SMul G X] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (y : X)
    (hy : Continuous fun g : G ↦ g • y) : MeasurableSet (MulAction.orbit G y) :=
  hy.isSigmaCompact_orbit.measurableSet
