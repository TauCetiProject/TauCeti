/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Locally null images

This file provides local-to-global criteria for sets to have measure zero: for the image of a set,
and for the failure of a property outside a closed set of a second-countable locally compact space,
which is null as soon as it is null on every compact set disjoint from the closed set. It also pulls
almost-everywhere properties back along a map whose left inverse sends null sets to null sets.

## Main results

* `TauCeti.measure_image_null_of_locally_null`: an image is null as soon as it is locally null.
* `TauCeti.ae_notMem_imp_of_forall_isCompact`: a property holding almost everywhere on every compact
  set disjoint from a closed set `s` holds almost everywhere outside `s`.
* `MeasureTheory.ae_comp_of_leftInvOn_of_image_null`: almost-everywhere properties pull back along
  a map whose left inverse sends null sets to null sets.
* `MeasureTheory.ae_mem_essentialLifts_of_isLindelof` proves that almost every fiber
  consists of essential lifts. It adapts the support argument in Mathlib's
  `MeasureTheory.Measure.support_mem_ae_of_isLindelof` to images of neighborhoods.

For the projected support argument, see G. A. Margulis and G. M. Tomanov,
*Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
Invent. Math. 116 (1994), §3.
-/

public section

open MeasureTheory Set

open scoped Topology

namespace TauCeti

variable {E F G : Type*} [TopologicalSpace E]
  [FunLike G (Set F) ENNReal] [OuterMeasureClass G F] {ν : G} {f : E → F} {s : Set E}

/-- If `s` is Lindelöf and every point of `s` has a neighbourhood within `s` whose image under
`f` is null, then the image of `s` is null. A countable subcover, available because `s` is
Lindelöf (for instance, any set in a hereditarily Lindelöf or second-countable space, via
`HereditarilyLindelofSpace.isLindelof`), reduces the global statement to the local ones; this is
the image version of `MeasureTheory.measure_null_of_locally_null`. -/
theorem measure_image_null_of_locally_null (hs : IsLindelof s)
    (h : ∀ x ∈ s, ∃ u ∈ 𝓝[s] x, ν (f '' u) = 0) : ν (f '' s) = 0 := by
  choose! u hu hu₀ using h
  choose! v hv hvu using fun x hx ↦ mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hu x hx)
  obtain ⟨t, htc, hts, hst⟩ := hs.elim_nhds_subcover v hv
  refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun x hx ↦ hu₀ x (hts x hx))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hst hy)
  exact mem_iUnion₂.2 ⟨x, hx, mem_image_of_mem f (hvu x (hts x hx) ⟨hyx, hy⟩)⟩

/-- **Almost everywhere outside a closed set, from compact pieces.** In a second-countable locally
compact space, a property that holds almost everywhere on every compact set disjoint from a closed
set `s` holds almost everywhere outside `s`. Each point outside `s` has a compact neighbourhood
disjoint from `s`, and countably many of these neighbourhoods cover the complement of `s`. -/
theorem ae_notMem_imp_of_forall_isCompact {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : IsClosed s)
    {p : X → Prop} (h : ∀ K, IsCompact K → Disjoint K s → ∀ᵐ x ∂μ.restrict K, p x) :
    ∀ᵐ x ∂μ, x ∉ s → p x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset hs.isOpen_compl (not_imp.1 hx).1
  have hK₀ : μ ({y | ¬p y} ∩ K) = 0 := nonpos_iff_eq_zero.1 <| (Measure.le_restrict_apply _ _).trans
    (ae_iff.1 (h K hK (subset_compl_iff_disjoint_right.1 hKs))).le
  refine ⟨_ ∩ K, inter_mem_nhdsWithin _ (mem_interior_iff_mem_nhds.1 hxK), ?_⟩
  refine measure_mono_null (fun y hy ↦ ?_) hK₀
  exact ⟨fun hp ↦ hy.1 fun _ ↦ hp, hy.2⟩

end TauCeti

namespace MeasureTheory

/-- **Almost-everywhere properties pull back along a left inverse preserving null sets.** If `f`
maps `s` into `t` and `g` is a left inverse of `f` on `s` sending `ν`-null subsets of `t` to
`μ`-null sets, then a property holding at `ν`-almost every point of `t` holds at `f x` for
`μ`-almost every `x ∈ s`. -/
theorem ae_comp_of_leftInvOn_of_image_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    {P : Y → Prop} (hg : ∀ N ⊆ t, ν N = 0 → μ (g '' N) = 0) (hmaps : MapsTo f s t)
    (hinv : LeftInvOn g f s) (h : ∀ᵐ y ∂ν, y ∈ t → P y) : ∀ᵐ x ∂μ, x ∈ s → P (f x) := by
  rw [ae_iff] at h ⊢
  refine measure_mono_null ?_ (hg _ inter_subset_left (measure_mono_null inter_subset_right h))
  intro x hx
  simp only [mem_ofPred_eq, not_imp] at hx
  exact ⟨f x, ⟨hmaps hx.1, fun h ↦ hx.2 (h (hmaps hx.1))⟩, hinv hx.1⟩

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace X]
  (π : G → X) (ν : Measure X) (M : Set G)

/-- Points of the set where each relative neighborhood has an image of positive measure. -/
def essentialLifts : Set G :=
  {a ∈ M | ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0}

/-- Test membership in the projected support by neighborhoods in the ambient space. -/
theorem mem_essentialLifts_iff {a : G} :
    a ∈ essentialLifts π ν M ↔ a ∈ M ∧ ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0 :=
  (Iff.rfl)

/-- Almost every fiber contains only essential lifts in `M` if the exceptional
set in the domain is Lindelöf. -/
theorem ae_mem_essentialLifts_of_isLindelof (hL : IsLindelof (M \ essentialLifts π ν M)) :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ essentialLifts π ν M := by
  have hz : ν (π '' (M \ essentialLifts π ν M)) = 0 := by
    apply TauCeti.measure_image_null_of_locally_null hL
    rintro x ⟨hx, hn⟩
    have h : ¬ ∀ V ∈ 𝓝 x, ν (π '' (M ∩ V)) ≠ 0 :=
      fun h ↦ hn ((mem_essentialLifts_iff π ν M).mpr ⟨hx, h⟩)
    push Not at h
    obtain ⟨V, hV, hzero⟩ := h
    have hM : M ∈ 𝓝[M \ essentialLifts π ν M] x :=
      Filter.mem_of_superset self_mem_nhdsWithin sdiff_subset
    exact ⟨M ∩ V, Filter.inter_mem hM (mem_nhdsWithin_of_mem_nhds hV), hzero⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx a ha he
  exact by_contra fun hn ↦ hx ⟨a, ⟨ha, hn⟩, he⟩

/-- In a hereditarily Lindelöf space, every point of `M` in almost every fiber
is an essential lift. -/
theorem ae_mem_essentialLifts [HereditarilyLindelofSpace G] :
    ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ essentialLifts π ν M :=
  ae_mem_essentialLifts_of_isLindelof π ν M (HereditarilyLindelofSpace.isLindelof _)

/-- A Lindelöf set whose image has positive measure has an essential lift. -/
theorem essentialLifts_nonempty (hM : IsLindelof M) (h : ν (π '' M) ≠ 0) :
    (essentialLifts π ν M).Nonempty := by
  by_contra hn
  have hL : IsLindelof (M \ essentialLifts π ν M) := by
    rwa [not_nonempty_iff_eq_empty.mp hn, sdiff_empty]
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := (frequently_ae_iff.mpr h).and_eventually
    (ae_mem_essentialLifts_of_isLindelof π ν M hL) |>.exists
  exact hn ⟨a, he _ ha rfl⟩

/-- A closed property of almost every lifted fiber holds at every essential lift. -/
theorem mem_of_ae_of_mem_essentialLifts {S : Set G} (hs : IsClosed S)
    (he : ∀ᵐ x ∂ν, ∀ a ∈ M, π a = x → a ∈ S)
    {a : G} (ha : a ∈ essentialLifts π ν M) : a ∈ S := by
  by_contra hn
  apply ((mem_essentialLifts_iff π ν M).mp ha).2 Sᶜ (hs.isOpen_compl.mem_nhds hn)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [he] with x hx
  rintro ⟨b, ⟨hb, hbs⟩, hbx⟩
  exact hbs (hx b hb hbx)

end MeasureTheory

end
