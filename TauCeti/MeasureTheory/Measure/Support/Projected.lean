/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Lindelof
public import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Support under projection

A lift is essential if the projection of every relative neighborhood has positive measure.
Almost every fiber consists of essential lifts when the exceptional set is Lindelöf.
The argument uses the same countable cover as
`MeasureTheory.Measure.support_mem_ae_of_isLindelof` for images of neighborhoods.

## References

* G. A. Margulis and G. M. Tomanov,
  *Invariant measures for actions of unipotent groups over local fields on homogeneous spaces*,
  Invent. Math. 116 (1994), §3.
-/

public section

open Set
open scoped Topology

namespace MeasureTheory

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace X]
  (π : G → X) (ν : Measure X) (M : Set G)

/-- Points of the set where each relative neighborhood has an image of positive measure. -/
def essentialLifts : Set G :=
  {a ∈ M | ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0}

/-- Test membership in the projected support by neighborhoods in the ambient space. -/
@[simp]
theorem mem_essentialLifts_iff {a : G} :
    a ∈ essentialLifts π ν M ↔ a ∈ M ∧ ∀ V ∈ 𝓝 a, ν (π '' (M ∩ V)) ≠ 0 :=
  (Iff.rfl)

/-- Essential lifts belong to the original set. -/
theorem essentialLifts_subset : essentialLifts π ν M ⊆ M := fun _ h ↦ h.1

/-- The essential lifts are closed relative to `M`. -/
theorem inter_closure_essentialLifts_subset :
    M ∩ closure (essentialLifts π ν M) ⊆ essentialLifts π ν M := by
  rintro a ⟨ha, hc⟩
  refine (mem_essentialLifts_iff π ν M).mpr ⟨ha, fun V hV ↦ ?_⟩
  obtain ⟨b, hb, he⟩ := mem_closure_iff.mp hc (interior V) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hV)
  exact ((mem_essentialLifts_iff π ν M).mp he).2 V (mem_interior_iff_mem_nhds.mp hb)

/-- The essential lifts of a closed set form a closed set. -/
theorem isClosed_essentialLifts (hM : IsClosed M) : IsClosed (essentialLifts π ν M) :=
  isClosed_of_closure_subset fun _ ha ↦ inter_closure_essentialLifts_subset π ν M
    ⟨closure_minimal (essentialLifts_subset π ν M) hM ha, ha⟩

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
