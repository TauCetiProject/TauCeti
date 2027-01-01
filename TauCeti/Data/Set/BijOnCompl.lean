/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Bounded

/-!
# Maps that are injective or bijective off a subset

Elementary lemmas about maps that are well behaved only on the complement of a subset, such as the
collapse of a subset to a point, or a family of maps `fᵢ : Pᵢ → X` that together carry the disjoint
union of the complements `Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`.

## Main results

* `Set.insert_image_inter`: a map that is injective off the fibre of `w` preserves intersections up
  to the point `w`.
* `Set.SurjOn.union_iUnion_range_eq_univ`: if the maps `fᵢ` cover `X ∖ Z`, then `X` is the union of
  `Z` and their ranges.
* `Set.BijOn.bijOn_union_biUnion_range_sdiff`: what the range of one more map `fᵢ` adds to the union
  of `Z` and the ranges of some of the others is a bijective image of `Pᵢ ∖ Vᵢ`.
-/

public section

namespace Set

/-- Let `q` be injective off the fibre of `w`. Then, up to the point `w`, the image of `A ∩ B` is
the intersection of the images of `A` and `B`. -/
theorem insert_image_inter {α β : Type*} {q : α → β} {w : β} (hq : InjOn q (q ⁻¹' {w})ᶜ)
    (A B : Set α) : insert w (q '' (A ∩ B)) = insert w (q '' A) ∩ insert w (q '' B) := by
  refine (insert_subset_insert (image_inter_subset q A B)).trans_eq (insert_inter_distrib ..)
    |>.antisymm ?_
  rintro _ ⟨rfl | ⟨x, hx, rfl⟩, hy⟩
  · exact .inl rfl
  by_cases hw : q x = w
  · exact .inl hw
  obtain ⟨y, hy, hyx⟩ := hy.resolve_left hw
  exact .inr ⟨x, ⟨hx, hq (fun h ↦ hw (hyx ▸ h)) hw hyx ▸ hy⟩, rfl⟩

variable {ι X : Type*} {P : ι → Type*} {f : ∀ i, P i → X} {Z : Set X}

/-- If the maps `fᵢ : Pᵢ → X` together cover the complement of `Z`, then `X` is the union of `Z` and
their ranges. -/
theorem SurjOn.union_iUnion_range_eq_univ {S : Set (Σ i, P i)}
    (h : SurjOn (fun p : Σ i, P i ↦ f p.1 p.2) S Zᶜ) : Z ∪ ⋃ i, range (f i) = univ :=
  compl_subset_iff_union.1 <| h.subset_range.trans_eq (range_sigma_eq_iUnion_range _)

/-- Let the maps `fᵢ : Pᵢ → X` send `Vᵢ` into `Z` and together map the disjoint union of the
complements `Pᵢ ∖ Vᵢ` bijectively onto `X ∖ Z`. Then `fᵢ` maps `Pᵢ ∖ Vᵢ` bijectively onto what the
range of `fᵢ` adds to the union of `Z` and the ranges of some of the other maps. -/
theorem BijOn.bijOn_union_biUnion_range_sdiff {V : ∀ i, Set (P i)}
    (h : BijOn (fun p : Σ i, P i ↦ f p.1 p.2) {p | p.2 ∈ V p.1}ᶜ Zᶜ)
    (hf : ∀ i, MapsTo (f i) (V i) Z) {s : Set ι} {i : ι} (hi : i ∉ s) :
    BijOn (f i) (V i)ᶜ
      ((Z ∪ ⋃ j ∈ Insert.insert i s, range (f j)) \ (Z ∪ ⋃ j ∈ s, range (f j))) := by
  refine ⟨fun x hx ↦ ⟨.inr (mem_biUnion (mem_insert i s) ⟨x, rfl⟩), ?_⟩,
    fun x hx y hy hxy ↦
      eq_of_heq (Sigma.mk.inj (h.injOn (x₁ := ⟨i, x⟩) (x₂ := ⟨i, y⟩) hx hy hxy)).2, ?_⟩
  · have hxZ : f i x ∉ Z := h.mapsTo (x := ⟨i, x⟩) hx
    rintro (hx' | hx')
    · exact hxZ hx'
    obtain ⟨j, hj, y, hy⟩ := mem_iUnion₂.1 hx'
    obtain rfl : j = i := congrArg Sigma.fst
      (h.injOn (x₁ := ⟨j, y⟩) (x₂ := ⟨i, x⟩) (fun hyV ↦ hxZ (hy ▸ hf j hyV)) hx hy)
    exact hi hj
  · rintro x ⟨hx | hx, hxs⟩
    · exact absurd (.inl hx) hxs
    obtain ⟨j, hj, p, rfl⟩ := mem_iUnion₂.1 hx
    obtain rfl : j = i := hj.resolve_right fun hjs ↦ hxs (.inr (mem_biUnion hjs ⟨p, rfl⟩))
    exact ⟨p, fun hp ↦ hxs (.inl (hf j hp)), rfl⟩

end Set
