/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Initial, terminal and zero vertices in full subcategories

The inclusion of a full subcategory reflects initiality, terminality and the zero-vertex
property, even for arbitrary simplicial sets. In quasicategories, when an ambient terminal or
initial vertex belongs to the subcategory, the inclusion also preserves terminality or initiality,
respectively.
This uses the mapping-space criterion through the invariance under equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.4 and Corollary 1.2.12.5.
-/

public section

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {C : SSet.{u}} (P : C _⦋0⦌ → Prop)

namespace fullEnhancedSubcategory

/-- An extension of a positive-dimensional simplex boundary in the ambient simplicial set
lifts to a full subcategory containing the given boundary. -/
private lemma exists_boundary_extension {n : ℕ}
    (a : (∂Δ[n + 1] : SSet) ⟶ (C.fullEnhancedSubcategory P : SSet))
    (b : Δ[n + 1] ⟶ C) (hb : a ≫ (C.fullEnhancedSubcategory P).ι = ∂Δ[n + 1].ι ≫ b) :
    ∃ d : Δ[n + 1] ⟶ (C.fullEnhancedSubcategory P : SSet), a = ∂Δ[n + 1].ι ≫ d := by
  have := hasLiftingProperty_fullEnhancedSubcategory_ι P (∂Δ[n + 1]).ι
    (fun y ↦ ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩)
  let sq : CommSq a (∂Δ[n + 1]).ι (C.fullEnhancedSubcategory P).ι b := ⟨hb⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

/-- An ambient terminal vertex in a full subcategory is terminal there. -/
lemma isTerminalVertex_of_app (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
    (hx : C.IsTerminalVertex ((C.fullEnhancedSubcategory P).ι.app _ x)) :
    (C.fullEnhancedSubcategory P : SSet).IsTerminalVertex x := by
  rw [isTerminalVertex_iff_last_vertex] at hx ⊢
  intro n a ha
  obtain ⟨b, hb⟩ := hx (a ≫ (C.fullEnhancedSubcategory P).ι) (by simp [ha])
  exact exists_boundary_extension P a b hb

/-- An ambient initial vertex in a full subcategory is initial there. -/
lemma isInitialVertex_of_app (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
    (hx : C.IsInitialVertex ((C.fullEnhancedSubcategory P).ι.app _ x)) :
    (C.fullEnhancedSubcategory P : SSet).IsInitialVertex x := by
  rw [isInitialVertex_iff] at hx ⊢
  intro n a ha
  obtain ⟨b, hb⟩ := hx (a ≫ (C.fullEnhancedSubcategory P).ι) (by simp [ha])
  exact exists_boundary_extension P a b hb

/-- An ambient zero vertex in a full subcategory is a zero vertex there. -/
lemma isZeroVertex_of_app (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌)
    (hx : C.IsZeroVertex ((C.fullEnhancedSubcategory P).ι.app _ x)) :
    (C.fullEnhancedSubcategory P : SSet).IsZeroVertex x :=
  (isZeroVertex_iff x).2
    ⟨isInitialVertex_of_app P x hx.isInitialVertex,
      isTerminalVertex_of_app P x hx.isTerminalVertex⟩

/-- When a full subcategory contains an ambient terminal vertex, terminality is preserved
and reflected by its inclusion. -/
lemma isTerminalVertex_app_iff [C.Quasicategory] {t : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌}
    (ht : C.IsTerminalVertex ((C.fullEnhancedSubcategory P).ι.app _ t))
    (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    C.IsTerminalVertex ((C.fullEnhancedSubcategory P).ι.app _ x) ↔
      (C.fullEnhancedSubcategory P : SSet).IsTerminalVertex x := by
  refine ⟨isTerminalVertex_of_app P x, fun hx ↦ ?_⟩
  have ht' := isTerminalVertex_of_app P t ht
  obtain ⟨e⟩ := hx.nonempty_edge t
  obtain ⟨I⟩ := ht'.nonempty_invStruct hx e
  -- The mapping-space criterion makes terminality invariant under equivalence.
  exact (isTerminalVertex_iff_of_isEquivalence (e.map (C.fullEnhancedSubcategory P).ι)
    (I.isEquivalence.map (C.fullEnhancedSubcategory P).ι)).1 ht

/-- When a full subcategory contains an ambient initial vertex, initiality is preserved
and reflected by its inclusion. -/
lemma isInitialVertex_app_iff [C.Quasicategory] {t : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌}
    (ht : C.IsInitialVertex ((C.fullEnhancedSubcategory P).ι.app _ t))
    (x : (C.fullEnhancedSubcategory P : SSet) _⦋0⦌) :
    C.IsInitialVertex ((C.fullEnhancedSubcategory P).ι.app _ x) ↔
      (C.fullEnhancedSubcategory P : SSet).IsInitialVertex x := by
  refine ⟨isInitialVertex_of_app P x, fun hx ↦ ?_⟩
  have ht' := isInitialVertex_of_app P t ht
  obtain ⟨e⟩ := ht'.nonempty_edge x
  obtain ⟨I⟩ := ht'.nonempty_invStruct hx e
  exact (isInitialVertex_iff_of_isEquivalence (e.map (C.fullEnhancedSubcategory P).ι)
    (I.isEquivalence.map (C.fullEnhancedSubcategory P).ι)).1 ht

end fullEnhancedSubcategory

end SSet
