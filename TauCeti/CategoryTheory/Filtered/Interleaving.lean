/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Interleaved filtered diagrams have the same colimit

Let `α : F ⟶ G` be a morphism of filtered diagrams. If every `G j` maps back to a later object
`F j'` such that both composites with `α` are the transition maps of the diagrams, then `α` induces
an isomorphism of the colimits. The maps back are not required to be compatible with each other:
this follows from the two identities.

## Main results

* `CategoryTheory.Limits.IsColimit.isIso_of_interleaving`: the map of colimits induced by `α` is an
  isomorphism.
-/

public section

namespace CategoryTheory.Limits.IsColimit

variable {J C : Type*} [Category* J] [Category* C] [IsFilteredOrEmpty J] {F G : J ⥤ C}
  {c : Cocone F} {d : Cocone G}

/-- **Interleaved filtered diagrams have the same colimit.** Let `α : F ⟶ G` be a morphism of
diagrams, indexed by a category which is filtered or empty, with colimits `c` and `d`, and let
`u : c.pt ⟶ d.pt` be the map it induces. If for every `j` there are a map `f : j ⟶ j'` and a map
`s : G.obj j ⟶ F.obj j'` whose composites with `α` are `F.map f` and `G.map f`, then `u` is an
isomorphism. -/
theorem isIso_of_interleaving (hc : IsColimit c) (hd : IsColimit d) (α : F ⟶ G) (u : c.pt ⟶ d.pt)
    (hu : ∀ j, c.ι.app j ≫ u = α.app j ≫ d.ι.app j)
    (H : ∀ j, ∃ (j' : J) (f : j ⟶ j') (s : G.obj j ⟶ F.obj j'),
      α.app j ≫ s = F.map f ∧ s ≫ α.app j' = G.map f) : IsIso u := by
  choose j' f s hαs hsα using H
  -- The map back from `G j`, followed by the map to the colimit, may be computed at every object
  -- `x` after `j' j`.
  have key (j x : J) (g : j' j ⟶ x) :
      s j ≫ c.ι.app (j' j) = G.map (f j ≫ g) ≫ s x ≫ c.ι.app (j' x) := by
    rw [G.map_comp, Category.assoc, ← hsα, Category.assoc, ← α.naturality_assoc, reassoc_of% hαs x,
      c.w, c.w]
  let e : Cocone G :=
    { pt := c.pt
      ι :=
        { app j := s j ≫ c.ι.app (j' j)
          naturality a b g := by
            obtain ⟨x, v, w, hvw⟩ := IsFiltered.span (f a) (g ≫ f b)
            refine Eq.trans ?_ (Category.comp_id _).symm
            rw [key a x v, key b x w, hvw, Category.assoc, G.map_comp g, Category.assoc] } }
  refine ⟨hd.desc e, hc.hom_ext fun j ↦ ?_, hd.hom_ext fun j ↦ ?_⟩
  · rw [reassoc_of% hu j, hd.fac, reassoc_of% hαs j, c.w, Category.comp_id]
  · rw [hd.fac_assoc, Category.assoc, hu, reassoc_of% hsα j, d.w, Category.comp_id]

end CategoryTheory.Limits.IsColimit
