/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Evaluating the homotopy category of a nerve

For a category with possibly different object and morphism universes, the homotopy
category of its nerve admits a functor back to the category. This file records its
action on the generators and an extensionality criterion using chosen representatives
of the one-simplices of a simplicial set.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v

namespace SSet.HomotopyCategory

/-- To compare two functors from a homotopy category it suffices to compare their
values on an edge representing each one-simplex. The equality in the arrow category
allows the endpoints to be chosen separately for each simplex. -/
lemma functor_ext_of_edges {K : SSet.{u}} {D : Type*} [Category* D]
    {F G : K.HomotopyCategory ⥤ D}
    (h : ∀ s : K _⦋1⦌, ∃ (x y : K _⦋0⦌) (e : Edge x y),
      e.edge = s ∧ Arrow.mk (F.map (homMk e)) = Arrow.mk (G.map (homMk e))) :
    F = G := by
  have h' {x y : K _⦋0⦌} (e : Edge x y) :
      Arrow.mk (F.map (homMk e)) = Arrow.mk (G.map (homMk e)) := by
    obtain ⟨a, b, e', hs, he⟩ := h e.edge
    have he' : Arrow.mk (homMk e') = Arrow.mk (homMk e) :=
      Truncated.HomotopyCategory.congr_arrowMk_homMk e'.toTruncated e.toTruncated hs
    exact (congrArg F.mapArrow.obj he').symm.trans (he.trans (congrArg G.mapArrow.obj he'))
  refine Truncated.HomotopyCategory.functor_ext (V := (truncation 2).obj K)
    (fun x ↦ congrArg Arrow.left (h' (.id x))) (fun _ _ e ↦ ?_)
  obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp (h' (Edge.ofTruncated e))
  exact he

end SSet.HomotopyCategory

namespace CategoryTheory.nerve

variable (C : Type u) [Category.{v} C]

/-- Evaluation on the homotopy category of an ordinary nerve, allowing the universe
of morphisms to differ from the universe of objects. -/
@[expose]
def fromHomotopyCategory : (nerve C).HomotopyCategory ⥤ C :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve C))
    (fun x ↦ nerveEquiv x) (fun e ↦ homEquiv (Edge.ofTruncated e))
    (fun x ↦ homEquiv_id x) (fun h ↦ homEquiv_comp (Edge.CompStruct.ofTruncated h))

@[simp]
lemma fromHomotopyCategory_obj_mk (x : (nerve C) _⦋0⦌) :
    (fromHomotopyCategory C).obj (.mk x) = nerveEquiv x := rfl

@[simp]
lemma fromHomotopyCategory_map_homMk {x y : (nerve C) _⦋0⦌} (e : Edge x y) :
    (fromHomotopyCategory C).map (HomotopyCategory.homMk e) = homEquiv e :=
  Category.id_comp _

end CategoryTheory.nerve
