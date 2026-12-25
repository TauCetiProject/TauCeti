/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Lifting edges and their classes along maps of simplicial sets

Let `p : X ⟶ S` be a map of simplicial sets. The class of an edge of `X` in the homotopy category
of `X` determines the class of its image under `p`, and conversely as far as the functor of homotopy
categories induced by `p` is full or faithful. Along an inner fibration to a quasicategory more is
true: an edge of `X` can be corrected within its homotopy class so that it lies strictly over any
edge of `S` homotopic to its image. This turns constructions up to homotopy into strict ones, for
instance when functors are extended along a monomorphism.

## Main results

* `SSet.HomotopyCategory.exists_homMk_map_eq`, `SSet.HomotopyCategory.homMk_eq_of_homMk_map_eq`:
  fullness and faithfulness on homotopy categories, for edges.
* `SSet.InnerFibration.exists_map_eq_and_homMk_eq`: inner fibrations lift homotopies of edges.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and §2.3.1.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

namespace HomotopyCategory

/-- Edges whose images under `f` have the same class have the same class, if `f` is faithful on
homotopy categories. -/
lemma homMk_eq_of_homMk_map_eq {X Y : SSet.{u}} (f : X ⟶ Y) [(mapHomotopyCategory f).Faithful]
    {x y : X _⦋0⦌} {e e' : Edge x y} (h : homMk (e.map f) = homMk (e'.map f)) :
    homMk e = homMk e' :=
  (mapHomotopyCategory f).map_injective ((mapHomotopyCategory_map_homMk f e).trans
    (h.trans (mapHomotopyCategory_map_homMk f e').symm))

/-- If `f` is full on homotopy categories, then every edge between images of vertices under `f` has
the class of the image of an edge. -/
lemma exists_homMk_map_eq {X Y : SSet.{u}} [Quasicategory X] (f : X ⟶ Y)
    [(mapHomotopyCategory f).Full] {x y : X _⦋0⦌} (e : Edge (f.app _ x) (f.app _ y)) :
    ∃ d : Edge x y, homMk (d.map f) = homMk e := by
  obtain ⟨d, hd⟩ := (mapHomotopyCategory f).map_surjective (X := mk x) (Y := mk y) (homMk e)
  obtain ⟨d, rfl⟩ := homMk_surjective d
  exact ⟨d, (mapHomotopyCategory_map_homMk f d).symm.trans hd⟩

end HomotopyCategory

/-- **Correcting a lift within its homotopy class.** Let `p` be an inner fibration to a
quasicategory and `e` an edge whose image under `p` is homotopic to an edge `e'` with the same
endpoints. Then `e` is homotopic to an edge `f` lying strictly over `e'`. -/
lemma InnerFibration.exists_map_eq_and_homMk_eq {X S : SSet.{u}} [Quasicategory S] (p : X ⟶ S)
    [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y) (e' : Edge (p.app _ x) (p.app _ y))
    (h : HomotopyCategory.homMk (e.map p) = HomotopyCategory.homMk e') :
    ∃ f : Edge x y, f.map p = e' ∧ HomotopyCategory.homMk f = HomotopyCategory.homMk e := by
  obtain ⟨c⟩ := (HomotopyCategory.homMk_comp_homMk_eq_iff (e.map p) (.id _) e').1 (by
    rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  obtain ⟨f, d, hd⟩ := InnerFibration.exists_compStruct p c.simplex e (.id y) (by simp)
    (by rw [c.d₀, ← Edge.map_id, Edge.map_edge])
  refine ⟨f, Edge.ext ?_, ?_⟩
  · rw [← c.d₁, ← hd, Edge.map_edge, ← d.d₁, δ_naturality_apply]
  · rw [← HomotopyCategory.homMk_comp_homMk d, HomotopyCategory.homMk_id, Category.comp_id]

end SSet
