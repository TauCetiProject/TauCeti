/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import TauCeti.CategoryTheory.Cartesianization.GridKart

/-!
# Evaluating a family of cartesianizations on a grid

Choose a cartesianization for each first coordinate. Evaluation compares these
choices before moving in the grid of upper sets. The uniqueness of comparison maps
gives an isomorphism from evaluation at any fixed cartesianization.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.26 and Lemma 5.27.
-/

@[expose] public section

open CategoryTheory Cartesianization

universe u v w w'

namespace TauCeti

variable {P : Type u} [LinearOrder P] [OrderTop P] {I : Type v} [Preorder I]
    {C : Type w} [Category.{w'} C] {F : P × P ⥤ C}

/-- Evaluate the family indexed by the first coordinate on the grid of upper sets. -/
def familyGrid (k : I ⥤ GridKart F) (Z : I × I ⥤ Shape (P × P)) : I × I ⥤ C :=
  (CategoryTheory.Prod.fst I I).prod' Z ⋙ Functor.uncurry.obj (k ⋙ Kart.forget (gridDiagram F))

@[simp]
lemma familyGrid_obj (k : I ⥤ GridKart F) (Z : I × I ⥤ Shape (P × P)) (x : I × I) :
    (familyGrid k Z).obj x = (k.obj x.1).diagram.obj (Z.obj x) := rfl

lemma familyGrid_map (k : I ⥤ GridKart F) (Z : I × I ⥤ Shape (P × P))
    {x y : I × I} (f : x ⟶ y) :
    (familyGrid k Z).map f = ((Kart.forget (gridDiagram F)).map (k.map f.1)).app (Z.obj x) ≫
      (k.obj y.1).diagram.map (Z.map f) := rfl

/-- Evaluation commutes strictly with reindexing along both axes. -/
lemma familyGrid_reindex (k : I ⥤ GridKart F) (Z : I × I ⥤ Shape (P × P))
    {J : Type*} [Preorder J] (f : J ⥤ I) :
    f.prod f ⋙ familyGrid k Z = familyGrid (f ⋙ k) (f.prod f ⋙ Z) := rfl

/-- Evaluation using a fixed cartesianization is naturally isomorphic to evaluation
using the given family. -/
noncomputable def familyGridIso (A : GridKart F) (k : I ⥤ GridKart F)
    (Z : I × I ⥤ Shape (P × P)) : Z ⋙ A.diagram ≅ familyGrid k Z := by
  let D := Kart.forget (gridDiagram F)
  let c (i : I) : A ⟶ k.obj i := default
  refine NatIso.ofComponents (fun x ↦ (D.mapIso (asIso (c x.1))).app (Z.obj x)) ?_
  intro x y f
  change (D.obj A).map (Z.map f) ≫ (D.map (c y.1)).app (Z.obj y) =
    (D.map (c x.1)).app (Z.obj x) ≫ (D.map (k.map f.1)).app (Z.obj x) ≫
      (D.obj (k.obj y.1)).map (Z.map f)
  rw [NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app, ← D.map_comp,
    Subsingleton.elim (c x.1 ≫ k.map f.1) (c y.1)]

end TauCeti
