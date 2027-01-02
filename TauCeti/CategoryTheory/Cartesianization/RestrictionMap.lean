/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.GridRestriction

/-!
# Restriction of cartesianization comparisons

The unique comparison between restricted cartesianizations agrees with the
restriction of the original comparison. It suffices to check this on principal
upper sets, where the two maps are both induced by equality.
-/

universe u v w

namespace CategoryTheory.Cartesianization.GridKart

variable {C : Type v} [Category.{w} C]

private lemma comparison_at_principal {P : Type u} [PartialOrder P] [OrderTop P]
    {F : P ⥤ C} {A B : Kart F} (a : A ⟶ B) {U : Shape P} {x : P}
    (h : U = Shape.principal P x) (e : A.diagram.obj U = B.diagram.obj U) :
    ((Kart.forget F).map a).app U = eqToHom e := by
  subst U
  exact Kart.forget_map_app a x

variable {P R M N : Type u} [LinearOrder P] [OrderTop P]
    [LinearOrder R] [OrderTop R] [LinearOrder M] [OrderTop M] [Finite M]
    [LinearOrder N] [OrderTop N] [Finite N] {F : P × R ⥤ C} {D : M × N ⥤ C}

/-- Restriction evaluates a comparison at the direct image of the upper set. -/
public lemma restrict_forget_map_app (f : M →o P) (g : N →o R)
    (e : f.monotone.functor.prod g.monotone.functor ⋙ F = D)
    {A B : GridKart F} (a : A ⟶ B) (U : Shape (M × N)) :
    ((Kart.forget (gridDiagram D)).map ((restrict f g e).map a)).app U =
      ((Kart.forget (gridDiagram F)).map a).app (Shape.map (f.prodMap g) U) := by
  let A' := (restrict f g e).obj A
  let B' := (restrict f g e).obj B
  let α : A'.diagram ⟶ B'.diagram := (Kart.forget (gridDiagram D)).map ((restrict f g e).map a)
  let β : A'.diagram ⟶ B'.diagram := Functor.whiskerLeft
    (Shape.map (f.prodMap g)).monotone.functor ((Kart.forget (gridDiagram F)).map a)
  change α.app U = β.app U
  apply (B'.isCartesianization U).hom_ext
  intro x hx
  rw [← α.naturality, ← β.naturality]
  congr 1
  let := Preorder.smallCategory (M × N)
  exact (Kart.forget_map_app ((restrict f g e).map a) x).trans
    (comparison_at_principal a (Shape.map_principal (f.prodMap g) x)
      (Functor.congr_obj ((Kart.restrict A').trans (Kart.restrict B').symm) x)).symm

end CategoryTheory.Cartesianization.GridKart
