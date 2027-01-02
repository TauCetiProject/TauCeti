/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.GridKart

/-!
# Functoriality of cartesianizations of grids

Restriction preserves identities and composition strictly. The canonical
cartesianization of a cartesian grid is also compatible with restriction.
-/

public section

universe u v w

namespace CategoryTheory.Cartesianization.GridKart

variable {P R M N S T : Type u} [LinearOrder P] [OrderTop P] [Finite P]
    [LinearOrder R] [OrderTop R] [Finite R] [LinearOrder M] [OrderTop M] [Finite M]
    [LinearOrder N] [OrderTop N] [Finite N] [LinearOrder S] [OrderTop S] [Finite S]
    [LinearOrder T] [OrderTop T] [Finite T] {C : Type v} [Category.{w} C]
    {F : P × R ⥤ C} {D : M × N ⥤ C} {E : S × T ⥤ C}

@[simp]
lemma restrict_id (F : P × R ⥤ C) :
    restrict (F := F) (D := F) OrderHom.id OrderHom.id rfl = 𝟭 (GridKart F) := by
  refine Functor.ext (fun A ↦ Kart.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (Shape.map (OrderHom.id : P × R →o P × R)).monotone.functor ⋙ A.diagram = A.diagram
  rw [Shape.map_id]
  rfl

omit [Finite P] [Finite R] in
lemma restrict_comp (f : M →o P) (g : N →o R) (f' : S →o M) (g' : T →o N)
    (e : f.monotone.functor.prod g.monotone.functor ⋙ F = D)
    (e' : f'.monotone.functor.prod g'.monotone.functor ⋙ D = E)
    (ee : (f.comp f').monotone.functor.prod (g.comp g').monotone.functor ⋙ F = E) :
    restrict (f.comp f') (g.comp g') ee = restrict f g e ⋙ restrict f' g' e' := by
  refine Functor.ext (fun A ↦ Kart.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change (Shape.map ((f.prodMap g).comp (f'.prodMap g'))).monotone.functor ⋙ A.diagram = _
  rw [Shape.map_comp]
  rfl

lemma restrict_canonical (f : M →o P) (g : N →o R)
    (e : f.monotone.functor.prod g.monotone.functor ⋙ F = D)
    (h : IsExact (gridProjection P R ⋙ F)) (h' : IsExact (gridProjection M N ⋙ D)) :
    (restrict f g e).obj (canonical h) = canonical h' := by
  have eq : (Shape.map (f.prodMap g)).monotone.functor ⋙ gridProjection P R =
      gridProjection M N ⋙ f.monotone.functor.prod g.monotone.functor := by
    refine Functor.ext (fun U ↦ Shape.π_map (f.prodMap g)
      (fun x y ↦ Prod.ext (f.monotone.map_inf x.1 y.1) (g.monotone.map_inf x.2 y.2)) U)
      (fun _ _ _ ↦ ?_)
    exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  apply Kart.ext
  change (Shape.map (f.prodMap g)).monotone.functor ⋙ gridProjection P R ⋙ F =
    gridProjection M N ⋙ D
  rw [← Functor.assoc, eq, Functor.assoc, e]

end CategoryTheory.Cartesianization.GridKart
