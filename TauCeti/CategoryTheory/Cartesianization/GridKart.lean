/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Grid
public import TauCeti.CategoryTheory.Cartesianization.Reindex

/-!
# Cartesianizations of rectangular grids

A grid on the product category determines a diagram on the product preorder.
Cartesianizations of this diagram restrict strictly along maps of both chains.
For a cartesian grid the projection from the lattice supplies a canonical choice.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization

variable {P R M N : Type u} [LinearOrder P] [OrderTop P] [Finite P]
    [LinearOrder R] [OrderTop R] [Finite R] [LinearOrder M] [OrderTop M] [Finite M]
    [LinearOrder N] [OrderTop N] [Finite N] {C : Type v} [Category.{w} C]

/-- Pull a grid back along a pair of monotone maps from the same preorder. -/
def gridDiagramVia {S : Type u} [Preorder S] (a : S →o P) (b : S →o R)
    (F : P × R ⥤ C) : S ⥤ C := a.monotone.functor.prod' b.monotone.functor ⋙ F

/-- Use the preorder category on the product for the domain of a grid. -/
def gridDiagram (F : P × R ⥤ C) : letI := Preorder.smallCategory (P × R); P × R ⥤ C :=
  gridDiagramVia OrderHom.fst OrderHom.snd F

/-- The category of cartesianizations of a rectangular grid. -/
abbrev GridKart (F : P × R ⥤ C) := Kart (gridDiagram F)

variable {F : P × R ⥤ C} {D : M × N ⥤ C}

/-- Precompose the diagram of a cartesianization with a map of grids. -/
noncomputable def GridKart.restrict (f : M →o P) (g : N →o R)
    (e : f.monotone.functor.prod g.monotone.functor ⋙ F = D) :
    GridKart F ⥤ GridKart D where
  obj A := {
    diagram := (Shape.map (f.prodMap g)).monotone.functor ⋙ A.diagram
    isCartesianization := A.isCartesianization.reindex (f.prodMap g)
      (fun x y ↦ Prod.ext (f.monotone.map_sup x.1 y.1) (g.monotone.map_sup x.2 y.2))
    restrict := by
      subst D
      exact ((Kart.reindex (f.prodMap g)
        (fun x y ↦ Prod.ext (f.monotone.map_sup x.1 y.1) (g.monotone.map_sup x.2 y.2))
        (gridDiagram F)).obj A).restrict }
  map _ := default
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The projection is a retraction of the inclusion of principal upper sets. -/
lemma inclusion_π_comp {S : Type u} [SemilatticeInf S] [OrderTop S] [Finite S] (D : S ⥤ C) :
    inclusion S ⋙ (Shape.π S).monotone.functor ⋙ D = D := by
  have e : inclusion S ⋙ (Shape.π S).monotone.functor = 𝟭 S :=
    Functor.ext (fun x ↦ Shape.π_principal x) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [← Functor.assoc, e, Functor.id_comp]

/-- For a cartesian grid the projection gives a canonical cartesianization. -/
noncomputable def GridKart.canonical (h : IsExact (gridProjection P R ⋙ F)) : GridKart F where
  diagram := gridProjection P R ⋙ F
  isCartesianization := h.isCartesianization
  restrict := inclusion_π_comp (gridDiagram F)

end CategoryTheory.Cartesianization
