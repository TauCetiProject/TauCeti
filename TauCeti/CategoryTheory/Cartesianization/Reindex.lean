/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Exact
public import TauCeti.CategoryTheory.Cartesianization.Kart

/-!
# Reindexing cartesianizations

The upper closure of the image under a join-preserving map preserves exact
squares. Consequently a cartesianization can be restricted along any such
map from a finite poset. In particular this applies to the maps of grids
induced by all simplex operators, including degeneracies.
-/

@[expose] public section

universe u v w w'

namespace CategoryTheory.Cartesianization

variable {P : Type u} [PartialOrder P] [OrderTop P] {C : Type w} [Category.{w'} C]
    {G : Shape P ⥤ C}

/-- An exact square can be specified by its meet and join equations. -/
lemma IsExact.isPullback (h : IsExact G) {S U V T : Shape P}
    (a : S ≤ U) (b : S ≤ V) (c : U ≤ T) (d : V ≤ T)
    (hs : S = U ⊓ V) (ht : T = U ⊔ V) :
    IsPullback (G.map (homOfLE a)) (G.map (homOfLE b))
      (G.map (homOfLE c)) (G.map (homOfLE d)) := by
  subst S T
  exact h U V

variable {R : Type v} [PartialOrder R] [OrderTop R]

/-- Direct image on upper sets restricts on principal upper sets to the original map. -/
lemma inclusion_map (f : P →o R) :
    inclusion P ⋙ (Shape.map f).monotone.functor = f.monotone.functor ⋙ inclusion R :=
  Functor.ext (fun x ↦ Shape.map_principal f x) (fun _ _ _ ↦ Subsingleton.elim _ _)

section

variable {P : Type u} [SemilatticeSup P] [OrderTop P]
    {R : Type v} [SemilatticeSup R] [OrderTop R]
    {G : Shape R ⥤ C} (f : P →o R) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)

include hf

lemma IsExact.reindex (h : IsExact G) : IsExact ((Shape.map f).monotone.functor ⋙ G) :=
  fun U V ↦ h.isPullback ((Shape.map f).monotone inf_le_left)
    ((Shape.map f).monotone inf_le_right) ((Shape.map f).monotone le_sup_left)
    ((Shape.map f).monotone le_sup_right) (Shape.map_inf f U V) (Shape.map_sup f hf U V)

lemma IsCartesianization.reindex [Finite P] (h : IsCartesianization G) :
    IsCartesianization ((Shape.map f).monotone.functor ⋙ G) :=
  (h.isExact.reindex f hf).isCartesianization

variable [Finite P]

/-- Restrict a cartesianization, together with all its comparisons. -/
noncomputable def Kart.reindex (F : R ⥤ C) : Kart F ⥤ Kart (f.monotone.functor ⋙ F) where
  obj A := {
    diagram := (Shape.map f).monotone.functor ⋙ A.diagram
    isCartesianization := A.isCartesianization.reindex f hf
    restrict := by rw [← Functor.assoc, inclusion_map, Functor.assoc, A.restrict] }
  map _ := default

end

end CategoryTheory.Cartesianization
