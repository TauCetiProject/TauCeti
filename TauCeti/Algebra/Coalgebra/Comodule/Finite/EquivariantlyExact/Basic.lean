/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic

/-!
# Equivariantly exact functors on finite projective comodules

Let `F` be a functor from the finite projective comodules over a coalgebra to the objects of a
triangulated category `C` with an action of a monoid `G`. It is equivariantly exact if it takes each
exact sequence `0 → X → Y → Z → 0` to a distinguished triangle whose connecting morphism is also
equivariant. This is what remains of a `G`-equivariant exact functor of stable `∞`-categories on
the homotopy category of `C`. The value on an exact sequence is only required to have some
equivariant connecting morphism: no choice of these morphisms and no naturality is part of the
definition. Exact functors to abelian categories are examples, by
`TauCeti.FGComoduleCat.isEquivariantlyExact_comp_singleFunctor`.

## Main definitions

* `TauCeti.FGComoduleCat.IsEquivariantlyExact`: equivariantly exact functors.

## Main results

* `TauCeti.FGComoduleCat.IsEquivariantlyExact.exists_distTriang`: the triangle of an exact sequence.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.of_iso`: equivariant exactness is invariant under
  natural isomorphism.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.corestrict`: corestriction along a morphism of
  coalgebras, followed by an equivariantly exact functor, is equivariantly exact.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti.FGComoduleCat

universe u v w v'

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Monoid G]

/-- A functor `F` from finite projective comodules to objects of a triangulated category with an
action of `G` is **equivariantly exact** if for each exact sequence `0 → X → Y → Z → 0` of comodules
there is an equivariant morphism `F Z ⟶ (F X)⟦1⟧` which completes `F X ⟶ F Y ⟶ F Z` to a
distinguished triangle. All these exact sequences split as sequences of modules. -/
def IsEquivariantlyExact (F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G) : Prop :=
  ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
    IsLinearlySplitExact f.hom g.hom →
      ∃ δ : F.obj Z ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (F.obj X),
        Triangle.mk (F.map f).hom (F.map g).hom δ.hom ∈ distTriang C

/-- The definition of `IsEquivariantlyExact`. -/
theorem isEquivariantlyExact_iff
    {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} :
    IsEquivariantlyExact F ↔
      ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
        IsLinearlySplitExact f.hom g.hom →
          ∃ δ : F.obj Z ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (F.obj X),
            Triangle.mk (F.map f).hom (F.map g).hom δ.hom ∈ distTriang C :=
  Iff.rfl

/-- An equivariantly exact functor sends a linearly split exact sequence of finite projective
comodules to a distinguished triangle with an equivariant connecting morphism. -/
theorem IsEquivariantlyExact.exists_distTriang
    {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} (hF : IsEquivariantlyExact F)
    {X Y Z : FGComoduleCat.{u, v, w} R D} (hX : isProjective R D X) (hY : isProjective R D Y)
    (hZ : isProjective R D Z) {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsLinearlySplitExact f g) :
    ∃ δ : F.obj ⟨Z, hZ⟩ ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (F.obj ⟨X, hX⟩),
      Triangle.mk (F.map (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (ObjectProperty.homMk f)).hom
        (F.map (X := ⟨Y, hY⟩) (Y := ⟨Z, hZ⟩) (ObjectProperty.homMk g)).hom δ.hom ∈ distTriang C :=
  -- The morphism under `ObjectProperty.homMk f` is `f`, by definition.
  hF _ _ h

/-- Equivariant exactness only depends on the functor up to natural isomorphism. -/
theorem IsEquivariantlyExact.of_iso
    {F F' : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} (hF : IsEquivariantlyExact F)
    (e : F ≅ F') : IsEquivariantlyExact F' := by
  intro X Y Z f g h
  obtain ⟨δ, hT⟩ := hF f g h
  let i (V : (isProjective.{u, v, w} R D).FullSubcategory) : (F'.obj V).V ≅ (F.obj V).V :=
    (Action.forget C G).mapIso (e.app V).symm
  let S := (shiftFunctor C (1 : ℤ)).mapAction G
  have hδ : (e.inv.app Z ≫ δ ≫ S.map (e.hom.app X)) ≫ S.map (e.inv.app X) = e.inv.app Z ≫ δ := by
    rw [Category.assoc, Category.assoc, ← S.map_comp, e.hom_inv_id_app, S.map_id]
    exact congrArg (e.inv.app Z ≫ ·) (Category.comp_id δ)
  -- The three squares are those of the morphisms under equivariant morphisms: `(i V).hom` is
  -- `(e.inv.app V).hom`, by definition.
  exact ⟨e.inv.app Z ≫ δ ≫ S.map (e.hom.app X), isomorphic_distinguished _ hT _ <|
    Triangle.isoMk _ _ (i X) (i Y) (i Z) (congrArg Action.Hom.hom (e.inv.naturality f))
      (congrArg Action.Hom.hom (e.inv.naturality g)) (congrArg Action.Hom.hom hδ)⟩

/-- Corestriction along a morphism of coalgebras, followed by an equivariantly exact functor, is
equivariantly exact. -/
theorem IsEquivariantlyExact.corestrict {D' : Type v'} [AddCommMonoid D'] [Module R D']
    [Coalgebra R D'] {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G}
    (hF : IsEquivariantlyExact F) (φ : D' →ₗc[R] D) :
    IsEquivariantlyExact (φ.corestrictProjective ⋙ F) :=
  fun _ _ _ f g h ↦ hF (φ.corestrictProjective.map f) (φ.corestrictProjective.map g) <| by
    rw [CoalgHom.corestrictProjective_map_hom, CoalgHom.corestrictProjective_map_hom]
    exact h.corestrict φ

end TauCeti.FGComoduleCat
