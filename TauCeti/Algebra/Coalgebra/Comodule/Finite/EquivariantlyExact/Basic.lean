/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.CategoryTheory.Action.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ThickClosure.Basic

/-!
# Equivariantly exact functors on finite projective comodules

Let `F` be a functor from the finite projective comodules over a coalgebra to the objects of a
triangulated category `C` with an action of a monoid `G`. It is equivariantly exact if it takes each
exact sequence `0 → X → Y → Z → 0` to a distinguished triangle whose connecting morphism is also
equivariant. This is what remains of a `G`-equivariant exact functor of stable `∞`-categories on
the homotopy category of `C`. The value on an exact sequence is only required to have some
equivariant connecting morphism: no choice of these morphisms and no naturality is part of the
definition.

## Main definitions

* `TauCeti.FGComoduleCat.IsEquivariantlyExact`: equivariantly exact functors.

## Main results

* `TauCeti.FGComoduleCat.isEquivariantlyExact_comp_singleFunctor`: an exact functor to the objects
  with an action in an abelian category is equivariantly exact as a functor to the derived category.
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

/-- **Exact functors to abelian categories.** Let `F` be a functor to the objects of an abelian
category with an action of `G`, which takes exact sequences of finite projective comodules to short
exact sequences. Then its composite with the inclusion into the derived category is equivariantly
exact. -/
theorem isEquivariantlyExact_comp_singleFunctor {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory E] (F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action E G)
    (hF : ∀ ⦃X Y Z : (isProjective.{u, v, w} R D).FullSubcategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z),
      IsLinearlySplitExact f.hom g.hom → ∃ h : (F.map f).hom ≫ (F.map g).hom = 0,
        (ShortComplex.mk _ _ h).ShortExact) :
    IsEquivariantlyExact (F ⋙ (DerivedCategory.singleFunctor E 0).mapAction G) := by
  intro X Y Z f g hfg
  obtain ⟨h, hS⟩ := hF f g hfg
  -- The triangle of the images is `hS.singleTriangle`, by definition.
  refine ⟨⟨hS.singleδ, fun a ↦ ?_⟩, hS.singleTriangle_distinguished⟩
  -- The connecting morphism is natural in the exact sequence, and `a` acts on the sequence.
  let ρ : ShortComplex.mk _ _ h ⟶ ShortComplex.mk _ _ h :=
    { τ₁ := ((F.obj X).ρ a).asHom
      τ₂ := ((F.obj Y).ρ a).asHom
      τ₃ := ((F.obj Z).ρ a).asHom
      comm₁₂ := (F.map f).comm a
      comm₂₃ := (F.map g).comm a }
  have h₃ : (DerivedCategory.singleFunctor E 0).map ((F.obj Z).ρ a).asHom ≫ hS.singleδ =
      hS.singleδ ≫ ((DerivedCategory.singleFunctor E 0).map ((F.obj X).ρ a).asHom)⟦(1 : ℤ)⟧' :=
    (ShortComplex.ShortExact.singleTriangle.map hS hS ρ).comm₃.symm
  have hZ : ((((DerivedCategory.singleFunctor E 0).mapAction G).obj (F.obj Z)).ρ a).asHom =
      (DerivedCategory.singleFunctor E 0).map ((F.obj Z).ρ a).asHom :=
    Functor.mapAction_obj_ρ_apply_asHom ..
  have hX : ((((shiftFunctor _ (1 : ℤ)).mapAction G).obj
      (((DerivedCategory.singleFunctor E 0).mapAction G).obj (F.obj X))).ρ a).asHom =
        ((DerivedCategory.singleFunctor E 0).map ((F.obj X).ρ a).asHom)⟦(1 : ℤ)⟧' := by
    rw [Functor.mapAction_obj_ρ_apply_asHom, Functor.mapAction_obj_ρ_apply_asHom]
  -- `hS.singleδ` is a morphism between the images of `(F.obj Z).V` and `(F.obj X).V`. These are the
  -- objects under the images of `F.obj Z` and `F.obj X` only by definition, so `rw` does not apply.
  exact (congrArg (· ≫ hS.singleδ) hZ).trans (h₃.trans (congrArg (hS.singleδ ≫ ·) hX.symm))

/-- Corestriction along a morphism of coalgebras, followed by an equivariantly exact functor, is
equivariantly exact. -/
theorem IsEquivariantlyExact.corestrict {D' : Type v'} [AddCommMonoid D'] [Module R D']
    [Coalgebra R D'] {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G}
    (hF : IsEquivariantlyExact F) (φ : D' →ₗc[R] D) :
    IsEquivariantlyExact (φ.corestrictProjective ⋙ F) :=
  fun _ _ _ f g h ↦
    hF (φ.corestrictProjective.map f) (φ.corestrictProjective.map g) (h.corestrict φ)

end TauCeti.FGComoduleCat
