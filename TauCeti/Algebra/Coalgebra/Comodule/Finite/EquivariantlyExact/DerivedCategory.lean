/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EquivariantlyExact.Basic

/-!
# Equivariantly exact functors from exact functors to abelian categories

Let `E` be an abelian category, and let `F` be a functor from the finite projective comodules over a
coalgebra to the objects of `E` with an action of a monoid `G`. If `F` takes exact sequences to
short exact sequences, then it is equivariantly exact as a functor to the objects of the derived
category of `E` with an action of `G`. The connecting morphisms are equivariant because the
connecting morphism of a short exact sequence is natural.

## Main results

* `CategoryTheory.Functor.isEquivariantlyExact_comp_singleFunctor`: an exact functor to the objects
  with an action in an abelian category is equivariantly exact as a functor to the derived category.
-/

public section

open CategoryTheory TauCeti TauCeti.FGComoduleCat

namespace CategoryTheory.Functor

universe u v w

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {G : Type*} [Monoid G]

/-- **Exact functors to abelian categories.** Let `F` be a functor to the objects of an abelian
category with an action of `G`, which takes exact sequences of finite projective comodules to short
exact sequences. Then its composite with the inclusion into the derived category is equivariantly
exact. -/
theorem isEquivariantlyExact_comp_singleFunctor {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory E]
    (F : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory ⥤ Action E G)
    (hF : ∀ ⦃X Y Z : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory⦄
      (f : X ⟶ Y) (g : Y ⟶ Z),
      IsLinearlySplitExact f.hom g.hom → ∃ h : (F.map f).hom ≫ (F.map g).hom = 0,
        (ShortComplex.mk _ _ h).ShortExact) :
    (F ⋙ (DerivedCategory.singleFunctor E 0).mapAction G).IsEquivariantlyExact := by
  rw [isEquivariantlyExact_iff]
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

end CategoryTheory.Functor
