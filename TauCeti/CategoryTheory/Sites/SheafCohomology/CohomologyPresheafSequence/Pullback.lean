/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.CohomologyPresheafSequence.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Pullback of the connecting map of cohomology presheaves

For an exact functor `pb` of categories of abelian sheaves, a comparison `c` from free abelian
sheaves on `u.obj U` to the images under `pb` of those on `U`, and an arrow `ψ : V ⟶ u.obj U`,
the pullback of cohomology commutes with the connecting maps of short exact sequences.
This also holds after a morphism from the image sequence to another short exact sequence.

These results adapt `CategoryTheory.Sheaf.H.pullback_δ` and `CategoryTheory.Sheaf.H.map_pullback_δ`
by the Tau Ceti contributors to objects of the sites. They use
`CategoryTheory.Functor.mapExtPrecomp_comp` by the Tau Ceti contributors, and
`Ext.mapExactFunctor_extClass` by Nailin Guan, Jingting Wang and Joël Riou in Mathlib.
-/

public section

noncomputable section

open CategoryTheory Abelian Limits Sheaf TauCeti.CategoryTheory

universe w v u u'

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{v})} (hS : S.ShortExact)

variable {D : Type u'} [Category.{v} D] {K : GrothendieckTopology D}
  [HasSheafify K AddCommGrpCat.{v}] [HasExt.{w} (Sheaf K AddCommGrpCat.{v})] {u : C ⥤ D}
  (pb : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf K AddCommGrpCat.{v})
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  (c : u ⋙ freeYonedaSheafFunctor K ⟶ freeYonedaSheafFunctor J ⋙ pb)

attribute [local instance] Functor.additive_of_preserves_binary_products

/-- The pullback of cohomology for an exact functor `pb`, a comparison `c` of free abelian sheaves
and an arrow `ψ : V ⟶ u.obj U` commutes with the connecting maps of a short exact sequence and its
image under `pb`. -/
@[reassoc]
lemma cohomologyPresheafδ_app_comp_pullback (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) {U : C} {V : D}
    (ψ : V ⟶ u.obj U) :
    (hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U) ≫ H'.pullback pb c S.X₁ n₁ ψ =
      H'.pullback pb c S.X₃ n₀ ψ ≫
        ((hS.map_of_exact pb).cohomologyPresheafδ n₀ n₁ h).app (Opposite.op V) := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, cohomologyPresheafδ_app_apply,
    cohomologyPresheafδ_app_apply, H'.pullback_eq_mapExtPrecomp, H'.pullback_eq_mapExtPrecomp,
    ← Ext.mapExactFunctor_extClass pb hS]
  -- `H'AddEquivExt` is the identity: it reads `x`, whose type `H'` is by definition an `Ext` group,
  -- as an extension. The maps `AddCommGrpCat.ofHom _` in the goal evaluate to `mapExtPrecomp`.
  exact pb.mapExtPrecomp_comp _ (S.X₃.H'AddEquivExt n₀ U x) hS.extClass h

/-- Pullback for an exact functor `pb`, a comparison `c` of free abelian sheaves and an arrow
`ψ : V ⟶ u.obj U`, followed by a morphism of short exact sequences, commutes with the connecting
maps. -/
lemma map_pullback_cohomologyPresheafδ {T : ShortComplex (Sheaf K AddCommGrpCat.{v})}
    (hT : T.ShortExact) (φ : S.map pb ⟶ T) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) {U : C} {V : D}
    (ψ : V ⟶ u.obj U) (x : S.X₃.H' n₀ U) :
    ((cohomologyPresheafFunctor K n₁).map φ.τ₁).app (Opposite.op V)
        (H'.pullback pb c S.X₁ n₁ ψ ((hS.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op U) x)) =
      (hT.cohomologyPresheafδ n₀ n₁ h).app (Opposite.op V)
        (((cohomologyPresheafFunctor K n₀).map φ.τ₃).app (Opposite.op V)
          (H'.pullback pb c S.X₃ n₀ ψ x)) :=
  (congrArg _ (ConcreteCategory.congr_hom
    (hS.cohomologyPresheafδ_app_comp_pullback pb c n₀ n₁ h ψ) x)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((hS.map_of_exact pb).cohomologyPresheafδ_naturality hT φ n₀ n₁ h) (Opposite.op V)) _).symm

end CategoryTheory.ShortComplex.ShortExact
