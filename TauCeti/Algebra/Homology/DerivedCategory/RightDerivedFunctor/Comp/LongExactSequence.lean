/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.Ext.Map.InjectiveResolution

/-!
# Exact functors and connecting morphisms of right derived functors

Let `F : C ⥤ D`, `G : D ⥤ D'`, `H : C ⥤ C'` and `F' : C' ⥤ D'` be additive functors of abelian
categories with an isomorphism `F ⋙ G ≅ H ⋙ F'`. Suppose that `C` and `C'` have enough injectives,
that `G` preserves homology, and that `H` is exact and preserves injective objects. Then
`CategoryTheory.Functor.rightDerivedCompIso` is an isomorphism `RⁿF ⋙ G ≅ H ⋙ RⁿF'` for every `n`.
This file shows that these isomorphisms are compatible with the following maps.

* `CategoryTheory.Functor.map_rightDerivedMapExt_comp_rightDerivedCompIso_hom_app`: for a class `α`
  in `Extⁿ(P, A)`, they identify the image under `G` of the map `F(P) ⟶ RⁿF(A)` given by `α` with
  the map `F'(H(P)) ⟶ RⁿF'(H(A))` given by `H(α)`. Here `C` and `C'` have small Ext groups.
* `CategoryTheory.Functor.map_rightDerivedδ_comp_rightDerivedCompIso_hom_app`: they commute
  with the connecting morphisms of a short exact sequence `S` in `C` and its image `H(S)`, without
  a sign.

## References

* [The Stacks Project, Lemma 13.16.6](https://stacks.math.columbia.edu/tag/05TE), for the
  connecting morphisms of right derived functors.
-/

public section

open CategoryTheory Category Abelian Limits

universe w w' v v₁ v' v₁' u u₁ u' u₁'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u₁} [Category.{v₁} D] [Abelian D]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [EnoughInjectives C']
  {D' : Type u₁'} [Category.{v₁'} D'] [Abelian D']
  (F : C ⥤ D) [F.Additive] (G : D ⥤ D') [G.Additive] [G.PreservesHomology]
  (H : C ⥤ C') [H.Additive] [H.PreservesInjectiveObjects] [PreservesFiniteLimits H]
  [PreservesFiniteColimits H]
  (F' : C' ⥤ D') [F'.Additive] (e : F ⋙ G ≅ H ⋙ F')

/-- The derived composition comparison is compatible with the action of Ext classes. Let
`F ⋙ G ≅ H ⋙ F'`, where `G` preserves homology and `H` is exact and preserves injective objects.
Then it identifies `G` of the map `F(P) ⟶ RⁿF(A)` given by a class `α` with the map
`F'(H(P)) ⟶ RⁿF'(H(A))` given by the image of `α` under `H`. -/
@[reassoc]
lemma map_rightDerivedMapExt_comp_rightDerivedCompIso_hom_app [HasExt.{w} C] [HasExt.{w'} C']
    {P A : C} {n : ℕ} (α : Ext.{w} P A n) :
    G.map (F.rightDerivedMapExt α) ≫ (F.rightDerivedCompIso G H F' e n).hom.app A =
      e.hom.app P ≫ F'.rightDerivedMapExt (α.mapExactFunctor H : Ext.{w'} _ _ n) := by
  let I := injectiveResolution A
  let J := H.mapInjectiveResolution I
  obtain ⟨x, hx, rfl⟩ := I.extMk_surjective α (n + 1) rfl
  have hx' : H.map x ≫ J.cocomplex.d n (n + 1) = 0 :=
    -- `J.cocomplex` is `(H.mapHomologicalComplex _).obj I.cocomplex` by definition.
    H.map_comp_mapHomologicalComplex_d hx
  have hα : ((I.extMk x (n + 1) rfl hx).mapExactFunctor H : Ext.{w'} _ _ n) =
      J.extMk (H.map x) (n + 1) rfl hx' := by
    rw [I.mapExactFunctor_extMk H J (𝟙 _) (by
      rw [HomologicalComplex.id_f]
      -- The cocomplex of `J` is `H` of that of `I` by definition.
      exact (comp_id _).trans (H.mapInjectiveResolution_ι_f_zero I).symm)]
    congr 1
    rw [HomologicalComplex.id_f]
    -- `J.cocomplex.X n` is `H.obj (I.cocomplex.X n)` by definition.
    exact comp_id _
  have h₁ := (Iso.eq_comp_inv _).mpr
    (F.rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom I x (n + 1) rfl hx)
  have h₂ := (Iso.eq_comp_inv _).mpr
    (F'.rightDerivedMapExt_extMk_comp_isoRightDerivedObj_hom J (H.map x) (n + 1) rfl hx')
  rw [hα, h₁, h₂, assoc, assoc]
  exact F.map_liftCycles_comp_rightDerivedCompIso_hom_app G H F' e I x (n + 1) rfl hx

/-- The theorem `map_rightDerivedδ_comp_rightDerivedCompIso_hom_app` for left exact `F`. -/
private lemma map_rightDerivedδ_comp_of_preservesFiniteLimits
    [PreservesFiniteLimits F]
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    G.map (F.rightDerivedδ hS n₀ n₁ h) ≫ (F.rightDerivedCompIso G H F' e n₁).hom.app S.X₁ =
      (F.rightDerivedCompIso G H F' e n₀).hom.app S.X₃ ≫
        F'.rightDerivedδ (hS.map_of_exact H) n₀ n₁ h := by
  have := HasExt.standard C
  have := HasExt.standard C'
  obtain ⟨P, α, _⟩ := F.exists_epi_rightDerivedMapExt S.X₃ n₀
  rw [← cancel_epi (G.map (F.rightDerivedMapExt α)), ← G.map_comp_assoc,
    ← rightDerivedMapExt_comp_extClass,
    map_rightDerivedMapExt_comp_rightDerivedCompIso_hom_app,
    map_rightDerivedMapExt_comp_rightDerivedCompIso_hom_app_assoc,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  -- `(S.map H).X₁` and `(S.map H).X₃` are `H.obj S.X₁` and `H.obj S.X₃`.
  exact congrArg (_ ≫ ·) (F'.rightDerivedMapExt_comp_extClass _ (hS.map_of_exact H) n₁ h)

/-- The derived composition comparison commutes with connecting morphisms. Let `F ⋙ G ≅ H ⋙ F'` for
additive functors, where `G` preserves homology and `H` is exact and preserves injective objects.
Then for a short exact sequence `S` in `C`, it carries `G` of the connecting morphism
`RⁿF(S.X₃) ⟶ Rⁿ⁺¹F(S.X₁)` of `S` to the connecting morphism of `H(S)` for `F'`. -/
@[reassoc]
theorem map_rightDerivedδ_comp_rightDerivedCompIso_hom_app
    {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    G.map (F.rightDerivedδ hS n₀ n₁ h) ≫ (F.rightDerivedCompIso G H F' e n₁).hom.app S.X₁ =
      (F.rightDerivedCompIso G H F' e n₀).hom.app S.X₃ ≫
        F'.rightDerivedδ (hS.map_of_exact H) n₀ n₁ h := by
  -- Compare `F` with the left exact functor `R⁰F`, and `F'` with `R⁰F'`.
  let e₀ := F.rightDerivedCompIso G H F' e 0
  have hc (n : ℕ) (X : C) : G.map ((F.toRightDerivedZero.rightDerived n).app X) ≫
      ((F.rightDerived 0).rightDerivedCompIso G H (F'.rightDerived 0) e₀ n).hom.app X =
      (F.rightDerivedCompIso G H F' e n).hom.app X ≫
        (F'.toRightDerivedZero.rightDerived n).app (H.obj X) := by
    simpa using congr_app (hcomp_comp_rightDerivedCompIso_hom e e₀ F.toRightDerivedZero (𝟙 G) (𝟙 H)
      F'.toRightDerivedZero (by
        ext X
        simpa using F.map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app G H F' e X) n) X
  have h₀ := (F.rightDerived 0)
    |>.map_rightDerivedδ_comp_of_preservesFiniteLimits G H
      (F'.rightDerived 0) e₀ hS n₀ n₁ h
  rw [← cancel_mono ((F'.toRightDerivedZero.rightDerived n₁).app (H.obj S.X₁)), assoc, assoc, ← hc,
    ← G.map_comp_assoc, ← rightDerivedδ_naturality_functor, G.map_comp_assoc, h₀, reassoc_of% hc]
  -- `(S.map H).X₁` and `(S.map H).X₃` are `H.obj S.X₁` and `H.obj S.X₃`.
  exact congrArg (_ ≫ ·) (rightDerivedδ_naturality_functor F'.toRightDerivedZero
    (hS.map_of_exact H) n₀ n₁ h)

end CategoryTheory.Functor
