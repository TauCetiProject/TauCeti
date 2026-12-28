/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.Algebra.DirectSum.Exact

/-!
# Coproducts of abelian groups

`AddCommGrpCat.directSumCofanIsColimit` exhibits the direct sum with the inclusions
`DirectSum.of` as a coproduct. It transports Mathlib's `ModuleCat.coproductCoconeIsColimit`
along the equivalence from integer modules to abelian groups. Maps out of the coproduct
are given by `DirectSum.toAddMonoid`, and componentwise maps by `DirectSum.map`.

For a functor to abelian groups preserving zero morphisms, the coproduct projections recover
the coordinates of the comparison map, which is therefore injective.

A functor `F` to abelian groups therefore preserves the coproduct of a family `X` exactly when
the additive map from the direct sum of the `F (X j)` to `F (∐ X)` is bijective
(`AddCommGrpCat.preservesColimit_discreteFunctor_iff_bijective`). Through the five lemma,
preservation of a coproduct passes to the middle term of an exact sequence of five such functors
(`AddCommGrpCat.preservesColimit_discreteFunctor_of_exact`); this is how compactness is
propagated along the long exact Hom sequences of distinguished triangles.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum

namespace AddCommGrpCat

universe v w

variable {ι : Type v} [DecidableEq ι] (A : ι → AddCommGrpCat.{max v w})

/-- The cofan of canonical inclusions of abelian groups into their direct sum. -/
abbrev directSumCofan : Cofan A :=
  Cofan.mk (of (⨁ i, A i)) fun i ↦ ofHom (DirectSum.of (fun j ↦ A j) i)

/-- The direct sum is a coproduct in the category of abelian groups. -/
noncomputable def directSumCofanIsColimit : IsColimit (directSumCofan A) := by
  let M := fun i ↦ ModuleCat.of ℤ (A i)
  refine IsColimit.ofIsoColimit (isColimitCofanMkObjOfIsColimit
    (forget₂ (ModuleCat ℤ) AddCommGrpCat) M _ (ModuleCat.coproductCoconeIsColimit M))
      (Cofan.ext (Iso.refl _) fun i ↦ ?_)
  rw [Iso.refl_hom, Category.comp_id, cofan_mk_inj, ModuleCat.forget₂_map]
  exact hom_ext (AddMonoidHom.ext (DirectSum.lof_eq_of ℤ ι (fun j ↦ A j) i))

/-- The induced map to the vertex of a cofan is the additive map extending its legs. -/
@[simp]
lemma directSumCofanIsColimit_desc (s : Cofan A) :
    (directSumCofanIsColimit A).desc s = ofHom (DirectSum.toAddMonoid fun i ↦ (s.inj i).hom) := by
  refine (directSumCofanIsColimit A).hom_ext fun ⟨i⟩ ↦ ?_
  rw [IsColimit.fac]
  refine hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  simp [directSumCofan, Cofan.inj, DirectSum.toAddMonoid_of]

/-- The coproduct map of a family of additive morphisms acts componentwise on direct sums. -/
@[simp]
lemma directSumCofanIsColimit_map {A B : ι → AddCommGrpCat.{max v w}} (φ : ∀ i, A i ⟶ B i) :
    (directSumCofanIsColimit A).map (directSumCofan B) (Discrete.natTrans fun i ↦ φ i.as) =
      ofHom (DirectSum.map fun i ↦ (φ i).hom) := by
  refine (directSumCofanIsColimit A).hom_ext fun ⟨i⟩ ↦ ?_
  rw [IsColimit.ι_map]
  refine hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  simp [directSumCofan, DirectSum.map_of]

section Preserves

variable {S : Type*} [Category* S] {J : Type v} (X : J → S) [HasCoproduct X]

/-- Applying the functor to a coproduct projection recovers the corresponding coordinate. -/
@[simp]
theorem map_π_toAddMonoid [HasZeroMorphisms S] [DecidableEq J]
    (F : S ⥤ AddCommGrpCat.{w}) [F.PreservesZeroMorphisms]
    (i : J) (z : ⨁ j, F.obj (X j)) :
    (F.map (Sigma.π X i)).hom
      (DirectSum.toAddMonoid (fun j ↦ (F.map (Sigma.ι X j)).hom) z) = z i := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | of j a =>
    rw [DirectSum.toAddMonoid_of, ← AddCommGrpCat.comp_apply, ← F.map_comp]
    by_cases h : j = i
    · subst j
      simp
    · simp [Sigma.ι_π_of_ne X h, DirectSum.of_apply, h]

/-- The comparison is injective because its coordinates recover the original family. -/
theorem toAddMonoid_map_sigmaι_injective [HasZeroMorphisms S] [DecidableEq J]
    (F : S ⥤ AddCommGrpCat.{w}) [F.PreservesZeroMorphisms] :
    Function.Injective (DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι X j)).hom) := by
  intro a b h
  exact DFinsupp.ext fun i ↦ by
    rw [← map_π_toAddMonoid X F i a, ← map_π_toAddMonoid X F i b, h]

/-- A functor to abelian groups preserves the coproduct of `X` exactly when the additive map from
the direct sum of the groups `F (X j)` to `F (∐ X)`, given on each summand by `F` of the
coproduct inclusion, is bijective. -/
theorem preservesColimit_discreteFunctor_iff_bijective [DecidableEq J]
    (F : S ⥤ AddCommGrpCat.{max v w}) :
    PreservesColimit (Discrete.functor X) F ↔
      Function.Bijective (DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι X j)).hom) := by
  let c : Cofan fun j ↦ F.obj (X j) := Cofan.mk (F.obj (∐ X)) fun j ↦ F.map (Sigma.ι X j)
  have hc : (directSumCofanIsColimit fun j ↦ F.obj (X j)).desc c =
      ofHom (DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι X j)).hom) := by
    simp [c]
  -- `ofHom g` has underlying function `g`, so its bijectivity is that of `g`.
  refine Iff.trans ?_ (ConcreteCategory.isIso_iff_bijective
    (ofHom (DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι X j)).hom)))
  rw [← hc, ← IsColimit.nonempty_isColimit_iff_isIso_desc]
  refine ⟨fun _ ↦ ⟨isColimitMapCoconeCofanMkEquiv F X _
      (isColimitOfPreserves F (coproductIsCoproduct X))⟩, fun ⟨h⟩ ↦ ?_⟩
  exact preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
    ((isColimitMapCoconeCofanMkEquiv F X _).symm h)

/-- The comparison maps from direct sums commute with the maps induced by a natural
transformation. -/
private lemma comp_toAddMonoid_map_sigmaι [DecidableEq J] {F G : S ⥤ AddCommGrpCat.{max v w}}
    (f : F ⟶ G) :
    (f.app (∐ X)).hom.comp (DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι X j)).hom) =
      (DirectSum.toAddMonoid fun j ↦ (G.map (Sigma.ι X j)).hom).comp
        (DirectSum.map fun j ↦ (f.app (X j)).hom) := by
  refine DirectSum.addHom_ext fun j y ↦ ?_
  simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.toAddMonoid_of]
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, f.naturality]

/-- **Coproduct preservation and the five lemma.** For an exact sequence of five functors to
abelian groups, exact at every object, if the outer four functors preserve the coproduct of `X`,
then so does the middle one. -/
theorem preservesColimit_discreteFunctor_of_exact
    {F₁ F₂ F₃ F₄ F₅ : S ⥤ AddCommGrpCat.{max v w}}
    (f₁ : F₁ ⟶ F₂) (f₂ : F₂ ⟶ F₃) (f₃ : F₃ ⟶ F₄) (f₄ : F₄ ⟶ F₅)
    (h₁ : ∀ Y, Function.Exact (f₁.app Y).hom (f₂.app Y).hom)
    (h₂ : ∀ Y, Function.Exact (f₂.app Y).hom (f₃.app Y).hom)
    (h₃ : ∀ Y, Function.Exact (f₃.app Y).hom (f₄.app Y).hom)
    [PreservesColimit (Discrete.functor X) F₁] [PreservesColimit (Discrete.functor X) F₂]
    [PreservesColimit (Discrete.functor X) F₄] [PreservesColimit (Discrete.functor X) F₅] :
    PreservesColimit (Discrete.functor X) F₃ := by
  classical
  have hb {F : S ⥤ AddCommGrpCat.{max v w}} [PreservesColimit (Discrete.functor X) F] :=
    (preservesColimit_discreteFunctor_iff_bijective X F).1 inferInstance
  rw [preservesColimit_discreteFunctor_iff_bijective]
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (DirectSum.map fun j ↦ (f₁.app (X j)).hom) (DirectSum.map fun j ↦ (f₂.app (X j)).hom)
    (DirectSum.map fun j ↦ (f₃.app (X j)).hom) (DirectSum.map fun j ↦ (f₄.app (X j)).hom)
    (f₁.app (∐ X)).hom (f₂.app (∐ X)).hom (f₃.app (∐ X)).hom (f₄.app (∐ X)).hom
    _ _ _ _ _ (comp_toAddMonoid_map_sigmaι X f₁) (comp_toAddMonoid_map_sigmaι X f₂)
    (comp_toAddMonoid_map_sigmaι X f₃) (comp_toAddMonoid_map_sigmaι X f₄)
    (DirectSum.exact_map_iff.2 fun _ ↦ h₁ _) (DirectSum.exact_map_iff.2 fun _ ↦ h₂ _)
    (DirectSum.exact_map_iff.2 fun _ ↦ h₃ _) (h₁ _) (h₂ _) (h₃ _)
    (hb (F := F₁)).2 hb hb (hb (F := F₅)).1

end Preserves

end AddCommGrpCat
