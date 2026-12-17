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

A functor `F` to abelian groups therefore preserves the coproduct of a family `X` exactly when
the additive map from the direct sum of the `F (X j)` to `F (∐ X)` is bijective
(`AddCommGrpCat.preservesColimit_discreteFunctor_iff_bijective`). Through the five lemma,
preservation of a coproduct passes to the middle term of an exact sequence of five such functors
(`AddCommGrpCat.preservesColimit_discreteFunctor_of_exact`), and it passes to retracts of
functors (`AddCommGrpCat.preservesColimit_discreteFunctor_of_retract`); this is how compactness is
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
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, f.naturality]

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

/-- A retract of a functor to abelian groups that preserves the coproduct of `X` preserves it
too. -/
theorem preservesColimit_discreteFunctor_of_retract {F G : S ⥤ AddCommGrpCat.{max v w}}
    (h : Retract F G) [PreservesColimit (Discrete.functor X) G] :
    PreservesColimit (Discrete.functor X) F := by
  classical
  have hG := (preservesColimit_discreteFunctor_iff_bijective X G).1 inferInstance
  have hri (Y : S) (y : F.obj Y) : (h.r.app Y).hom ((h.i.app Y).hom y) = y := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h.retract, NatTrans.id_app,
      ConcreteCategory.id_apply]
  have hi := comp_toAddMonoid_map_sigmaι X h.i
  have hr := comp_toAddMonoid_map_sigmaι X h.r
  rw [preservesColimit_discreteFunctor_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · -- The comparison for `G` detects equality after applying the split monomorphism `h.i`.
    refine (DirectSum.map_injective _).2 (fun j ↦ Function.LeftInverse.injective (hri (X j)))
      (hG.1 ?_)
    calc _ = (h.i.app (∐ X)).hom (DirectSum.toAddMonoid (fun j ↦ (F.map (Sigma.ι X j)).hom) x) :=
          (DFunLike.congr_fun hi x).symm
      _ = (h.i.app (∐ X)).hom (DirectSum.toAddMonoid (fun j ↦ (F.map (Sigma.ι X j)).hom) y) :=
          congrArg _ hxy
      _ = _ := DFunLike.congr_fun hi y
  · obtain ⟨w, hw⟩ := hG.2 ((h.i.app (∐ X)).hom z)
    refine ⟨DirectSum.map (fun j ↦ (h.r.app (X j)).hom) w, ?_⟩
    simpa [hw, hri] using congr($hr.symm w)

end Preserves

end AddCommGrpCat
