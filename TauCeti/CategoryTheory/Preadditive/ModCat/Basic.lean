/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic

import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Modules over a preadditive category

Let `C` be a preadditive category. A `C`-module is a contravariant additive functor
`Cᵒᵖ ⥤ AddCommGrpCat`, and `TauCeti.ModCat C := Cᵒᵖ ⥤+ AddCommGrpCat.{w}` is the category of
`C`-modules, the full subcategory of additive functors in `Cᵒᵖ ⥤ AddCommGrpCat.{w}`. Covariant
additive functors `C ⥤ AddCommGrpCat` are the objects of `ModCat Cᵒᵖ`. For a ring `A`, the category
`ModCat (SingleObj Aᵐᵒᵖ)` is the category of left `A`-modules.

The additive functors contain zero and are closed under kernels, cokernels, and the limits and
colimits of the target (`TauCeti/CategoryTheory/Preadditive/AdditiveFunctor.lean`). Mathlib's
`CategoryTheory/Abelian/Subcategory.lean` then makes `ModCat C` abelian, and it has every shape of
colimit that `AddCommGrpCat.{w}` has.

The representable functors `Hom(-, X)` form the Yoneda embedding `ModCat.yoneda : C ⥤ ModCat C`,
and they are projective by the Yoneda lemma. When `D` is linear over a ring `R`, so is the
category `D ⥤+ A` of additive functors into any preadditive `A`
(`CategoryTheory.AdditiveFunctor.sourceLinear`); in particular `ModCat D` is `R`-linear
([Mitchell, §11]). This structure is a scoped instance, not a global instance, since at `R = ℤ` it
agrees with the canonical action of the abelian groups `F ⟶ G` only propositionally. Finally,
finitely presented functors are additive, so `mod C` is a full subcategory of `ModCat C`.

## Main definitions

* `TauCeti.ModCat C`: the category `Cᵒᵖ ⥤+ AddCommGrpCat.{w}` of `C`-modules.
* `TauCeti.ModCat.yoneda C : C ⥤ ModCat C`: the Yoneda embedding `X ↦ Hom(-, X)`.
* `TauCeti.ModCat.yonedaHomEquiv`: the Yoneda lemma `(Hom(-, X) ⟶ M) ≃+ M(X)` for modules.
* `TauCeti.ModCat.ofFinitelyPresented C`: the fully faithful inclusion `mod C ⥤ ModCat C`.

## Main results

* `Abelian (ModCat C)` and `HasColimitsOfShape J (ModCat C)`, found by instance inference from
  the closure instances for additive functors and Mathlib's full-subcategory instances.
* `ModCat.isSeparating_yoneda`: representable modules separate morphisms in `ModCat.{v} C`,
  where `v` is the universe of the morphisms of `C`, by the Yoneda equivalence
  `ModCat.yonedaHomEquiv`.
* `Projective ((ModCat.yoneda C).obj X)`: representable modules are projective.
* `TauCeti.ModCat.projective_sigma_yoneda`: coproducts of representable modules indexed in the
  source category's morphism universe are projective.
* `TauCeti.ModCat.linear`: the scoped instance `Linear R (D ⥤+ AddCommGrpCat)` for an `R`-linear
  preadditive category `D`; after `open scoped TauCeti.ModCat`, specializing `D` to an opposite
  category gives `Linear R (ModCat D)`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §§3, 11.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The category `Mod C` of `C`-modules: the contravariant additive functors
`Cᵒᵖ ⥤+ AddCommGrpCat.{w}`. Covariant additive functors on `C` are the objects of `ModCat Cᵒᵖ`. -/
abbrev ModCat := Cᵒᵖ ⥤+ AddCommGrpCat.{w}

/-- `Mod C` is abelian: instance inference finds this from the closure instances for
additive functors. -/
noncomputable example : Abelian (ModCat.{w} C) := inferInstance

/-- `Mod C` has every shape of colimit that `AddCommGrpCat.{w}` has, again by inference. -/
example {J : Type*} [Category J] [HasColimitsOfShape J AddCommGrpCat.{w}] :
    HasColimitsOfShape J (ModCat.{w} C) :=
  inferInstance

namespace ModCat

/-- The Yoneda embedding `X ↦ Hom(-, X)` of `C` into `Mod C`: the lift of `preadditiveYoneda`
through the full subcategory of additive functors. It is fully faithful by the `ObjectProperty.lift`
instances, and `ObjectProperty.liftCompιIso` recovers `preadditiveYoneda`. -/
abbrev yoneda : C ⥤ ModCat.{v} C :=
  ObjectProperty.lift _ preadditiveYoneda fun _ ↦ (additiveFunctor_iff _).2 inferInstance

variable {C}

/-- **The Yoneda lemma for modules.** Evaluation at `𝟙 X` identifies the morphisms from the
representable module `Hom(-, X)` to a module `M` with the elements of `M` at `X`. -/
def yonedaHomEquiv {X : C} {M : ModCat.{v} C} :
    ((yoneda C).obj X ⟶ M) ≃+ M.obj.obj (op X) :=
  InducedCategory.homAddEquiv.trans preadditiveYonedaHomEquiv

/-- The Yoneda equivalence for modules evaluates a morphism at the representing identity. -/
theorem yonedaHomEquiv_apply {X : C} {M : ModCat.{v} C} (f : (yoneda C).obj X ⟶ M) :
    yonedaHomEquiv f = f.hom.app (op X) (𝟙 X) :=
  preadditiveYonedaHomEquiv_apply f.hom

/-- The inverse Yoneda equivalence for modules sends an arrow to its action on the given
element. -/
@[simp]
theorem yonedaHomEquiv_symm_hom_app_apply {X : C} {M : ModCat.{v} C} (x : M.obj.obj (op X))
    (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    dsimp% (yonedaHomEquiv.symm x).hom.app Y f = M.obj.map f.op x :=
  preadditiveYonedaHomEquiv_symm_app_apply x Y f

/-- The Yoneda equivalence for modules is natural in the target module. -/
theorem yonedaHomEquiv_comp {X : C} {M N : ModCat.{v} C} (f : (yoneda C).obj X ⟶ M)
    (g : M ⟶ N) : yonedaHomEquiv (f ≫ g) = g.hom.app (op X) (yonedaHomEquiv f) :=
  preadditiveYonedaHomEquiv_comp f.hom g.hom

/-- The representable modules separate morphisms of modules in `ModCat.{v} C`, where `v` is the
universe of the morphisms of `C`: the representables take values in `AddCommGrpCat.{v}`. An
element `x` of a module `F` at `X` is the value of `yonedaHomEquiv` on the morphism
`yonedaHomEquiv.symm x` out of the representable module at `X`, so two morphisms agreeing after
every such morphism agree on `x`. -/
theorem isSeparating_yoneda :
    (ObjectProperty.ofObj (yoneda C).obj).IsSeparating := by
  intro F G f g h
  apply ObjectProperty.hom_ext
  ext X x
  have hc (k : F ⟶ G) : k.hom.app X x = yonedaHomEquiv (yonedaHomEquiv.symm x ≫ k) := by
    rw [yonedaHomEquiv_comp, AddEquiv.apply_symm_apply]
  rw [hc f, hc g, h _ ⟨X.unop⟩ (yonedaHomEquiv.symm x)]

variable (C)

/-- **Representable modules are projective.** A morphism `Hom(-, X) ⟶ G` is an element of
`G(X)` by Yoneda, and it lifts along an epimorphism `F ⟶ G`, which is surjective at `X`. -/
instance (X : C) : Projective ((yoneda C).obj X) where
  factors {E F} g π _ := by
    have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have : Epi π.hom := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.map_epi π
    obtain ⟨s, hs⟩ := exists_comp_eq_preadditiveYoneda_obj_of_epi π.hom g.hom
    exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ hs⟩

variable {C} in
/-- A coproduct of representable modules indexed by a type in the morphism universe is
projective. -/
instance projective_sigma_yoneda {I : Type v} (X : I → C) :
    Projective (∐ fun i ↦ (yoneda C).obj (X i)) :=
  Projective.of_isColimit_cofan (coproductIsCoproduct _)

variable {C} in
/-- The inclusion into all functors sends a coproduct of representable modules to the coproduct
of the representable functors. -/
noncomputable def ιSigmaYonedaIso {I : Type*} [Small.{v} I] (X : I → C) :
    (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.obj (∐ fun i ↦ (yoneda C).obj (X i)) ≅
      ∐ fun i ↦ preadditiveYoneda.obj (X i) :=
  PreservesCoproduct.iso (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι _ ≪≫
    Sigma.mapIso fun i ↦ ((additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).liftCompιIso preadditiveYoneda
      fun _ ↦ (additiveFunctor_iff _).2 inferInstance).app (X i)

variable {C} in
/-- The coproduct comparison sends each module coproduct injection to the corresponding
representable functor coproduct injection. -/
@[reassoc (attr := simp↓)]
lemma map_ι_comp_ιSigmaYonedaIso_hom {I : Type*} [Small.{v} I] (X : I → C) (i : I) :
    (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.map
        (Sigma.ι (fun j ↦ (yoneda C).obj (X j)) i) ≫ (ιSigmaYonedaIso X).hom =
      Sigma.ι (fun j ↦ preadditiveYoneda.obj (X j)) i := by
  let G := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  let Y := fun j ↦ (yoneda C).obj (X j)
  have hι : G.map (Sigma.ι Y i) ≫ (PreservesCoproduct.iso G Y).hom =
      Sigma.ι (G.obj ∘ Y) i := by
    rw [← Iso.eq_comp_inv, PreservesCoproduct.iso_inv]
    exact (ι_comp_sigmaComparison G Y i).symm
  rw [ιSigmaYonedaIso, Iso.trans_hom, ← Category.assoc, hι, Sigma.ι_mapIso_hom]
  exact Category.id_comp _

end ModCat

section Linear

variable {D : Type*} [Category* D] [Preadditive D]

namespace ModCat

/-- **Additive functors into abelian groups out of an `R`-linear category are `R`-linear**, with
the structure `AdditiveFunctor.sourceLinear R`. This is a scoped instance; use
`open scoped TauCeti.ModCat` to get it. It is scoped because at `R = ℤ` it competes with
Mathlib's `preadditiveIntLinear`: the two actions agree only propositionally
(`AdditiveFunctor.sourceLinear_smul_int`), not definitionally. Its low priority makes
`preadditiveIntLinear` win at `ℤ` when the scope is open. -/
scoped instance (priority := low) linear (R : Type*) [Ring R] [Linear R D] :
    Linear R (D ⥤+ AddCommGrpCat.{w}) :=
  AdditiveFunctor.sourceLinear R

end ModCat

open scoped TauCeti.ModCat in
/-- **`Mod D` is `R`-linear** when `D` is, once the scope `TauCeti.ModCat` is open: specialize
the scoped instance `ModCat.linear` to the source `Dᵒᵖ`. -/
example (R : Type*) [Ring R] [Linear R D] : Linear R (ModCat.{w} D) := inferInstance

end Linear

namespace ModCat

/-- The inclusion `mod C ⥤ Mod C` of finitely presented functors into all modules. It is fully
faithful by `ObjectProperty.fullyFaithfulιOfLE`, and `ObjectProperty.liftCompιOfLEIso` identifies
`modYoneda ⋙ ofFinitelyPresented C` with `ModCat.yoneda C`. -/
abbrev ofFinitelyPresented : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ ModCat.{v} C :=
  ObjectProperty.ιOfLE (isFinitelyPresentedFunctor_le_additiveFunctor C)

end ModCat

end TauCeti
