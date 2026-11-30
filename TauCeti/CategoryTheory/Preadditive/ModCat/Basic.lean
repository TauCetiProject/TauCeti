/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Generator.Basic
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.Preadditive.Opposite

/-!
# Modules over a preadditive category

Let `C` be a preadditive category. A `C`-module is a contravariant additive functor
`Cᵒᵖ ⥤ AddCommGrpCat`, and `TauCeti.ModCat C := Cᵒᵖ ⥤+ AddCommGrpCat.{w}` is the category of
`C`-modules, the full subcategory of additive functors in `Cᵒᵖ ⥤ AddCommGrpCat.{w}`. Covariant
additive functors `C ⥤ AddCommGrpCat` are the objects of `ModCat Cᵒᵖ`. For a ring `A`, the category
`ModCat (SingleObj Aᵐᵒᵖ)` is the category of left `A`-modules.

The additive functors contain zero and are closed under kernels, cokernels, and the limits and
colimits of the target (`TauCeti/CategoryTheory/Preadditive/AdditiveFunctor/Basic.lean`). Mathlib's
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
* `TauCeti.ModCat.opOpEquiv C`: the equivalence between modules over `C` and its double opposite.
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

/-- Finite products in the abelian category of additive modules are biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (ModCat.{w} C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Precomposition with `unopUnop` identifies modules over `C` and `Cᵒᵖᵒᵖ`, by applying
`Equivalence.additiveCongrLeft` to the double-opposite equivalence. The reindexed module at
`op (op X)` has the same underlying group as the original module at `X : Cᵒᵖ`. -/
abbrev opOpEquiv : ModCat.{w} C ≌ ModCat.{w} Cᵒᵖᵒᵖ :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft

/-- The underlying functor of a module reindexed to the double opposite is obtained by
precomposition with `unopUnop`. -/
@[simp]
lemma opOpEquiv_functor_obj_obj (F : ModCat.{w} C) :
    ((opOpEquiv C).functor.obj F).obj = unopUnop Cᵒᵖ ⋙ F.obj :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft_functor_obj_obj F

/-- Reindexing a module morphism to the double opposite whiskers its underlying natural
transformation by `unopUnop`. -/
@[simp]
lemma opOpEquiv_functor_map_hom {F F' : ModCat.{w} C} (f : F ⟶ F') :
    ((opOpEquiv C).functor.map f).hom = Functor.whiskerLeft (unopUnop Cᵒᵖ) f.hom :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft_functor_map_hom f

/-- A morphism of `Cᵒᵖ` acts on the reindexed module at `op (op X)` as it acts on the original
module at `X`. -/
@[simp]
lemma opOpEquiv_obj_map_apply {C : Type u} [Category.{v} C] [Preadditive C]
    (F : ModCat.{w} C) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (y : ((opOpEquiv C).functor.obj F).obj.obj (op (op X))) :
    ((opOpEquiv C).functor.obj F).obj.map f.op.op y = F.obj.map f y := by
  -- The type of `y` depends on the reindexed functor, so use its definitional equality with
  -- `unopUnop Cᵒᵖ ⋙ F.obj` (see `opOpEquiv_functor_obj_obj`).
  change (unopUnop Cᵒᵖ ⋙ F.obj).map f.op.op y = _
  rw [Functor.comp_map, unopUnop_map, Quiver.Hom.unop_op, Quiver.Hom.unop_op]

/-- The reindexed module morphism acts at `op (op X)` as the original morphism acts at `X`. -/
@[simp]
lemma opOpEquiv_map_hom_app_apply {C : Type u} [Category.{v} C] [Preadditive C]
    {F F' : ModCat.{w} C} (f : F ⟶ F') (X : Cᵒᵖ)
    (y : ((opOpEquiv C).functor.obj F).obj.obj (op (op X))) :
    ((opOpEquiv C).functor.map f).hom.app (op (op X)) y = f.hom.app X y :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (opOpEquiv_functor_map_hom C f) _) y).trans
    (ConcreteCategory.congr_hom (Functor.whiskerLeft_app (unopUnop Cᵒᵖ) f.hom _) y)

/-- The inverse reindexing of a module precomposes its underlying functor with `opOp`. -/
@[simp]
lemma opOpEquiv_inverse_obj_obj (F : ModCat.{w} Cᵒᵖᵒᵖ) :
    ((opOpEquiv C).inverse.obj F).obj = opOp Cᵒᵖ ⋙ F.obj :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft_inverse_obj_obj F

/-- The inverse reindexing of a module morphism whiskers its underlying natural transformation
by `opOp`. -/
@[simp]
lemma opOpEquiv_inverse_map_hom {F F' : ModCat.{w} Cᵒᵖᵒᵖ} (f : F ⟶ F') :
    ((opOpEquiv C).inverse.map f).hom = Functor.whiskerLeft (opOp Cᵒᵖ) f.hom :=
  (opOpEquivalence Cᵒᵖ).symm.additiveCongrLeft_inverse_map_hom f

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
