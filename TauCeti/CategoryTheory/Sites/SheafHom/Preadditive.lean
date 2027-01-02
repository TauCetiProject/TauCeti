/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Sites.SheafHom
public import TauCeti.CategoryTheory.InvolutiveDual
import Mathlib.Algebra.Category.Grp.Limits

/-!
# The internal Hom of sheaves with values in a preadditive category

For presheaves `F` and `G` with values in a preadditive category, the local morphisms
`F|_U ⟶ G|_U` form an abelian group. So Mathlib's presheaf of types `presheafHom F G` underlies a
presheaf of abelian groups, which is a sheaf if `G` is a sheaf. For sheaves of abelian groups this
is the usual internal Hom `𝓗om(F, G)`, and there is an evaluation map into the double dual.

## Main definitions

* `CategoryTheory.preadditivePresheafHom`: the presheaf of abelian groups `U ↦ (F|_U ⟶ G|_U)`, as a
  functor of `F` and `G`.
* `CategoryTheory.preadditiveSheafHom`: the same functor for sheaves.
* `CategoryTheory.preadditivePresheafHomEval T` and `CategoryTheory.preadditiveSheafHomEval T`: the
  natural map `F ⟶ 𝓗om(𝓗om(F, T), T)` for presheaves and sheaves of abelian groups `F` and `T`.

## Main results

* `CategoryTheory.Presheaf.IsSheaf.preadditivePresheafHom`: the presheaf `U ↦ (F|_U ⟶ G|_U)` is a
  sheaf if `G` is a sheaf.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 1.15, for the sheaf
  `𝓗om(F, G)`.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), the proof of Proposition VII.1.6, for the use of the double dual.
-/

public section

universe w v v' u u'

open Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A] [Preadditive A]

-- The bodies of `preadditivePresheafHom` and `preadditiveSheafHom` are exposed because the
-- statements below apply their sections as natural transformations.
/-- The presheaf of abelian groups which sends `U` to the group of morphisms `F|_U ⟶ G|_U` between
the restrictions to `Over U`, as a functor of the presheaves `F` and `G`. Its underlying presheaf
of types is `presheafHom F G`. -/
@[expose, simps obj_obj_obj]
def preadditivePresheafHom :
    (Cᵒᵖ ⥤ A)ᵒᵖ ⥤ (Cᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{max u v v'} where
  obj F :=
    { obj G :=
        { obj U := .of ((Over.forget U.unop).op ⋙ F.unop ⟶ (Over.forget U.unop).op ⋙ G)
          map f := AddCommGrpCat.ofHom
            (AddMonoidHom.mk' ((presheafHom F.unop G).map f) fun _ _ ↦ rfl)
          map_id U := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦
            ConcreteCategory.congr_hom ((presheafHom F.unop G).map_id U) φ
          map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦
            ConcreteCategory.congr_hom ((presheafHom F.unop G).map_comp f g) φ }
      map β :=
        { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (· ≫ Functor.whiskerLeft _ β)
            fun _ _ ↦ Preadditive.add_comp ..) } }
  map α :=
    { app G :=
        { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (Functor.whiskerLeft _ α.unop ≫ ·)
            fun _ _ ↦ Preadditive.comp_add ..) } }

/-- The presheaf of types that underlies the internal Hom is `presheafHom F G`. -/
theorem preadditivePresheafHom_obj_obj_comp_forget (F G : Cᵒᵖ ⥤ A) :
    (preadditivePresheafHom.obj (op F)).obj G ⋙ forget AddCommGrpCat = presheafHom F G :=
  (rfl)

/-- Restriction along `f` of a local morphism `F|_U ⟶ G|_U`. -/
@[simp]
theorem preadditivePresheafHom_obj_obj_map_apply (F : (Cᵒᵖ ⥤ A)ᵒᵖ) (G : Cᵒᵖ ⥤ A) {U V : Cᵒᵖ}
    (f : U ⟶ V) (φ : (Over.forget U.unop).op ⋙ F.unop ⟶ (Over.forget U.unop).op ⋙ G) :
    ((preadditivePresheafHom.obj F).obj G).map f φ =
      Functor.whiskerLeft (Over.map f.unop).op φ :=
  (rfl)

/-- The internal Hom is covariant in the target by composition. -/
@[simp]
theorem preadditivePresheafHom_obj_map_app_apply (F : (Cᵒᵖ ⥤ A)ᵒᵖ) {G G' : Cᵒᵖ ⥤ A} (β : G ⟶ G')
    (U : Cᵒᵖ) (φ : (Over.forget U.unop).op ⋙ F.unop ⟶ (Over.forget U.unop).op ⋙ G) :
    ((preadditivePresheafHom.obj F).map β).app U φ =
      φ ≫ Functor.whiskerLeft (Over.forget U.unop).op β :=
  (rfl)

/-- The internal Hom is contravariant in the source by composition. -/
@[simp]
theorem preadditivePresheafHom_map_app_app_apply {F F' : (Cᵒᵖ ⥤ A)ᵒᵖ} (α : F ⟶ F') (G : Cᵒᵖ ⥤ A)
    (U : Cᵒᵖ) (φ : (Over.forget U.unop).op ⋙ F.unop ⟶ (Over.forget U.unop).op ⋙ G) :
    ((preadditivePresheafHom.map α).app G).app U φ =
      Functor.whiskerLeft (Over.forget U.unop).op α.unop ≫ φ :=
  (rfl)

instance (F : (Cᵒᵖ ⥤ A)ᵒᵖ) : (preadditivePresheafHom.obj F).Additive where
  map_add := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
    NatTrans.ext <| funext fun _ ↦ Preadditive.comp_add ..

instance (G : Cᵒᵖ ⥤ A) : (preadditivePresheafHom.flip.obj G).Additive where
  map_add := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
    NatTrans.ext <| funext fun _ ↦ Preadditive.add_comp ..

/-- The internal Hom into a sheaf is a sheaf. -/
theorem Presheaf.IsSheaf.preadditivePresheafHom (F : Cᵒᵖ ⥤ A) {G : Cᵒᵖ ⥤ A}
    (hG : Presheaf.IsSheaf J G) :
    Presheaf.IsSheaf J ((preadditivePresheafHom.obj (op F)).obj G) :=
  have := Limits.hasLimitsOfSizeShrink.{v, max u v, max u v', v'} AddCommGrpCat.{max u v v'}
  have := Limits.preservesLimitsOfSize_shrink.{max u v, v', v, max u v'}
    (forget AddCommGrpCat.{max u v v'})
  (Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat.{max u v v'})).2 (hG.hom F)

/-- The internal Hom `𝓗om(F, G)` of sheaves with values in a preadditive category, as a functor of
`F` and `G`. It is the sheaf of abelian groups which sends `U` to the group of morphisms
`F|_U ⟶ G|_U`. -/
@[expose, simps! obj_obj_obj]
def preadditiveSheafHom :
    (Sheaf J A)ᵒᵖ ⥤ Sheaf J A ⥤ Sheaf J AddCommGrpCat.{max u v v'} where
  obj F := ObjectProperty.lift _ (sheafToPresheaf J A ⋙ preadditivePresheafHom.obj (op F.unop.obj))
    fun G ↦ G.property.preadditivePresheafHom _
  map α :=
    { app G := ⟨(preadditivePresheafHom.map α.unop.hom.op).app G.obj⟩
      naturality _ _ β :=
        Sheaf.hom_ext ((preadditivePresheafHom.map α.unop.hom.op).naturality β.hom) }

/-- On morphisms of the target, the internal Hom of sheaves is that of presheaves. -/
@[simp]
theorem preadditiveSheafHom_obj_map_hom (F : (Sheaf J A)ᵒᵖ) {G G' : Sheaf J A} (β : G ⟶ G') :
    ((preadditiveSheafHom.obj F).map β).hom =
      (preadditivePresheafHom.obj (op F.unop.obj)).map β.hom :=
  (rfl)

/-- On morphisms of the source, the internal Hom of sheaves is that of presheaves. -/
@[simp]
theorem preadditiveSheafHom_map_app_hom {F F' : (Sheaf J A)ᵒᵖ} (α : F ⟶ F') (G : Sheaf J A) :
    ((preadditiveSheafHom.map α).app G).hom =
      (preadditivePresheafHom.map α.unop.hom.op).app G.obj :=
  (rfl)

-- This is not a simp lemma, because `simp` rewrites the type of its left side.
omit [Preadditive A] in
/-- Mathlib's isomorphism from the presheaf of types underlying `sheafHom F G` to `presheafHom F G`,
which underlies `preadditiveSheafHom`, sends a morphism of restricted sheaves to that of restricted
presheaves. -/
theorem sheafHom'Iso_hom_app_apply (F G : Sheaf J A) (U : Cᵒᵖ)
    (φ : (J.overPullback A U.unop).obj F ⟶ (J.overPullback A U.unop).obj G) :
    (sheafHom'Iso F G).hom.app U φ = φ.hom :=
  (rfl)

instance (F : (Sheaf J A)ᵒᵖ) : (preadditiveSheafHom.obj F).Additive where
  map_add := Sheaf.hom_ext (preadditivePresheafHom.obj (op F.unop.obj)).map_add

instance (G : Sheaf J A) : (preadditiveSheafHom.flip.obj G).Additive where
  map_add := Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ NatTrans.ext <| funext fun _ ↦ Preadditive.add_comp ..

section Eval

variable {F F' T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}}

-- The four lemmas on `evalSection` are the steps of the evaluation map of presheaves below: it is
-- additive and natural in the section and in the presheaf.
/-- Evaluation at a section `s` of `F` over `U`, as a local morphism from `𝓗om(F, T)` to `T`. -/
private def evalSection (F T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) {U : C} (s : F.obj (op U)) :
    (Over.forget U).op ⋙ (preadditivePresheafHom.obj (op F)).obj T ⟶ (Over.forget U).op ⋙ T where
  app V := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun φ : (Over.forget V.unop.left).op ⋙ F ⟶ (Over.forget V.unop.left).op ⋙ T ↦
      φ.app (op (Over.mk (𝟙 V.unop.left))) (F.map V.unop.hom.op s))
    fun _ _ ↦ rfl
  naturality V V' g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦ by
    have h₁ := ConcreteCategory.congr_hom (φ.naturality
      (Over.homMk g.unop.left : Over.mk g.unop.left ⟶ Over.mk (𝟙 _)).op) (F.map V.unop.hom.op s)
    have h₂ := ConcreteCategory.congr_hom (F.map_comp V.unop.hom.op g.unop.left.op) s
    rw [← op_comp, Over.w] at h₂
    exact (congrArg _ h₂).trans ((ConcreteCategory.congr_hom
      (presheafHom_map_app_op_mk_id g.unop.left φ) _).trans h₁)

private theorem evalSection_ext {U : C}
    {σ τ : (Over.forget U).op ⋙ (preadditivePresheafHom.obj (op F)).obj T ⟶ (Over.forget U).op ⋙ T}
    (h : ∀ (V : Over U) (φ : (Over.forget V.left).op ⋙ F ⟶ (Over.forget V.left).op ⋙ T),
      (σ.app (op V)).hom φ = (τ.app (op V)).hom φ) : σ = τ :=
  NatTrans.ext <| funext fun V ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext (h V.unop)

private theorem evalSection_add {U : C} (s t : F.obj (op U)) :
    evalSection F T (s + t) = evalSection F T s + evalSection F T t :=
  evalSection_ext fun V φ ↦
    (congrArg (φ.app (op (Over.mk (𝟙 V.left)))).hom (map_add (F.map V.hom.op).hom s t)).trans
      (map_add (φ.app (op (Over.mk (𝟙 V.left)))).hom _ _)

private theorem evalSection_map {U U' : C} (f : U' ⟶ U) (s : F.obj (op U)) :
    evalSection F T (F.map f.op s) = Functor.whiskerLeft (Over.map f).op (evalSection F T s) :=
  evalSection_ext fun V φ ↦ congrArg (φ.app (op (Over.mk (𝟙 V.left)))).hom
    (ConcreteCategory.congr_hom (F.map_comp f.op V.hom.op) s).symm

private theorem evalSection_app (α : F ⟶ F') {U : C} (s : F.obj (op U)) :
    evalSection F' T (α.app (op U) s) =
      Functor.whiskerLeft (Over.forget U).op ((preadditivePresheafHom.map α.op).app T) ≫
        evalSection F T s :=
  evalSection_ext fun V φ ↦ congrArg (φ.app (op (Over.mk (𝟙 V.left)))).hom
    (ConcreteCategory.congr_hom (α.naturality V.hom.op) s).symm

end Eval

/-- Evaluation into the double dual with respect to a presheaf of abelian groups `T`, as a natural
transformation `F ⟶ 𝓗om(𝓗om(F, T), T)`. It sends a section `s` to the map `φ ↦ φ(s)`. -/
def preadditivePresheafHomEval (T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) :
    𝟭 (Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) ⟶
      (preadditivePresheafHom.flip.obj T).rightOp ⋙ preadditivePresheafHom.flip.obj T where
  app F :=
    { app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (evalSection F T) evalSection_add)
      naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext (evalSection_map f.unop) }
  naturality _ _ α := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext (evalSection_app α)

-- This is not a simp lemma, because the index `op (Over.mk f)` is not in the form that `simp`
-- keeps.
/-- The value of the evaluation map: on `φ : F|_V ⟶ T|_V`, for `f : V ⟶ U`, the evaluation at a
section `s` over `U` is the value of `φ` at the restriction of `s` to `V`. -/
theorem preadditivePresheafHomEval_app_app_apply (F T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w})
    {U V : C} (f : V ⟶ U) (s : F.obj (op U))
    (φ : (Over.forget V).op ⋙ F ⟶ (Over.forget V).op ⋙ T) :
    NatTrans.app (((preadditivePresheafHomEval T).app F).app (op U) s) (op (Over.mk f)) φ =
      φ.app (op (Over.mk (𝟙 V))) (F.map f.op s) :=
  (rfl)

/-- Evaluation into the double dual with respect to a sheaf of abelian groups `T`, as a natural
transformation `F ⟶ 𝓗om(𝓗om(F, T), T)` of sheaves. -/
def preadditiveSheafHomEval (T : Sheaf J AddCommGrpCat.{max u v w}) :
    𝟭 (Sheaf J AddCommGrpCat.{max u v w}) ⟶
      (preadditiveSheafHom.flip.obj T).rightOp ⋙ preadditiveSheafHom.flip.obj T :=
  ObjectProperty.restrictDoubleDual (F := preadditivePresheafHom.flip.obj T.obj)
    (Presheaf.IsSheaf J) (fun X _ ↦ T.property.preadditivePresheafHom X.unop)
    (preadditivePresheafHomEval T.obj)

/-- The value of the evaluation map of sheaves, as in `preadditivePresheafHomEval_app_app_apply`. -/
theorem preadditiveSheafHomEval_app_hom_app_apply (F T : Sheaf J AddCommGrpCat.{max u v w})
    {U V : C} (f : V ⟶ U) (s : F.obj.obj (op U))
    (φ : (Over.forget V).op ⋙ F.obj ⟶ (Over.forget V).op ⋙ T.obj) :
    NatTrans.app (((preadditiveSheafHomEval T).app F).hom.app (op U) s) (op (Over.mk f)) φ =
      φ.app (op (Over.mk (𝟙 V))) (F.obj.map f.op s) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (ConcreteCategory.congr_hom (NatTrans.congr_app
    (ObjectProperty.restrictDoubleDual_app_hom (F := preadditivePresheafHom.flip.obj T.obj)
      (Presheaf.IsSheaf J) (fun X _ ↦ T.property.preadditivePresheafHom X.unop)
      (preadditivePresheafHomEval T.obj) F) (op U)) s) (op (Over.mk f))) φ).trans
    (preadditivePresheafHomEval_app_app_apply F.obj T.obj f s φ)

end CategoryTheory
