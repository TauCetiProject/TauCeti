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

* `CategoryTheory.preadditivePresheafHomObj F G`: the presheaf of abelian groups
  `U ↦ (F|_U ⟶ G|_U)`.
* `CategoryTheory.preadditivePresheafHom`: the same presheaf, as a functor of `F` and `G`.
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

-- The bodies of the three definitions of the internal Hom are exposed because the statements below
-- apply its sections as natural transformations.
-- This is a separate definition, so that Lean can compare the types of the evaluation maps below
-- without unfolding them to presheaves of morphisms. With these fields written directly in
-- `preadditivePresheafHom`, the statement of `preadditiveSheafHomEval_app_hom` is very slow to
-- check.
/-- The presheaf of abelian groups `U ↦ (F|_U ⟶ G|_U)`, for two presheaves `F` and `G`. This is the
value of the functor `preadditivePresheafHom`, see `preadditivePresheafHom_obj_obj`. -/
@[expose]
def preadditivePresheafHomObj (F G : Cᵒᵖ ⥤ A) : Cᵒᵖ ⥤ AddCommGrpCat.{max u v v'} where
  obj U := .of ((Over.forget U.unop).op ⋙ F ⟶ (Over.forget U.unop).op ⋙ G)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk' ((presheafHom F G).map f) fun _ _ ↦ rfl)
  map_id U := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦
    ConcreteCategory.congr_hom ((presheafHom F G).map_id U) φ
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦
    ConcreteCategory.congr_hom ((presheafHom F G).map_comp f g) φ

/-- The presheaf of abelian groups which sends `U` to the group of morphisms `F|_U ⟶ G|_U` between
the restrictions to `Over U`, as a functor of the presheaves `F` and `G`. Its underlying presheaf
of types is `presheafHom F G`. -/
@[expose, simps! obj_obj_obj]
def preadditivePresheafHom :
    (Cᵒᵖ ⥤ A)ᵒᵖ ⥤ (Cᵒᵖ ⥤ A) ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{max u v v'} where
  obj F :=
    { obj G := preadditivePresheafHomObj F.unop G
      map β :=
        { app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (· ≫ Functor.whiskerLeft _ β)
            fun _ _ ↦ Preadditive.add_comp ..)
          naturality _ _ _ := rfl }
      map_id _ := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun φ : (Over.forget _).op ⋙ F.unop ⟶ _ ↦ Category.comp_id φ
      map_comp β γ := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun φ : (Over.forget _).op ⋙ F.unop ⟶ _ ↦
          (Category.assoc φ (Functor.whiskerLeft _ β) (Functor.whiskerLeft _ γ)).symm }
  map α :=
    { app _ :=
        { app _ := AddCommGrpCat.ofHom (AddMonoidHom.mk' (Functor.whiskerLeft _ α.unop ≫ ·)
            fun _ _ ↦ Preadditive.comp_add ..)
          naturality _ _ _ := rfl }
      naturality G _ β := NatTrans.ext <| funext fun U ↦ AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun φ : (Over.forget U.unop).op ⋙ _ ⟶ (Over.forget U.unop).op ⋙ G ↦
          (Category.assoc (Functor.whiskerLeft _ α.unop) φ (Functor.whiskerLeft _ β)).symm }
  map_id F := NatTrans.ext <| funext fun G ↦ NatTrans.ext <| funext fun U ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext
      fun φ : (Over.forget U.unop).op ⋙ F.unop ⟶ (Over.forget U.unop).op ⋙ G ↦ Category.id_comp φ
  map_comp α γ := NatTrans.ext <| funext fun _ ↦ NatTrans.ext <| funext fun _ ↦
    AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun φ ↦
      Category.assoc (Functor.whiskerLeft _ γ.unop) (Functor.whiskerLeft _ α.unop) φ

/-- The values of the functor `preadditivePresheafHom` are the presheaves
`preadditivePresheafHomObj`. -/
theorem preadditivePresheafHom_obj_obj (F : (Cᵒᵖ ⥤ A)ᵒᵖ) (G : Cᵒᵖ ⥤ A) :
    (preadditivePresheafHom.obj F).obj G = preadditivePresheafHomObj F.unop G :=
  (rfl)

/-- The presheaf of types that underlies the internal Hom is `presheafHom F G`. -/
theorem preadditivePresheafHom_obj_obj_comp_forget (F G : Cᵒᵖ ⥤ A) :
    (preadditivePresheafHom.obj (op F)).obj G ⋙ forget AddCommGrpCat = presheafHom F G :=
  (rfl)

/-- Restriction along `f` of a local morphism `F|_U ⟶ G|_U`. -/
@[simp]
theorem preadditivePresheafHom_obj_obj_map_apply (F : (Cᵒᵖ ⥤ A)ᵒᵖ) (G : Cᵒᵖ ⥤ A) {U V : Cᵒᵖ}
    (f : U ⟶ V) (φ : ((preadditivePresheafHom.obj F).obj G).obj U) :
    ((preadditivePresheafHom.obj F).obj G).map f φ =
      Functor.whiskerLeft (Over.map f.unop).op φ :=
  (rfl)

/-- The internal Hom is covariant in the target by composition. -/
@[simp]
theorem preadditivePresheafHom_obj_map_app_apply (F : (Cᵒᵖ ⥤ A)ᵒᵖ) {G G' : Cᵒᵖ ⥤ A} (β : G ⟶ G')
    (U : Cᵒᵖ) (φ : ((preadditivePresheafHom.obj F).obj G).obj U) :
    ((preadditivePresheafHom.obj F).map β).app U φ =
      φ ≫ Functor.whiskerLeft (Over.forget U.unop).op β :=
  (rfl)

/-- The internal Hom is contravariant in the source by composition. -/
@[simp]
theorem preadditivePresheafHom_map_app_app_apply {F F' : (Cᵒᵖ ⥤ A)ᵒᵖ} (α : F ⟶ F') (G : Cᵒᵖ ⥤ A)
    (U : Cᵒᵖ) (φ : ((preadditivePresheafHom.obj F).obj G).obj U) :
    ((preadditivePresheafHom.map α).app G).app U φ =
      Functor.whiskerLeft (Over.forget U.unop).op α.unop ≫ φ :=
  (rfl)

instance (F : (Cᵒᵖ ⥤ A)ᵒᵖ) : (preadditivePresheafHom.obj F).Additive where
  map_add {G G' β β'} := NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
    rw [NatTrans.app_add, AddCommGrpCat.hom_add_apply, preadditivePresheafHom_obj_map_app_apply,
      preadditivePresheafHom_obj_map_app_apply, preadditivePresheafHom_obj_map_app_apply]
    exact Preadditive.comp_add _ _ _ φ (Functor.whiskerLeft _ β) (Functor.whiskerLeft _ β')

instance (G : Cᵒᵖ ⥤ A) : (preadditivePresheafHom.flip.obj G).Additive where
  map_add {F F' α α'} := NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _
    fun φ : ((preadditivePresheafHom.obj F).obj G).obj U ↦ by
      rw [NatTrans.app_add, AddCommGrpCat.hom_add_apply]
      simp only [Functor.flip_obj_obj, Functor.flip_obj_map,
        preadditivePresheafHom_map_app_app_apply]
      exact Preadditive.add_comp _ _ _ (Functor.whiskerLeft _ α.unop)
        (Functor.whiskerLeft _ α'.unop) φ

/-- The internal Hom into a sheaf is a sheaf. -/
theorem Presheaf.IsSheaf.preadditivePresheafHom (F : Cᵒᵖ ⥤ A) {G : Cᵒᵖ ⥤ A}
    (hG : Presheaf.IsSheaf J G) :
    Presheaf.IsSheaf J ((preadditivePresheafHom.obj (op F)).obj G) :=
  have := Limits.hasLimitsOfSizeShrink.{v, max u v, max u v', v'} AddCommGrpCat.{max u v v'}
  have := Limits.preservesLimitsOfSize_shrink.{max u v, v', v, max u v'}
    (forget AddCommGrpCat.{max u v v'})
  (Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat.{max u v v'})).2 <| by
    rw [preadditivePresheafHom_obj_obj_comp_forget]
    exact hG.hom F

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
  map_add {_ _ α α'} := Sheaf.hom_ext <| (preadditivePresheafHom.flip.obj G.obj).map_add
    (f := α.unop.hom.op) (g := α'.unop.hom.op)

section Eval

variable {F F' T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}}

/-- Restriction of a local morphism `φ : F|_U ⟶ T|_U` along `f : V ⟶ U` commutes with taking the
value at the largest open object: the value of `φ` at `s`, restricted to `V`, is the value of
`φ|_V` at the restriction of `s`. -/
private theorem map_app_mk_id_apply {U V : C} (f : V ⟶ U)
    (φ : (Over.forget U).op ⋙ F ⟶ (Over.forget U).op ⋙ T) (s : F.obj (op U)) :
    T.map f.op (φ.app (op (Over.mk (𝟙 U))) s) =
      NatTrans.app (((preadditivePresheafHom.obj (op F)).obj T).map f.op φ)
        (op (Over.mk (𝟙 V))) (F.map f.op s) := by
  -- `h₁` is the naturality of `φ` for the morphism `f : Over.mk f ⟶ Over.mk (𝟙 U)`.
  have h₁ := ConcreteCategory.congr_hom (φ.naturality
    (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 U)).op) s
  -- `h₂` says that `φ|_V` at `Over.mk (𝟙 V)` is `φ` at `Over.mk f`. It is stated for `presheafHom`,
  -- whose restriction maps are by definition those of `preadditivePresheafHom`.
  have h₂ := ConcreteCategory.congr_hom (presheafHom_map_app_op_mk_id f φ) (F.map f.op s)
  exact h₁.symm.trans h₂.symm

-- The lemmas on `evalSection` are the steps of the evaluation map of presheaves below. They give
-- its value and show that it is additive and natural in the section and in the presheaf.
/-- Evaluation at a section `s` of `F` over `U`, as a local morphism from `𝓗om(F, T)` to `T`. -/
private def evalSection (F T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w}) {U : C} (s : F.obj (op U)) :
    (Over.forget U).op ⋙ (preadditivePresheafHom.obj (op F)).obj T ⟶ (Over.forget U).op ⋙ T where
  app V := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun φ : (Over.forget V.unop.left).op ⋙ F ⟶ (Over.forget V.unop.left).op ⋙ T ↦
      φ.app (op (Over.mk (𝟙 V.unop.left))) (F.map V.unop.hom.op s))
    fun _ _ ↦ rfl
  naturality V V' g := ConcreteCategory.hom_ext _ _ fun φ ↦ by
    have h : F.map V'.unop.hom.op s = F.map g.unop.left.op (F.map V.unop.hom.op s) := by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, Over.w]
    refine Eq.trans ?_ (map_app_mk_id_apply g.unop.left φ (F.map V.unop.hom.op s)).symm
    rw [← h]
    -- What remains are the values of the two composites and of the bundled homomorphisms.
    rfl

/-- The value of `evalSection F T s` at `φ : F|_V ⟶ T|_V` is the value of `φ` at the restriction of
`s` to `V`. -/
private theorem evalSection_app_apply {U : C} (s : F.obj (op U)) (V : Over U)
    (φ : ((preadditivePresheafHom.obj (op F)).obj T).obj (op V.left)) :
    (evalSection F T s).app (op V) φ =
      NatTrans.app φ (op (Over.mk (𝟙 V.left))) (F.map V.hom.op s) :=
  (rfl)

private theorem evalSection_ext {U : C}
    {σ τ : (Over.forget U).op ⋙ (preadditivePresheafHom.obj (op F)).obj T ⟶ (Over.forget U).op ⋙ T}
    (h : ∀ (V : Over U) (φ : ((preadditivePresheafHom.obj (op F)).obj T).obj (op V.left)),
      σ.app (op V) φ = τ.app (op V) φ) : σ = τ :=
  NatTrans.ext <| funext fun V ↦ ConcreteCategory.hom_ext _ _ (h V.unop)

private theorem evalSection_add {U : C} (s t : F.obj (op U)) :
    evalSection F T (s + t) = evalSection F T s + evalSection F T t :=
  evalSection_ext fun V φ ↦ by
    refine Eq.trans ?_ (AddCommGrpCat.hom_add_apply _ _ _).symm
    simp only [evalSection_app_apply, map_add]

private theorem evalSection_map {U U' : C} (f : U' ⟶ U) (s : F.obj (op U)) :
    evalSection F T (F.map f.op s) = Functor.whiskerLeft (Over.map f).op (evalSection F T s) :=
  evalSection_ext fun V φ ↦ by
    refine Eq.trans ?_ (evalSection_app_apply s ((Over.map f).obj V) φ).symm
    rw [evalSection_app_apply, Over.map_obj_hom, op_comp, F.map_comp, ConcreteCategory.comp_apply]
    -- What remains is that `(Over.map f).obj V` and `V` have the same object of `C`.
    rfl

private theorem evalSection_naturality (α : F ⟶ F') {U : C} (s : F.obj (op U)) :
    evalSection F' T (α.app (op U) s) =
      Functor.whiskerLeft (Over.forget U).op ((preadditivePresheafHom.map α.op).app T) ≫
        evalSection F T s :=
  evalSection_ext fun V φ ↦ by
    refine Eq.trans ?_ (evalSection_app_apply s V
      (((preadditivePresheafHom.map α.op).app T).app (op V.left) φ)).symm
    rw [evalSection_app_apply, preadditivePresheafHom_map_app_app_apply,
      ← NatTrans.naturality_apply]
    -- What remains is the component of the composite `F|_V ⟶ F'|_V ⟶ T|_V`.
    rfl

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
    AddMonoidHom.ext (evalSection_naturality α)

-- The functors `F` and `G` of `NatTrans.app` are given in the form that `simp` keeps, so that the
-- lemma applies after other simp lemmas.
-- This is not a simp lemma, because `simp` rewrites the types in its left side. After
-- `NatTrans.ext`, `simp only` with this lemma works.
/-- The value of the evaluation map: for a section `s` over `U` and an object `W : V ⟶ U` of
`Over U`, the evaluation at `s` sends `φ : F|_V ⟶ T|_V` to the value of `φ` at the restriction of
`s` to `V`. -/
theorem preadditivePresheafHomEval_app_app_apply (F T : Cᵒᵖ ⥤ AddCommGrpCat.{max u v w})
    {U : Cᵒᵖ} (s : F.obj U) (W : (Over U.unop)ᵒᵖ)
    (φ : ((preadditivePresheafHom.obj (op F)).obj T).obj (op W.unop.left)) :
    NatTrans.app (((preadditivePresheafHomEval T).app F).app U s) W φ =
      NatTrans.app φ (op (Over.mk (𝟙 W.unop.left))) (F.map W.unop.hom.op s) :=
  (rfl)

/-- Evaluation into the double dual with respect to a sheaf of abelian groups `T`, as a natural
transformation `F ⟶ 𝓗om(𝓗om(F, T), T)` of sheaves. -/
def preadditiveSheafHomEval (T : Sheaf J AddCommGrpCat.{max u v w}) :
    𝟭 (Sheaf J AddCommGrpCat.{max u v w}) ⟶
      (preadditiveSheafHom.flip.obj T).rightOp ⋙ preadditiveSheafHom.flip.obj T :=
  ObjectProperty.restrictDoubleDual (F := preadditivePresheafHom.flip.obj T.obj)
    (Presheaf.IsSheaf J) (fun X _ ↦ T.property.preadditivePresheafHom X.unop)
    (preadditivePresheafHomEval T.obj)

/-- The components of the evaluation map of sheaves are those of the evaluation map of
presheaves. -/
@[simp]
theorem preadditiveSheafHomEval_app_hom (F T : Sheaf J AddCommGrpCat.{max u v w}) :
    ((preadditiveSheafHomEval T).app F).hom = (preadditivePresheafHomEval T.obj).app F.obj := by
  unfold preadditiveSheafHomEval
  exact ObjectProperty.restrictDoubleDual_app_hom ..

-- This is not a simp lemma, because `preadditiveSheafHomEval_app_hom` rewrites its left side.
/-- The value of the evaluation map of sheaves, as in `preadditivePresheafHomEval_app_app_apply`. -/
theorem preadditiveSheafHomEval_app_hom_app_apply (F T : Sheaf J AddCommGrpCat.{max u v w})
    {U : Cᵒᵖ} (s : F.obj.obj U) (W : (Over U.unop)ᵒᵖ)
    (φ : ((preadditivePresheafHom.obj (op F.obj)).obj T.obj).obj (op W.unop.left)) :
    NatTrans.app (((preadditiveSheafHomEval T).app F).hom.app U s) W φ =
      NatTrans.app φ (op (Over.mk (𝟙 W.unop.left))) (F.obj.map W.unop.hom.op s) := by
  rw [preadditiveSheafHomEval_app_hom]
  exact preadditivePresheafHomEval_app_app_apply F.obj T.obj s W φ

end CategoryTheory
