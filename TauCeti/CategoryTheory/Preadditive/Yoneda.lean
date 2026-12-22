/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Yoneda

import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The preadditive Yoneda and coYoneda functors

For a preadditive category `C`, the preadditive Yoneda embedding sends `Y : C` to the functor
`(-, Y) : Cᵒᵖ ⥤ AddCommGrpCat`. This file records how it acts on morphisms, four facts about
it, and its restriction to a full subcategory.

* The embedding is itself additive: `preadditiveYoneda.map (f + g)` is the sum of the images.
* A natural transformation `α` out of `(-, Y)` is determined by its value on `𝟙 Y`, by the
  Yoneda lemma: it sends `g : X ⟶ Y` to `G(g)` of `α (𝟙 Y)`. Evaluation is injective for any
  target and an additive equivalence for an additive target.
* A morphism `(-, Y) ⟶ G` lifts along every epimorphism `F ⟶ G` out of an additive functor `F`.
  So representable functors are projective among additive functors. In particular a morphism
  `(-, Y) ⟶ F` lifts along every epimorphism `(-, Y') ⟶ F` to the image of a morphism `Y ⟶ Y'`,
  which is the form used to build presentations of finitely presented functors.
* A sequence `(-, W) ⟶ (-, Z) ⟶ F` whose first map is `(-, w)` is exact exactly when every
  morphism `z : V ⟶ Z` killed by the second map factors through `w`. So exactness at a
  representable functor is a factorization property in `C`.
* For a property `P` of objects of `C`, restricting `(-, X)` along the inclusion of the full
  subcategory of `P` gives a functor `X ↦ (-, X)|_P`, which agrees with `(-, Y)` on objects `Y` of
  that subcategory and preserves epimorphisms when `P` consists of projective objects.

Dually, for an object `M` with `Γ = End M`, the functor `Hom(M, -)` (Mathlib's
`CategoryTheory.preadditiveCoyonedaObj M`) takes values in `Γᵐᵒᵖ`-modules. By the Yoneda
argument, it is bijective on the morphisms `M ⟶ Y`: a `Γᵐᵒᵖ`-linear map
`φ : Hom(M, M) → Hom(M, Y)` is composition with `φ (𝟙 M)`, since
`φ f = φ (f • 𝟙 M) = f ≫ φ (𝟙 M)`. In the same way the functor `Hom(-, M)` (Mathlib's
`CategoryTheory.preadditiveYonedaObj M`) takes values in `Γ`-modules, and it is bijective on the
morphisms `Y ⟶ M`.

For an additive functor `G : C ⥤ D`, Mathlib's natural transformation
`CategoryTheory.preadditiveYonedaMap G X : (-, X) ⟶ (G -, G X)` is an epimorphism when `G` is
full, and the morphisms `f` with `(-, f)` killed by it are those killed by `G`. For the quotient
functor by an ideal `I` of `C`, its target is the quotient `(-, X) / I(-, X)`.

Dually, for an additive functor `G : C ⥤ Ab` corepresented by an object `P`, the bijection
`(P ⟶ X) ≃ G(X)` of the corepresentation is additive: it preserves zero, and so does its inverse,
which is moreover additive.

## Main declarations

* `CategoryTheory.preadditiveYoneda_map_app_apply`: the natural transformation `(-, f)` acts by
  postcomposition with `f`, and `CategoryTheory.preadditiveYoneda_obj_map_apply` the functor
  `(-, X)` by precomposition.
* `CategoryTheory.preadditiveYoneda_additive`: the preadditive Yoneda embedding is additive.
* `CategoryTheory.preadditiveYoneda_obj_hom_ext`: morphisms out of `(-, Y)` agreeing on `𝟙 Y`
  are equal.
* `CategoryTheory.preadditiveYoneda_obj_hom_app_apply`: a morphism `α` out of `(-, Y)` sends
  `g : X ⟶ Y` to `G(g)` of `α (𝟙 Y)`.
* `TauCeti.preadditiveYonedaHomEquiv`: evaluation at `𝟙 Y` identifies morphisms from
  `(-, Y)` to an additive presheaf with the elements of that presheaf at `Y`. Its inverse sends
  an element `x` to `g ↦ G(g) x` (`TauCeti.preadditiveYonedaHomEquiv_symm_app_apply`).
* `CategoryTheory.exists_comp_eq_preadditiveYoneda_obj_of_epi`: lifting along an epimorphism out of
  an additive functor.
* `CategoryTheory.exists_preadditiveYoneda_map_comp_eq`: lifting along an epimorphism out of a
  representable functor.
* `CategoryTheory.preadditiveCoyonedaObj_map_bijective_self`: `Hom(M, -)` is bijective on the
  morphisms out of `M`.
* `CategoryTheory.preadditiveYonedaObj_map_bijective_self`: `Hom(-, M)` is bijective on the
  morphisms into `M`.
* `CategoryTheory.preadditiveYonedaMap_app_apply`: the natural transformation
  `(-, X) ⟶ (G -, G X)` acts by applying `G`.
* `CategoryTheory.preadditiveYoneda_map_comp_preadditiveYonedaMap_eq_zero_iff`: the natural
  transformation `(-, X) ⟶ (G -, G X)` kills `(-, f)` exactly when `G` kills `f`.
* `CategoryTheory.exact_preadditiveYoneda_map_iff`: exactness at a representable functor.
* `CategoryTheory.preservesLimitsOfShape_preadditiveYoneda`: the embedding preserves small limits.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_zero` and
  `CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_zero`: the corepresentation and its
  inverse preserve zero.
* `CategoryTheory.Functor.CorepresentableBy.homEquiv_symm_add`: the inverse of the
  corepresentation is additive.
* `CategoryTheory.ObjectProperty.restrictedPreadditiveYoneda`: the functor `X ↦ (-, X)|_P`.
* `CategoryTheory.ObjectProperty.preadditiveYonedaIsoRestricted`: on the full subcategory of `P`,
  the functor `X ↦ (-, X)|_P` is the preadditive Yoneda embedding.
* `CategoryTheory.ObjectProperty.ιCompPreadditiveCoyonedaObjIso`: the covariant counterpart, for
  the preadditive coYoneda functor of an object of the full subcategory.
* `CategoryTheory.ObjectProperty.epi_map_restrictedPreadditiveYoneda`: restriction to projective
  objects preserves epimorphisms.
-/

public section

universe t v u u'

open Opposite CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The natural transformation `(-, f) : (-, X) ⟶ (-, Y)` is postcomposition with `f`. -/
@[simp]
theorem preadditiveYoneda_map_app_apply {X Y : C} (f : X ⟶ Y) (Z : Cᵒᵖ) (g : Z.unop ⟶ X) :
    (preadditiveYoneda.map f).app Z g = g ≫ f :=
  rfl

/-- The functor `(-, X)` acts on morphisms by precomposition. -/
@[simp]
theorem preadditiveYoneda_obj_map_apply {X : C} {Z W : Cᵒᵖ} (f : Z ⟶ W) (g : Z.unop ⟶ X) :
    (preadditiveYoneda.obj X).map f g = f.unop ≫ g :=
  rfl

/-- Two morphisms out of the representable functor `(-, Y)` agree as soon as they agree on the
identity of `Y`. -/
theorem preadditiveYoneda_obj_hom_ext {Y : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    {α β : preadditiveYoneda.obj Y ⟶ F} (h : α.app (op Y) (𝟙 Y) = β.app (op Y) (𝟙 Y)) :
    α = β :=
  ((Functor.whiskeringRight Cᵒᵖ _ _).obj (forget AddCommGrpCat)).map_injective
    (yonedaEquiv.injective h)

/-- The preadditive Yoneda embedding `Y ↦ (-, Y)` is an additive functor. -/
instance preadditiveYoneda_additive :
    (preadditiveYoneda : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v}).Additive where
  map_add {_ _ f g} := by
    -- An element of `(preadditiveYoneda.obj X).obj Z` is a morphism `h : Z.unop ⟶ X` and
    -- `(-, f)` sends it to `h ≫ f` (`preadditiveYoneda_map_app_apply`), so additivity is
    -- distributivity of composition.
    ext Z (h : Z.unop ⟶ _)
    exact Preadditive.comp_add _ _ _ h f g

/-- A morphism `α : (-, Y) ⟶ G` sends `g : X ⟶ Y` to `G(g)` of the image of `𝟙 Y`. -/
theorem preadditiveYoneda_obj_hom_app_apply {Y : C} {G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (α : preadditiveYoneda.obj Y ⟶ G) {X : C} (g : X ⟶ Y) :
    α.app (op X) g = G.map g.op (α.app (op Y) (𝟙 Y)) := by
  simpa using NatTrans.naturality_apply α g.op (𝟙 Y)

end CategoryTheory

namespace TauCeti

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphism `(-, X) ⟶ F` attached to an element `x` of an additive presheaf `F` at `X`: it
sends `f : Y ⟶ X` to `F(f) x`. It is the inverse of `preadditiveYonedaHomEquiv`. -/
private def preadditiveYonedaHomOfElement {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive]
    (x : F.obj (op X)) : preadditiveYoneda.obj X ⟶ F where
  app Y := AddCommGrpCat.ofHom
    ((AddMonoidHom.eval x).comp (AddCommGrpCat.homAddEquiv.toAddMonoidHom.comp
      ((F.mapAddHom (X := op X) (Y := Y)).comp (opHom Y.unop X))))
  naturality Y Z g := by
    ext (f : Y.unop ⟶ X)
    exact ConcreteCategory.congr_hom (F.map_comp f.op g) x

/-- The morphism attached to an element `x` sends an arrow `f` to `F(f) x`. -/
private theorem preadditiveYonedaHomOfElement_app_apply {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] (x : F.obj (op X)) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    dsimp% (preadditiveYonedaHomOfElement x).app Y f = F.map f.op x :=
  (rfl)

/-- Evaluation at `𝟙 X` identifies morphisms from `(-, X)` to an additive presheaf `F` with
the elements of `F` at `X`. -/
def preadditiveYonedaHomEquiv {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive] :
    (preadditiveYoneda.obj X ⟶ F) ≃+ F.obj (op X) where
  toFun α := α.app (op X) (𝟙 X)
  invFun := preadditiveYonedaHomOfElement
  left_inv α := by
    ext Y (f : Y.unop ⟶ X)
    rw [preadditiveYonedaHomOfElement_app_apply]
    exact (preadditiveYoneda_obj_hom_app_apply α f).symm
  right_inv x :=
    (preadditiveYonedaHomOfElement_app_apply x (op X) (𝟙 X)).trans <| by
      rw [op_id, F.map_id, AddCommGrpCat.id_apply]
  map_add' _ _ := rfl

/-- The additive Yoneda equivalence evaluates a morphism at the representing identity. -/
theorem preadditiveYonedaHomEquiv_apply {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive]
    (α : preadditiveYoneda.obj X ⟶ F) :
    preadditiveYonedaHomEquiv α = α.app (op X) (𝟙 X) :=
  (rfl)

/-- The inverse additive Yoneda equivalence sends an arrow to its action on the given element. -/
@[simp]
theorem preadditiveYonedaHomEquiv_symm_app_apply {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] (x : F.obj (op X)) (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    dsimp% (preadditiveYonedaHomEquiv.symm x).app Y f = F.map f.op x :=
  preadditiveYonedaHomOfElement_app_apply x Y f

/-- The inverse additive Yoneda equivalence of an element takes that element as its value at
the identity. -/
theorem preadditiveYonedaHomEquiv_symm_app_id {X : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] (x : F.obj (op X)) :
    (preadditiveYonedaHomEquiv.symm x).app (op X) (𝟙 X) = x :=
  preadditiveYonedaHomEquiv.apply_symm_apply x

-- `rw [AddCommGrpCat.comp_apply]` does not apply to the left-hand side: the element type
-- `(preadditiveYoneda.obj X).obj (op X)` only unfolds to `X ⟶ X`.
private theorem preadditiveYoneda_obj_comp_app_id {X : C} {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (α : preadditiveYoneda.obj X ⟶ F) (β : F ⟶ G) :
    (α ≫ β).app (op X) (𝟙 X) = β.app (op X) (α.app (op X) (𝟙 X)) :=
  AddCommGrpCat.comp_apply (α.app (op X)) (β.app (op X)) (𝟙 X)

/-- The additive Yoneda equivalence is natural in the target presheaf. -/
theorem preadditiveYonedaHomEquiv_comp {X : C} {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] [G.Additive] (α : preadditiveYoneda.obj X ⟶ F) (β : F ⟶ G) :
    preadditiveYonedaHomEquiv (α ≫ β) = β.app (op X) (preadditiveYonedaHomEquiv α) := by
  rw [preadditiveYonedaHomEquiv_apply, preadditiveYonedaHomEquiv_apply,
    preadditiveYoneda_obj_comp_app_id]

/-- The additive Yoneda equivalence is natural in the representing object. -/
theorem preadditiveYonedaHomEquiv_naturality {X Y : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] (α : preadditiveYoneda.obj X ⟶ F) (g : Y ⟶ X) :
    preadditiveYonedaHomEquiv (preadditiveYoneda.map g ≫ α) =
      F.map g.op (preadditiveYonedaHomEquiv α) := by
  calc preadditiveYonedaHomEquiv (preadditiveYoneda.map g ≫ α)
    _ = α.app (op Y) ((preadditiveYoneda.map g).app (op Y) (𝟙 Y)) := by
      rw [preadditiveYonedaHomEquiv_apply, preadditiveYoneda_obj_comp_app_id]
    _ = α.app (op Y) g := by rw [preadditiveYoneda_map_app_apply, Category.id_comp]
    _ = F.map g.op (α.app (op X) (𝟙 X)) := preadditiveYoneda_obj_hom_app_apply α g
    _ = F.map g.op (preadditiveYonedaHomEquiv α) := by rw [preadditiveYonedaHomEquiv_apply]

/-- Evaluating the Yoneda image of an arrow recovers that arrow. -/
@[simp]
theorem preadditiveYonedaHomEquiv_yoneda_map {X Y : C} (g : X ⟶ Y) :
    preadditiveYonedaHomEquiv (preadditiveYoneda.map g) = g := by
  rw [preadditiveYonedaHomEquiv_apply, preadditiveYoneda_map_app_apply, Category.id_comp]

/-- The inverse additive Yoneda equivalence is natural in the representing object. -/
theorem preadditiveYonedaHomEquiv_symm_naturality_left {X Y : C}
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive] (g : Y ⟶ X) (x : F.obj (op X)) :
    preadditiveYoneda.map g ≫ preadditiveYonedaHomEquiv.symm x =
      preadditiveYonedaHomEquiv.symm (F.map g.op x) :=
  preadditiveYonedaHomEquiv.injective <| by
    rw [preadditiveYonedaHomEquiv_naturality, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

/-- The inverse additive Yoneda equivalence is natural in the target presheaf. -/
theorem preadditiveYonedaHomEquiv_symm_naturality_right {X : C}
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [F.Additive] [G.Additive] (x : F.obj (op X)) (β : F ⟶ G) :
    preadditiveYonedaHomEquiv.symm x ≫ β =
      preadditiveYonedaHomEquiv.symm (β.app (op X) x) :=
  preadditiveYonedaHomEquiv.injective <| by
    rw [preadditiveYonedaHomEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A morphism from a representable functor `(-, Y)` to `G` lifts along any epimorphism
`F ⟶ G` out of an additive functor `F`. -/
theorem exists_comp_eq_preadditiveYoneda_obj_of_epi {Y : C} {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    [F.Additive] (π : F ⟶ G) [Epi π] (α : preadditiveYoneda.obj Y ⟶ G) :
    ∃ s : preadditiveYoneda.obj Y ⟶ F, s ≫ π = α := by
  obtain ⟨x, hx⟩ :=
    (AddCommGrpCat.epi_iff_surjective (π.app (op Y))).1 inferInstance (α.app (op Y) (𝟙 Y))
  refine ⟨TauCeti.preadditiveYonedaHomEquiv.symm x, preadditiveYoneda_obj_hom_ext ?_⟩
  exact (congrArg (π.app (op Y)) (TauCeti.preadditiveYonedaHomEquiv.apply_symm_apply x)).trans hx

/-- A morphism from a sum `∐ (-, Y j)` of representable functors to `G` lifts along any
epimorphism `F ⟶ G` out of an additive functor `F`: lift each summand by
`exists_comp_eq_preadditiveYoneda_obj_of_epi`. -/
theorem exists_comp_eq_sigma_preadditiveYoneda_obj_of_epi {J : Type*} {Y : J → C}
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{v}} [HasCoproduct fun j ↦ preadditiveYoneda.obj (Y j)]
    [F.Additive] (π : F ⟶ G) [Epi π] (α : (∐ fun j ↦ preadditiveYoneda.obj (Y j)) ⟶ G) :
    ∃ s : (∐ fun j ↦ preadditiveYoneda.obj (Y j)) ⟶ F, s ≫ π = α := by
  choose s hs using fun j ↦ exists_comp_eq_preadditiveYoneda_obj_of_epi π
    (Sigma.ι (fun j ↦ preadditiveYoneda.obj (Y j)) j ≫ α)
  exact ⟨Sigma.desc s, Sigma.hom_ext _ _ fun j ↦ by simp [hs]⟩

/-- A morphism from a representable functor `(-, Y)` to `F` lifts along any epimorphism
`(-, Y') ⟶ F`, and the lift is the image of a morphism `Y ⟶ Y'`. -/
theorem exists_preadditiveYoneda_map_comp_eq {Y Y' : C} {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (p : preadditiveYoneda.obj Y' ⟶ F) [Epi p] (α : preadditiveYoneda.obj Y ⟶ F) :
    ∃ u : Y ⟶ Y', preadditiveYoneda.map u ≫ p = α := by
  obtain ⟨s, hs⟩ := exists_comp_eq_preadditiveYoneda_obj_of_epi p α
  obtain ⟨u, rfl⟩ := preadditiveYoneda.map_surjective s
  exact ⟨u, hs⟩

/-- **Yoneda for `Hom(M, -)` as a `Γᵐᵒᵖ`-module, `Γ = End M`.** Composition identifies the
morphisms `M ⟶ Y` with the `Γᵐᵒᵖ`-linear maps `Hom(M, M) → Hom(M, Y)`: a linear map `φ` is
composition with `φ (𝟙 M)`. -/
theorem preadditiveCoyonedaObj_map_bijective_self (M Y : C) :
    Function.Bijective ((preadditiveCoyonedaObj M).map : (M ⟶ Y) → _) := by
  -- The elements of `(preadditiveCoyonedaObj M).obj X` are the morphisms `M ⟶ X`, and
  -- `(preadditiveCoyonedaObj M).map g` acts on them by composition with `g`; both facts hold by
  -- definition, so the steps below are stated as equalities of morphisms of `C`.
  refine ⟨fun g g' h ↦ ?_, fun φ ↦ ⟨φ.hom (𝟙 M), ?_⟩⟩
  · exact (Category.id_comp g).symm.trans (congr(($h).hom (𝟙 M)).trans (Category.id_comp g'))
  · let ψ : (M ⟶ M) →ₗ[(End M)ᵐᵒᵖ] (M ⟶ Y) := φ.hom
    have key (f : M ⟶ M) : f ≫ ψ (𝟙 M) = ψ f :=
      calc f ≫ ψ (𝟙 M) = MulOpposite.op (End.of f) • ψ (𝟙 M) :=
            (End.smul_left (r := .op (.of f)) (f := ψ (𝟙 M))).symm
        _ = ψ (MulOpposite.op (End.of f) • 𝟙 M) := (ψ.map_smul _ _).symm
        _ = ψ f := congrArg ψ ((End.smul_left (r := .op (.of f)) (f := 𝟙 M)).trans
            (Category.comp_id f))
    ext f
    exact key f

/-- **Yoneda for `Hom(-, M)` as a `Γ`-module, `Γ = End M`.** Composition identifies the
morphisms `Y ⟶ M`, the morphisms `op M ⟶ op Y` of `Cᵒᵖ`, with the `Γ`-linear maps
`Hom(M, M) → Hom(Y, M)`: a linear map `φ` is composition with `φ (𝟙 M)`. -/
theorem preadditiveYonedaObj_map_bijective_self (M Y : C) :
    Function.Bijective ((preadditiveYonedaObj M).map : (op M ⟶ op Y) → _) := by
  -- The elements of `(preadditiveYonedaObj M).obj (op X)` are the morphisms `X ⟶ M`, and
  -- `(preadditiveYonedaObj M).map g` acts on them by precomposition with `g.unop`; both facts hold
  -- by definition, so the steps below are stated as equalities of morphisms of `C`.
  refine ⟨fun g g' h ↦ Quiver.Hom.unop_inj ?_, fun φ ↦ ⟨(φ.hom (𝟙 M)).op, ?_⟩⟩
  · exact (Category.comp_id g.unop).symm.trans
      (congr(($h).hom (𝟙 M)).trans (Category.comp_id g'.unop))
  · let ψ : (M ⟶ M) →ₗ[End M] (Y ⟶ M) := φ.hom
    have key (f : M ⟶ M) : ψ (𝟙 M) ≫ f = ψ f :=
      calc ψ (𝟙 M) ≫ f = End.of f • ψ (𝟙 M) :=
            (End.smul_right (r := .of f) (f := ψ (𝟙 M))).symm
        _ = ψ (End.of f • 𝟙 M) := (ψ.map_smul _ _).symm
        _ = ψ f := congrArg ψ ((End.smul_right (r := .of f) (f := 𝟙 M)).trans
            (Category.id_comp f))
    ext f
    exact key f

/-! ### The natural transformation `(-, X) ⟶ (G -, G X)` induced by an additive functor -/

section preadditiveYonedaMap

variable {D : Type u'} [Category.{v} D] [Preadditive D] (G : C ⥤ D) [G.Additive]

/-- The natural transformation `(-, X) ⟶ (G -, G X)` applies `G`. -/
theorem preadditiveYonedaMap_app_apply (X : C) (Z : Cᵒᵖ) (g : Z.unop ⟶ X) :
    (preadditiveYonedaMap G X).app Z g = G.map g :=
  rfl

/-- The natural transformation `(-, X) ⟶ (G -, G X)` is an epimorphism when `G` is full. -/
instance epi_preadditiveYonedaMap [G.Full] (X : C) : Epi (preadditiveYonedaMap G X) := by
  have (Z : Cᵒᵖ) : Epi ((preadditiveYonedaMap G X).app Z) :=
    (AddCommGrpCat.epi_iff_surjective _).2 fun g ↦ ⟨G.preimage g, G.map_preimage g⟩
  exact NatTrans.epi_of_epi_app _

/-- The natural transformation `(-, X) ⟶ (G -, G X)` kills `(-, f)` exactly when `G` kills `f`. -/
@[simp]
theorem preadditiveYoneda_map_comp_preadditiveYonedaMap_eq_zero_iff {Y X : C}
    (f : Y ⟶ X) : preadditiveYoneda.map f ≫ preadditiveYonedaMap G X = 0 ↔ G.map f = 0 := by
  -- Both sides are read off on `𝟙 Y`, where `(-, f)` followed by the transformation gives
  -- `G.map (𝟙 Y ≫ f)`.
  have key : (preadditiveYoneda.map f ≫ preadditiveYonedaMap G X).app (op Y) (𝟙 Y) = G.map f := by
    rw [NatTrans.comp_app]
    refine (ConcreteCategory.comp_apply _ _ _).trans ?_
    rw [preadditiveYoneda_map_app_apply, preadditiveYonedaMap_app_apply, Category.id_comp]
  -- Stated for an abstract element: `simp` cannot rewrite at `𝟙 Y`, whose type `Y ⟶ Y` is only
  -- definitionally the carrier of `(-, Y)` at `op Y`.
  have hzero (x : (preadditiveYoneda.obj Y).obj (op Y)) :
      (0 : preadditiveYoneda.obj Y ⟶ G.op ⋙ preadditiveYoneda.obj (G.obj X)).app (op Y) x = 0 := by
    simp
  refine ⟨fun h ↦ ?_, fun h ↦ preadditiveYoneda_obj_hom_ext ?_⟩
  · exact key.symm.trans ((congrArg (fun α ↦ α.app (op Y) (𝟙 Y)) h).trans (hzero _))
  · exact key.trans (h.trans (hzero _).symm)

end preadditiveYonedaMap

/-- A sequence `(-, W) ⟶ (-, Z) ⟶ F` whose first map is `(-, w)` is exact exactly when every
morphism `z : V ⟶ Z` killed by `α` factors through `w`. -/
theorem exact_preadditiveYoneda_map_iff {W Z : C} (w : W ⟶ Z) {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}}
    (α : preadditiveYoneda.obj Z ⟶ F) (h : preadditiveYoneda.map w ≫ α = 0) :
    (ShortComplex.mk _ _ h).Exact ↔
      ∀ ⦃V : C⦄ (z : V ⟶ Z), α.app (op V) z = 0 → ∃ x : V ⟶ W, x ≫ w = z := by
  -- Exactness in the functor category is exactness at each object, which in `AddCommGrpCat`
  -- is the elementwise statement `ShortComplex.ab_exact_iff`; there `(-, w)` sends `x` to
  -- `x ≫ w` (`preadditiveYoneda_map_app_apply`).
  have key : ∀ V : C,
      ((ShortComplex.mk _ _ h).map ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op V))).Exact ↔
        ∀ z : V ⟶ Z, α.app (op V) z = 0 → ∃ x : V ⟶ W, x ≫ w = z := fun V ↦
    ShortComplex.ab_exact_iff _
  refine ⟨fun hS V ↦ (key V).1 (hS.map _), fun H ↦ ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro V
  refine IsZero.of_iso ?_ ((ShortComplex.mk _ _ h).mapHomologyIso
    ((evaluation Cᵒᵖ AddCommGrpCat.{v}).obj V)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact (key V.unop).2 (@H V.unop)

/-- The Yoneda embedding `X ↦ (-, X)` into additive presheaves preserves small limits. -/
instance preservesLimitsOfShape_preadditiveYoneda (J : Type*) [Category* J] [Small.{v} J] :
    PreservesLimitsOfShape J (preadditiveYoneda : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v}) := by
  -- Forgetting the group structure of the values gives the Yoneda embedding into presheaves of
  -- sets, and the forgetful functor reflects small limits.
  have : PreservesLimitsOfShape J ((preadditiveYoneda : C ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{v}) ⋙
      (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type v)).obj (forget AddCommGrpCat)) := by
    rw [whiskering_preadditiveYoneda]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type v)).obj (forget AddCommGrpCat))

namespace Functor.CorepresentableBy

variable {G : C ⥤ AddCommGrpCat.{t}} [G.Additive]
  {P : C} (R : (G ⋙ forget AddCommGrpCat).CorepresentableBy P)

omit [G.Additive] in
/-- The corepresentation of a functor `G : C ⥤ Ab` sends the zero morphism to zero. -/
lemma homEquiv_zero {X : C} : R.homEquiv (0 : P ⟶ X) = (0 : G.obj X) := by
  have h := R.homEquiv_comp (0 : X ⟶ X) (R.homEquiv.symm (0 : G.obj X))
  rw [comp_zero, Equiv.apply_symm_apply] at h
  exact h.trans (map_zero (G.map (0 : X ⟶ X)).hom)

omit [G.Additive] in
/-- The inverse of the corepresentation of a functor `G : C ⥤ Ab` sends zero to the zero
morphism. -/
lemma homEquiv_symm_zero {X : C} : R.homEquiv.symm (0 : G.obj X) = 0 :=
  R.homEquiv.symm_apply_eq.2 R.homEquiv_zero.symm

/-- The inverse of the corepresentation `(P ⟶ X) ≃ G(X)` of an additive functor `G : C ⥤ Ab` is
additive. -/
lemma homEquiv_symm_add {X : C} (x y : G.obj X) :
    R.homEquiv.symm (x + y) = R.homEquiv.symm x + R.homEquiv.symm y := by
  have h (z : G.obj X) : G.map (R.homEquiv.symm z) (R.homEquiv (𝟙 P)) = z :=
    (R.homEquiv_eq _).symm.trans (R.homEquiv.apply_symm_apply z)
  rw [R.homEquiv.symm_apply_eq, R.homEquiv_eq, Functor.comp_map, G.map_add]
  exact (congrArg₂ (· + ·) (h x) (h y)).symm

end Functor.CorepresentableBy

namespace ObjectProperty

variable (P : ObjectProperty C)

/-- The functor `X ↦ (-, X)|_P`, restricting the representable functor `(-, X)` to the full
subcategory of `P`. It is exposed so that an element of `(-, X)|_P` at `Q` is a morphism
`Q.obj ⟶ X`, which is what the statements of its application lemmas are about. -/
@[expose] def restrictedPreadditiveYoneda : C ⥤ P.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{v} :=
  preadditiveYoneda ⋙ (Functor.whiskeringLeft _ _ _).obj P.ι.op

/-- The natural transformation `(-, f)|_P` is postcomposition with `f`. -/
@[simp]
theorem restrictedPreadditiveYoneda_map_app_apply {X Y : C} (f : X ⟶ Y) (Q : P.FullSubcategoryᵒᵖ)
    (g : Q.unop.obj ⟶ X) : (P.restrictedPreadditiveYoneda.map f).app Q g = g ≫ f :=
  rfl

/-- The functor `(-, X)|_P` acts on morphisms of `P` by precomposition. -/
@[simp]
theorem restrictedPreadditiveYoneda_obj_map_apply (X : C) {Q Q' : P.FullSubcategoryᵒᵖ}
    (u : Q ⟶ Q') (g : Q.unop.obj ⟶ X) :
    (P.restrictedPreadditiveYoneda.obj X).map u g = u.unop.hom ≫ g :=
  rfl

instance : P.restrictedPreadditiveYoneda.Additive :=
  inferInstanceAs (preadditiveYoneda ⋙ _).Additive

/-- On the full subcategory of `P`, the functor `X ↦ (-, X)|_P` is the preadditive Yoneda
embedding. -/
def preadditiveYonedaIsoRestricted : preadditiveYoneda ≅ P.ι ⋙ P.restrictedPreadditiveYoneda :=
  NatIso.ofComponents (fun Y ↦ NatIso.ofComponents (fun Z ↦
    (InducedCategory.homAddEquiv (F := FullSubcategory.obj)).toAddCommGrpIso))

/-- The identification of `(-, Y)` with `(-, Y.obj)|_P` sends a morphism of the full subcategory to
the underlying morphism of `C`. -/
theorem preadditiveYonedaIsoRestricted_hom_app_app_apply (Y : P.FullSubcategory)
    (Z : P.FullSubcategoryᵒᵖ) (g : Z.unop ⟶ Y) :
    ((P.preadditiveYonedaIsoRestricted.hom.app Y).app Z) g = g.hom :=
  (rfl)

/-- The identification of `(-, Y)` with `(-, Y.obj)|_P` is natural in `Y`. -/
theorem preadditiveYoneda_map_comp_preadditiveYonedaIsoRestricted_hom {X Y : P.FullSubcategory}
    (f : X ⟶ Y) : preadditiveYoneda.map f ≫ P.preadditiveYonedaIsoRestricted.hom.app Y =
      P.preadditiveYonedaIsoRestricted.hom.app X ≫ P.restrictedPreadditiveYoneda.map f.hom :=
  P.preadditiveYonedaIsoRestricted.hom.naturality f

/-- The preadditive coYoneda functor of an object `X` of the full subcategory of `P` is that of
`X.obj`, restricted along the inclusion. It is `preadditiveYonedaIsoRestricted` with the two
variables exchanged. -/
def ιCompPreadditiveCoyonedaObjIso (X : P.FullSubcategory) :
    P.ι ⋙ preadditiveCoyoneda.obj (op X.obj) ≅ preadditiveCoyoneda.obj (op X) :=
  ((flipFunctor _ _ _).mapIso P.preadditiveYonedaIsoRestricted.symm).app (op X)

/-- The comparison sends an ambient morphism to the corresponding full-subcategory morphism. -/
@[simp]
theorem ιCompPreadditiveCoyonedaObjIso_hom_app_apply {X Y : P.FullSubcategory}
    (f : X.obj ⟶ Y.obj) :
    (@AddCommGrpCat.Hom.hom
      ((preadditiveCoyoneda.obj (op X.obj)).obj Y.obj) ((preadditiveCoyoneda.obj (op X)).obj Y)
      ((P.ιCompPreadditiveCoyonedaObjIso X).hom.app Y)) f = homMk f :=
  (rfl)

/-- The inverse comparison takes the underlying ambient morphism. -/
@[simp]
theorem ιCompPreadditiveCoyonedaObjIso_inv_app_apply {X Y : P.FullSubcategory} (f : X ⟶ Y) :
    (@AddCommGrpCat.Hom.hom
      ((preadditiveCoyoneda.obj (op X)).obj Y) ((preadditiveCoyoneda.obj (op X.obj)).obj Y.obj)
      ((P.ιCompPreadditiveCoyonedaObjIso X).inv.app Y)) f = f.hom :=
  (rfl)

variable {P}

/-- Restriction to projective objects preserves epimorphisms. -/
theorem epi_map_restrictedPreadditiveYoneda (hP : P ≤ isProjective C) {X Y : C} (π : X ⟶ Y)
    [Epi π] : Epi (P.restrictedPreadditiveYoneda.map π) := by
  rw [NatTrans.epi_iff_epi_app]
  intro Q
  rw [AddCommGrpCat.epi_iff_surjective]
  intro (v : Q.unop.obj ⟶ Y)
  have : Projective Q.unop.obj := hP _ Q.unop.property
  exact ⟨Projective.factorThru (P := Q.unop.obj) v π,
    Projective.factorThru_comp (P := Q.unop.obj) v π⟩

end ObjectProperty

end CategoryTheory
