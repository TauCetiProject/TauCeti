/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Limits
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.CategoryTheory.Action.Coefficient
public import TauCeti.CategoryTheory.Action.External
public import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.CategoryTheory.Action.FunctorLift

/-!
# Coherent actions of the representations of the powers of an affine group

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, let `Γ` be a monoid, and let
`E` be an `R`-linear monoidal category, for example the category of endofunctors of an `R`-linear
category `C`. This file defines the families of `R`-linear monoidal functors

`T_I : Rep(G^I) ⥤ Action E (I → Γ)`

for all finite types `I`, with coherent isomorphisms `T_J (f^* V) ≅ T_I V` for the maps `f : I → J`.
Here `Rep(G^I)` is the category of the representations on finite projective modules. The monoid
`J → Γ` acts on `T_I V` through `γ ↦ γ ∘ f`.

When `G` is the dual group and `E = End(C)`, this is the action of the Hecke operators with the
action of the Weil group on the legs, as in Fargues and Scholze. If `G` is the semidirect product of
the dual group and a nontrivial finite quotient `Q` of `Γ`, their data are also linear over the
representations of `Q^I`. This additional datum is the structure
`TauCeti.PowerRepAction.RepLinear`.

## Main definitions

* `TauCeti.PowerRepAction`: the structure.
* `TauCeti.PowerRepAction.underlying`: the functor for `I`, without the action of `I → Γ`.
* `TauCeti.PowerRepAction.externalTensorIso`: the functor for `I ⊕ J` takes the external tensor
  product of `V` and `W` to the external product of the two actions.
* `TauCeti.PowerRepAction.diagonalFusionIso`: at the pullback of the external tensor product of `V`
  and `W` along the fold map `I ⊕ I → I`, the functor for `I` is the tensor product of its values at
  `V` and `W`.

* TauCeti.PowerRepAction.externalTensorTripleIso compares three finite blocks.

## Main results

* `TauCeti.PowerRepAction.ρ_tensorUnit`: `I → Γ` acts trivially on the value at the trivial
  representation.
* `TauCeti.PowerRepAction.ρ_comp_pullbackIso_hom`: the comparison for `f` is equivariant.
* `TauCeti.PowerRepAction.externalTensorIso_hom_naturality` and
  `TauCeti.PowerRepAction.diagonalFusionIso_hom_naturality`: the comparisons for the external tensor
  product and for the fusion are natural in both representations.

* TauCeti.PowerRepAction.externalTensorTripleIso_hom_naturality and
  TauCeti.PowerRepAction.coefficient_externalTensorTriple give naturality and coefficient transport
  for three finite blocks and arbitrary endpoints in E.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w x

namespace TauCeti

/-- A coherent action of the representations of the powers `G^I` on the monoidal category `E`, with
actions of the powers of the monoid `Γ`.

The index types `I` are the finite types in the lowest universe. This is no restriction, because
each finite type is equivalent to some `Fin n`. -/
structure PowerRepAction (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) (Γ : Type v)
    [Monoid Γ] (E : Type w) [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E] where
  /-- The functor from the representations of `G^I` to the objects of `E` with an action of
  `I → Γ`. -/
  functor (I : Type) [Finite I] : PowerRep R H I ⥤ Action E (I → Γ)
  /-- The functors are monoidal. -/
  [monoidal (I : Type) [Finite I] : (functor I).Monoidal]
  /-- The functors are additive. -/
  [additive (I : Type) [Finite I] : (functor I).Additive]
  /-- The functors are `R`-linear. -/
  [linear (I : Type) [Finite I] : (functor I).Linear R]
  /-- The functor for `J` at the pullback along `f : I → J` is the functor for `I`, with the action
  of `J → Γ` through `γ ↦ γ ∘ f`. -/
  pullbackIso {I J : Type} [Finite I] [Finite J] (f : I → J) :
    repPullbackProjective R H f ⋙ functor J ≅
      functor I ⋙ Action.res E (funLeftMonoidHom Γ f)
  /-- The comparison for a map of finite types is monoidal. -/
  [isMonoidal_pullbackIso {I J : Type} [Finite I] [Finite J] (f : I → J) :
    NatTrans.IsMonoidal (pullbackIso f).hom]
  /-- The comparison for the identity of `I` is the value of the functor at the isomorphism
  `repPullbackProjectiveId`, as an equation between underlying morphisms in `E`. -/
  pullbackIso_id (I : Type) [Finite I] (V : PowerRep R H I) :
    ((pullbackIso (id : I → I)).hom.app V).hom =
      ((functor I).map ((repPullbackProjectiveId R H I).hom.app V)).hom
  /-- The comparison for a composite is the composite of the two comparisons, after the value of the
  functor at the isomorphism `repPullbackProjectiveComp`. This is an equation between underlying
  morphisms in `E`. -/
  pullbackIso_comp {I J K : Type} [Finite I] [Finite J] [Finite K] (f : I → J) (g : J → K)
    (V : PowerRep R H I) :
    ((functor K).map ((repPullbackProjectiveComp R H f g).hom.app V)).hom ≫
        ((pullbackIso (g ∘ f)).hom.app V).hom =
      ((pullbackIso g).hom.app ((repPullbackProjective R H f).obj V)).hom ≫
        ((pullbackIso f).hom.app V).hom

namespace PowerRepAction

attribute [instance] monoidal additive linear isMonoidal_pullbackIso

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]
  (T : PowerRepAction R H Γ E) {I J : Type} [Finite I] [Finite J]

variable (I) in
/-- The functor from the representations of `G^I` to `E`, without the action of `I → Γ`. -/
-- An abbreviation, so that the monoidal structure of the composite is found by its users.
noncomputable abbrev underlying : PowerRep R H I ⥤ E :=
  T.functor I ⋙ Action.forget E (I → Γ)

/-- The monoid `I → Γ` acts trivially on the value at the trivial representation. -/
@[simp]
theorem ρ_tensorUnit (γ : I → Γ) : (((T.functor I).obj (𝟙_ _)).ρ γ).asHom = 𝟙 _ := by
  -- The lemma asks for an action on `(T.underlying I).obj V`. By
  -- `Functor.comp_obj` and `Action.forget_obj` this object is definitionally
  -- `((T.functor I).obj V).V`, so the family of the `ρ` has the type that the lemma asks for, and
  -- its conclusion is the statement.
  refine (T.underlying I).asHom_ρ_tensorUnit
    (fun V ↦ ((T.functor I).obj V).ρ) (fun g ↦ ?_) γ
  simpa using ((ε (T.functor I)).comm g).symm

/-- The comparison for `f : I → J` takes the action of `γ : J → Γ` to the action of `γ ∘ f`. -/
@[reassoc]
theorem ρ_comp_pullbackIso_hom (f : I → J) (V : PowerRep R H I) (γ : J → Γ) :
    (((T.functor J).obj ((repPullbackProjective R H f).obj V)).ρ γ).asHom ≫
        ((T.pullbackIso f).hom.app V).hom =
      ((T.pullbackIso f).hom.app V).hom ≫ (((T.functor I).obj V).ρ (γ ∘ f)).asHom := by
  rw [← funLeftMonoidHom_apply Γ f γ]
  -- `comm` is stated for `(T.functor I ⋙ Action.res E _).obj V`. By `Functor.comp_obj`,
  -- `Action.res_obj_V` and `Action.res_obj_ρ`, its object is `((T.functor I).obj V).V`, and `γ`
  -- acts on it through `funLeftMonoidHom Γ f γ`. `MonoidHom.comp_apply` cannot rewrite this,
  -- because the action has values in the endomorphisms of the restricted object.
  exact ((T.pullbackIso f).hom.app V).comm γ

/-- The inverse comparison for `f : I → J` takes the action of `γ ∘ f` to the action of
`γ : J → Γ`. -/
@[reassoc]
theorem ρ_comp_pullbackIso_inv (f : I → J) (V : PowerRep R H I) (γ : J → Γ) :
    (((T.functor I).obj V).ρ (γ ∘ f)).asHom ≫ ((T.pullbackIso f).inv.app V).hom =
      ((T.pullbackIso f).inv.app V).hom ≫
        (((T.functor J).obj ((repPullbackProjective R H f).obj V)).ρ γ).asHom := by
  rw [← funLeftMonoidHom_apply Γ f γ]
  -- As in `ρ_comp_pullbackIso_hom`, `Functor.comp_obj`, `Action.res_obj_V` and `Action.res_obj_ρ`
  -- identify the source of `comm` with `((T.functor I).obj V).V` and the action of
  -- `funLeftMonoidHom Γ f γ`.
  exact ((T.pullbackIso f).inv.app V).comm γ

/-- The comparison for `f : I → J` is natural in the representation, as an equation between
underlying morphisms in `E`. -/
@[reassoc]
theorem pullbackIso_hom_naturality (f : I → J) {V V' : PowerRep R H I} (a : V ⟶ V') :
    ((T.functor J).map ((repPullbackProjective R H f).map a)).hom ≫
        ((T.pullbackIso f).hom.app V').hom =
      ((T.pullbackIso f).hom.app V).hom ≫ ((T.functor I).map a).hom := by
  have h := congrArg Action.Hom.hom ((T.pullbackIso f).hom.naturality a)
  simp only [Functor.comp_map, Action.comp_hom, Action.res_map_hom] at h
  -- The middle objects of `h` are written with `Action.res`. `Action.res_obj_V` identifies them
  -- with the objects of the statement.
  exact h

/-- The functor for `I ⊕ J` takes the external tensor product of `V` and `W` to the external product
of the two actions. -/
noncomputable def externalTensorIso (V : PowerRep R H I) (W : PowerRep R H J) :
    (T.functor (I ⊕ J)).obj (PowerRep.externalTensor V W) ≅
      Action.externalProduct ((T.functor I).obj V) ((T.functor J).obj W) :=
  -- The target of the composite is a tensor product of two values of functors
  -- `T.functor _ ⋙ Action.res E _`. `Functor.comp_obj` and the definition of
  -- `Action.externalProduct` identify it with the target of the statement.
  (Functor.Monoidal.μIso (T.functor (I ⊕ J)) _ _).symm ≪≫
    ((T.pullbackIso Sum.inl).app V ⊗ᵢ (T.pullbackIso Sum.inr).app W)

/-- The underlying morphism of `externalTensorIso` is the inverse tensor map of the functor for
`I ⊕ J`, followed by the comparisons for the two inclusions. -/
@[simp]
theorem externalTensorIso_hom_hom (V : PowerRep R H I) (W : PowerRep R H J) :
    (T.externalTensorIso V W).hom.hom =
      (δ (T.functor (I ⊕ J)) _ _).hom ≫
        (((T.pullbackIso Sum.inl).hom.app V).hom ⊗ₘ ((T.pullbackIso Sum.inr).hom.app W).hom) := by
  -- `Action.externalProduct` must unfold to the tensor product of the two restrictions.
  dsimp only [externalTensorIso, Action.externalProduct]
  simp

/-- The underlying morphism of the inverse of `externalTensorIso` is the tensor product of the
inverse comparisons for the two inclusions, followed by the tensor map of the functor for
`I ⊕ J`. -/
@[simp]
theorem externalTensorIso_inv_hom (V : PowerRep R H I) (W : PowerRep R H J) :
    (T.externalTensorIso V W).inv.hom =
      (((T.pullbackIso Sum.inl).inv.app V).hom ⊗ₘ ((T.pullbackIso Sum.inr).inv.app W).hom) ≫
        (μ (T.functor (I ⊕ J)) _ _).hom := by
  -- `Action.externalProduct` must unfold to the tensor product of the two restrictions.
  dsimp only [externalTensorIso, Action.externalProduct]
  simp

/-- The comparison `externalTensorIso` is natural in both representations. -/
@[reassoc]
theorem externalTensorIso_hom_naturality {V V' : PowerRep R H I} {W W' : PowerRep R H J}
    (a : V ⟶ V') (b : W ⟶ W') :
    (T.functor (I ⊕ J)).map (PowerRep.externalTensorMap a b) ≫ (T.externalTensorIso V' W').hom =
      (T.externalTensorIso V W).hom ≫
        Action.externalProductHom ((T.functor I).map a) ((T.functor J).map b) := by
  have h := congrArg Action.Hom.hom (δ_natural (T.functor (I ⊕ J))
    ((repPullbackProjective R H (Sum.inl : I → I ⊕ J)).map a)
    ((repPullbackProjective R H (Sum.inr : J → I ⊕ J)).map b))
  simp only [Action.comp_hom, Action.tensorHom_hom] at h
  ext
  simp only [PowerRep.externalTensorMap_def, Action.comp_hom, externalTensorIso_hom_hom,
    Action.externalProductHom_hom]
  -- The object of `Action.externalProduct` must unfold to the tensor product of the two objects.
  dsimp only [Action.externalProduct, Action.tensorObj_V, Action.res_obj_V]
  rw [← reassoc_of% h, tensorHom_comp_tensorHom, T.pullbackIso_hom_naturality,
    T.pullbackIso_hom_naturality]
  -- The middle objects are written once with `Action.res` and once without it. `Action.res_obj_V`
  -- identifies them, but `rw` does not see this inside the types.
  exact (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Diagonal fusion: the functor for `I`, at the pullback of the external tensor product of `V` and
`W` along the fold map `I ⊕ I → I`, is the tensor product of the values at `V` and `W`. -/
noncomputable def diagonalFusionIso (V W : PowerRep R H I) :
    (T.functor I).obj ((repPullbackProjective R H (Sum.elim id id)).obj
        (PowerRep.externalTensor V W)) ≅ (T.functor I).obj V ⊗ (T.functor I).obj W :=
  -- `Functor.comp_obj` identifies the target of the first isomorphism with the source of the
  -- second.
  (T.pullbackIso (Sum.elim id id)).app _ ≪≫
    (Action.res E (funLeftMonoidHom Γ (Sum.elim id id))).mapIso (T.externalTensorIso V W) ≪≫
      Action.externalProductFoldIso _ _

/-- The underlying morphism of `diagonalFusionIso` is the comparison for the fold map, followed by
the comparison for the external tensor product. -/
@[simp]
theorem diagonalFusionIso_hom_hom (V W : PowerRep R H I) :
    (T.diagonalFusionIso V W).hom.hom =
      ((T.pullbackIso (Sum.elim id id)).hom.app (PowerRep.externalTensor V W)).hom ≫
        (T.externalTensorIso V W).hom.hom := by
  simp only [diagonalFusionIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Action.comp_hom,
    Action.res_map_hom, Action.externalProductFoldIso_hom_hom]
  -- The identity is stated at `X.V ⊗ Y.V`, which `Action.externalProduct_V` identifies with the
  -- object of the external product.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- The underlying morphism of the inverse of `diagonalFusionIso` is the inverse comparison for the
external tensor product, followed by the inverse comparison for the fold map. -/
@[simp]
theorem diagonalFusionIso_inv_hom (V W : PowerRep R H I) :
    (T.diagonalFusionIso V W).inv.hom =
      (T.externalTensorIso V W).inv.hom ≫
        ((T.pullbackIso (Sum.elim id id)).inv.app (PowerRep.externalTensor V W)).hom := by
  simp only [diagonalFusionIso, Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Action.comp_hom,
    Action.res_map_hom, Action.externalProductFoldIso_inv_hom, Category.assoc]
  -- The identity is stated at `X.V ⊗ Y.V`, which `Action.externalProduct_V` identifies with the
  -- object of the external product.
  exact Category.id_comp _

/-- The fusion isomorphism `diagonalFusionIso` is natural in both representations. -/
@[reassoc]
theorem diagonalFusionIso_hom_naturality {V V' W W' : PowerRep R H I} (a : V ⟶ V') (b : W ⟶ W') :
    (T.functor I).map ((repPullbackProjective R H (Sum.elim id id)).map
        (PowerRep.externalTensorMap a b)) ≫ (T.diagonalFusionIso V' W').hom =
      (T.diagonalFusionIso V W).hom ≫ ((T.functor I).map a ⊗ₘ (T.functor I).map b) := by
  have h := (T.pullbackIso (Sum.elim id id)).hom.naturality (PowerRep.externalTensorMap a b)
  rw [Functor.comp_map, Functor.comp_map] at h
  simp only [diagonalFusionIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h, ← Functor.map_comp_assoc, externalTensorIso_hom_naturality,
    Functor.map_comp_assoc, Action.externalProductFoldIso_hom_naturality]

variable {K : Type} [Finite K]

/-- The comparison for three blocks of legs, with the last two grouped together. -/
noncomputable def externalTensorTripleIso (V : PowerRep R H I) (W : PowerRep R H J)
    (U : PowerRep R H K) :
    (T.functor (I ⊕ J ⊕ K)).obj (PowerRep.externalTensor V (PowerRep.externalTensor W U)) ≅
      Action.externalProduct ((T.functor I).obj V)
        (Action.externalProduct ((T.functor J).obj W) ((T.functor K).obj U)) :=
  T.externalTensorIso V (PowerRep.externalTensor W U) ≪≫
    { hom := Action.externalProductHom (𝟙 _) (T.externalTensorIso W U).hom
      inv := Action.externalProductHom (𝟙 _) (T.externalTensorIso W U).inv
      hom_inv_id := by
        rw [← Action.externalProductHom_comp, Category.id_comp, Iso.hom_inv_id,
          Action.externalProductHom_id]
      inv_hom_id := by
        rw [← Action.externalProductHom_comp, Category.id_comp, Iso.inv_hom_id,
          Action.externalProductHom_id] }

/-- The underlying comparison first separates the first block, then the last two. -/
@[simp]
theorem externalTensorTripleIso_hom_hom (V : PowerRep R H I) (W : PowerRep R H J)
    (U : PowerRep R H K) :
    (T.externalTensorTripleIso V W U).hom.hom =
      (T.externalTensorIso V (PowerRep.externalTensor W U)).hom.hom ≫
        (𝟙 ((T.functor I).obj V).V ⊗ₘ (T.externalTensorIso W U).hom.hom) := by
  rw [externalTensorTripleIso, Iso.trans_hom, Action.comp_hom]
  rw [Action.externalProductHom_hom, Action.id_hom]
  -- The middle object is written as an external product on one side and a tensor on the other.
  -- Their underlying objects agree by Action.externalProduct_V, which cannot rewrite the types.
  exact Eq.refl _

/-- The inverse comparison first combines the last two blocks. -/
@[simp]
theorem externalTensorTripleIso_inv_hom (V : PowerRep R H I) (W : PowerRep R H J)
    (U : PowerRep R H K) :
    (T.externalTensorTripleIso V W U).inv.hom =
      (𝟙 ((T.functor I).obj V).V ⊗ₘ (T.externalTensorIso W U).inv.hom) ≫
        (T.externalTensorIso V (PowerRep.externalTensor W U)).inv.hom := by
  rw [externalTensorTripleIso, Iso.trans_inv, Action.comp_hom]
  rw [Action.externalProductHom_hom, Action.id_hom]
  -- The middle object is written as an external product on one side and a tensor on the other.
  -- Their underlying objects agree by Action.externalProduct_V, which cannot rewrite the types.
  exact Eq.refl _

/-- The three-block comparison is natural in all three representations. -/
@[reassoc]
theorem externalTensorTripleIso_hom_naturality {V V' : PowerRep R H I}
    {W W' : PowerRep R H J} {U U' : PowerRep R H K}
    (a : V ⟶ V') (b : W ⟶ W') (c : U ⟶ U') :
    (T.functor (I ⊕ J ⊕ K)).map
        (PowerRep.externalTensorMap a (PowerRep.externalTensorMap b c)) ≫
      (T.externalTensorTripleIso V' W' U').hom =
    (T.externalTensorTripleIso V W U).hom ≫ Action.externalProductHom ((T.functor I).map a)
      (Action.externalProductHom ((T.functor J).map b) ((T.functor K).map c)) := by
  simp only [externalTensorTripleIso, Iso.trans_hom, Category.assoc]
  rw [T.externalTensorIso_hom_naturality_assoc]
  rw [← Action.externalProductHom_comp, ← Action.externalProductHom_comp]
  rw [Category.comp_id, Category.id_comp, T.externalTensorIso_hom_naturality]

/-- A coefficient of the image of the three-block representation equals the coefficient of the
three actions with the input transported by the comparison and the output by its inverse. -/
theorem coefficient_externalTensorTriple (V : PowerRep R H I) (W : PowerRep R H J)
    (U : PowerRep R H K) {A B : E}
    (a : A ⟶ ((T.functor (I ⊕ J ⊕ K)).obj
      (PowerRep.externalTensor V (PowerRep.externalTensor W U))).V)
    (b : ((T.functor (I ⊕ J ⊕ K)).obj
      (PowerRep.externalTensor V (PowerRep.externalTensor W U))).V ⟶ B)
    (γ : I ⊕ J ⊕ K → Γ) :
    (Action.externalProduct ((T.functor I).obj V)
      (Action.externalProduct ((T.functor J).obj W) ((T.functor K).obj U))).coefficient
        (a ≫ (T.externalTensorTripleIso V W U).hom.hom)
        ((T.externalTensorTripleIso V W U).inv.hom ≫ b) γ =
      ((T.functor (I ⊕ J ⊕ K)).obj
        (PowerRep.externalTensor V (PowerRep.externalTensor W U))).coefficient a b γ := by
  have h := congrArg Action.Hom.hom (T.externalTensorTripleIso V W U).hom_inv_id
  rw [Action.comp_hom, Action.id_hom] at h
  rw [Action.coefficient_comp_hom_left, ← Category.assoc, h, Category.id_comp]

end PowerRepAction

end TauCeti
