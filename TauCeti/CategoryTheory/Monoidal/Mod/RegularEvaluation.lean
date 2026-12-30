/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
-- `M ⊗_A V` and its quotient map are Mathlib's tensor product of bimodules and its coequalizer
-- map, but `rightModTensorFunctor` and `tensorπ` are not exposed. Unfolding them identifies
-- `A ⊗_A V` with `(regular A).tensorBimod V`, so that Mathlib's left unitor of bimodules
-- `LeftUnitorBimod` gives the isomorphism `A ⊗_A V ≅ V`.
import all TauCeti.CategoryTheory.Monoidal.Bimod
import all TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor

/-!
# Module functors evaluated at the regular module

Let `A` and `B` be monoid objects in a monoidal category `C`, and let
`F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)` be a lax left-linear functor from right `A`-modules
to right `B`-modules, for the action `X ⊙ₗ M = X ⊗ M` of `C` (`Mod.rightModLeftAction`, used as a
local instance). The value `F(A)` of `F` at the regular right module is a right `B`-module, and
the left multiplication of `A` on itself, a morphism of right `A`-modules `A ⊗ A ⟶ A`
(`Mod.rightModMulHom`), induces through the lineator of `F` a commuting left action

```text
A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A).
```

This makes `F(A)` an `A`-`B`-bimodule, `Bimod.ofRightModFunctor F`. It is the inverse construction
to `Bimod.rightModTensor`, which sends a bimodule `V` to the module functor `M ↦ M ⊗_A V`:

* left-linear natural transformations induce morphisms of bimodules
  (`Bimod.ofRightModFunctorMap`), functorially;
* evaluating `- ⊗_A V` at `A` gives back `V`: `A ⊗_A V ≅ V` as bimodules
  (`Bimod.ofRightModFunctorRightModTensorIso`), naturally in `V`;
* for every right `A`-module `M`, the map `M ⊗ F(A) ⟶ F(M ⊗ A) ⟶ F(M)` induced by the action of
  `A` on `M` (`Bimod.ofRightModFunctorAct`) is balanced, so it descends to a natural transformation
  `M ⊗_A F(A) ⟶ F(M)` (`Bimod.rightModTensorOfRightModFunctorHom`). It is left-linear, natural in
  `F`, and invertible at the regular module.

If `F` preserves coequalizers and its lineator is invertible on free modules `X ⊗ A` (for instance,
a right exact module functor), the comparison `M ⊗_A F(A) ⟶ F(M)` is invertible for every `M`
(`Bimod.rightModTensorOfRightModFunctorIso`): presenting `M` as the coequalizer of the free modules
`(M ⊗ A) ⊗ A ⇉ M ⊗ A` (`Mod.isColimitRightModSmulHomCofork`), both sides are coequalizers of
`(M ⊗ A) ⊗ F(A) ⇉ M ⊗ F(A)`. For such `F`, evaluation at `A` is moreover a bijection between
left-linear natural transformations `F ⟶ G` and morphisms of bimodules `F(A) ⟶ G(A)`
(`Bimod.ofRightModFunctorMapEquiv`). This is the module-functor/bimodule correspondence of
Etingof–Gelaki–Nikshych–Ostrik, Proposition 7.11.1, for such functors `F` and for transformations
out of them. For modules over a preadditive category, rather than internal modules
in a monoidal category, the corresponding constructions are `TauCeti.ModCat.Bimod.eilenbergWatts`
and `TauCeti.ModCat.Bimod.tensorLeftEilenbergWattsHom`.

## Main definitions

* `Bimod.ofRightModFunctorAct F M : M ⊗ F(A) ⟶ F(M)`, a morphism of right `B`-modules.
* `Bimod.ofRightModFunctor F : Bimod A B`, the bimodule `F(A)`.
* `Bimod.ofRightModFunctorMap τ : ofRightModFunctor F ⟶ ofRightModFunctor G` for a left-linear
  `τ : F ⟶ G`.
* `Bimod.rightModTensorOfRightModFunctorHom F : rightModTensor (ofRightModFunctor F) ⟶ F`.
* `Bimod.ofRightModFunctorRightModTensorIso V : ofRightModFunctor (rightModTensor V) ≅ V`.
* `Bimod.rightModTensorOfRightModFunctorIso F : rightModTensor (ofRightModFunctor F) ≅ F`, for `F`
  preserving coequalizers with lineator invertible on free modules.
* `Bimod.ofRightModFunctorMapEquiv G`: for such `F`, left-linear transformations `F ⟶ G` are
  morphisms of bimodules `F(A) ⟶ G(A)`.

## Main statements

* `Bimod.isLeftLinear_rightModTensorOfRightModFunctorHom`: the comparison is left-linear.
* `Bimod.rightModTensorOfRightModFunctorHom_naturality`: it is
  natural in `F`.
* `Bimod.isIso_rightModTensorOfRightModFunctorHom_app_regular`: it is invertible at `A`.
* `Bimod.ofRightModFunctorMap_rightModTensorOfRightModFunctorHom`: at `A` it is the isomorphism
  `A ⊗_A F(A) ≅ F(A)`.
* `Bimod.isIso_rightModTensorOfRightModFunctorHom`: it is invertible when `F` preserves
  coequalizers and its lineator is invertible on free modules.
* `Bimod.ofRightModFunctorRightModTensorIso_hom_naturality`: `A ⊗_A V ≅ V` is natural in `V`.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 7.11 and Proposition 7.11.1.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits MonObj
open Functor.LaxLeftLinear

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

attribute [local instance] Mod.rightModLeftAction

section Evaluation

variable (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C]

/-- The morphism of right `B`-modules `M ⊗ F(A) ⟶ F(M ⊗ A) ⟶ F(M)` induced by the action of `A` on
a right `A`-module `M`, where `F(A)` is the value of `F` at the regular right module. -/
noncomputable def ofRightModFunctorAct (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊙ₗ F.obj (Mod.regular (mop A.X)) ⟶ F.obj M :=
  μₗ F (unmop M.X) (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModSmulHom M)

/-- `ofRightModFunctorAct F M` is the lineator of `F` followed by `F` of the action of `A` on
`M`. -/
theorem ofRightModFunctorAct_def (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ofRightModFunctorAct F M =
      μₗ F (unmop M.X) (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModSmulHom M) := (rfl)

/-- `ofRightModFunctorAct F M` is natural in `M`. -/
@[reassoc]
theorem actionHomLeft_ofRightModFunctorAct {M N : Mod Cᴹᵒᵖ (mop A.X)} (f : M ⟶ N) :
    f.hom.unmop ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ ofRightModFunctorAct F N =
      ofRightModFunctorAct F M ≫ F.map f := by
  rw [ofRightModFunctorAct, μₗ_naturality_left_assoc, ← F.map_comp,
    Mod.actionHomLeft_rightModSmulHom, F.map_comp, ofRightModFunctorAct, Category.assoc]

/-- The lineator of `F` transports an identity `(f ⊗ A) ≫ s = α ≫ (X ⊗ m) ≫ s` of morphisms of
right `A`-modules out of `(X ⊗ A) ⊗ A`, where `m : A ⊗ A ⟶ A` is the multiplication, to the
corresponding identity for the action of `A` on `F(A)`. -/
private theorem actionHomLeft_μₗ_map {X : C} {M : Mod Cᴹᵒᵖ (mop A.X)} (f : X ⊗ A.X ⟶ X)
    (s : X ⊙ₗ Mod.regular (mop A.X) ⟶ M)
    (h : f ⊵ₗ Mod.regular (mop A.X) ≫ s =
      (αₗ X A.X (Mod.regular (mop A.X))).hom ≫ X ⊴ₗ Mod.rightModMulHom A.X ≫ s) :
    f ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ μₗ F X (Mod.regular (mop A.X)) ≫ F.map s =
      (αₗ X A.X (F.obj (Mod.regular (mop A.X)))).hom ≫
        X ⊴ₗ (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)) ≫
          μₗ F X (Mod.regular (mop A.X)) ≫ F.map s := by
  rw [μₗ_naturality_left_assoc, ← F.map_comp, h, F.map_comp, F.map_comp,
    actionHomRight_comp_assoc, μₗ_naturality_right_assoc]
  exact μₗ_associativity_assoc F X A.X _ _

/-- `ofRightModFunctorAct F M` is balanced: the two maps `(M ⊗ A) ⊗ F(A) ⟶ F(M)`, through the
action of `A` on `M` and through the action of `A` on `F(A)`, agree. -/
@[reassoc]
theorem actionHomLeft_smul_ofRightModFunctorAct (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ ofRightModFunctorAct F M =
      (αₗ (unmop M.X) A.X (F.obj (Mod.regular (mop A.X)))).hom ≫
        unmop M.X ⊴ₗ (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)) ≫
          ofRightModFunctorAct F M :=
  actionHomLeft_μₗ_map F _ _ (Mod.actionHomLeft_smul_rightModSmulHom M)

/-- `ofRightModFunctorAct F` is compatible with the action of `C`: on `X ⊗ M` it is the action of
`X` on `ofRightModFunctorAct F M` followed by the lineator of `F`. -/
theorem ofRightModFunctorAct_actionObj (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ofRightModFunctorAct F (X ⊙ₗ M) =
      (αₗ X (unmop M.X) (F.obj (Mod.regular (mop A.X)))).hom ≫
        X ⊴ₗ ofRightModFunctorAct F M ≫ μₗ F X M := by
  rw [ofRightModFunctorAct, Mod.rightModSmulHom_actionObj, F.map_comp, ofRightModFunctorAct,
    actionHomRight_comp_assoc, μₗ_naturality_right]
  exact μₗ_associativity_assoc F X (unmop M.X) _ _

/-- Composites `X ⊗ F(A) ⟶ F(X ⊗ A) ⟶ F(M)` of the lineator with `F` of a morphism of right
modules are natural in `F`. -/
@[reassoc]
private theorem μₗ_map_comp_app {X : C} {M : Mod Cᴹᵒᵖ (mop A.X)}
    {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [G.LaxLeftLinear C] (τ : F ⟶ G)
    [NatTrans.IsLeftLinear τ C] (s : X ⊙ₗ Mod.regular (mop A.X) ⟶ M) :
    (μₗ F X (Mod.regular (mop A.X)) ≫ F.map s) ≫ τ.app M =
      X ⊴ₗ τ.app (Mod.regular (mop A.X)) ≫ μₗ G X (Mod.regular (mop A.X)) ≫ G.map s := by
  rw [Category.assoc, τ.naturality, NatTrans.IsLeftLinear.μₗ_comp_app_assoc]

/-- `ofRightModFunctorAct F M` is natural in `F` for left-linear natural transformations. -/
@[reassoc]
theorem ofRightModFunctorAct_comp_app {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)}
    [G.LaxLeftLinear C] (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ofRightModFunctorAct F M ≫ τ.app M =
      unmop M.X ⊴ₗ τ.app (Mod.regular (mop A.X)) ≫ ofRightModFunctorAct G M :=
  μₗ_map_comp_app F τ (Mod.rightModSmulHom M)

/-- The action `A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A)` is natural in `F` for left-linear natural
transformations. -/
@[reassoc]
theorem μₗ_map_rightModMulHom_comp_app {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)}
    [G.LaxLeftLinear C] (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)) ≫
        τ.app (Mod.regular (mop A.X)) =
      A.X ⊴ₗ τ.app (Mod.regular (mop A.X)) ≫
        μₗ G A.X (Mod.regular (mop A.X)) ≫ G.map (Mod.rightModMulHom A.X) :=
  μₗ_map_comp_app F τ (Mod.rightModMulHom A.X)

/-- The unit of `A` acts trivially on `F(A)`, for the action
`A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A)`. -/
@[reassoc]
theorem actionHomLeft_one_μₗ_map_rightModMulHom :
    η[A.X] ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ μₗ F A.X (Mod.regular (mop A.X)) ≫
        F.map (Mod.rightModMulHom A.X) =
      (λₗ (F.obj (Mod.regular (mop A.X)))).hom := by
  rw [μₗ_naturality_left_assoc, ← F.map_comp, Mod.actionHomLeft_one_rightModMulHom, μₗ_unitality]

/-- The action `A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A)` is associative. -/
@[reassoc]
theorem actionHomLeft_mul_μₗ_map_rightModMulHom :
    μ[A.X] ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ μₗ F A.X (Mod.regular (mop A.X)) ≫
        F.map (Mod.rightModMulHom A.X) =
      (αₗ A.X A.X (F.obj (Mod.regular (mop A.X)))).hom ≫
        A.X ⊴ₗ (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)) ≫
          μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X) :=
  actionHomLeft_μₗ_map F _ _ (Mod.actionHomLeft_mul_rightModMulHom A.X)

/-- The value `F(A)` of a lax left-linear functor `F` from right `A`-modules to right `B`-modules at
the regular right module, an `A`-`B`-bimodule: `B` acts through the module structure of `F(A)`, and
`A` acts by `A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A)`, the lineator of `F` followed by `F` of the left
multiplication of `A`, a morphism of right `A`-modules. -/
-- An abbreviation, as for `Bimod.ofRightMod`, so that the carrier is reducibly `F(A)`.
noncomputable abbrev ofRightModFunctor : Bimod A B where
  X := unmop (F.obj (Mod.regular (mop A.X))).X
  actLeft := (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)).hom.unmop
  one_actLeft := by
    simpa only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionUnitIso_hom_hom] using
      congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_one_μₗ_map_rightModMulHom F)
  left_assoc := by
    simpa only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
      Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom]
      using congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_mul_μₗ_map_rightModMulHom F)
  actRight := γ[mop B.X, (F.obj (Mod.regular (mop A.X))).X].unmop
  actRight_one := ((ofRightMod B).obj (F.obj (Mod.regular (mop A.X)))).actRight_one
  right_assoc := ((ofRightMod B).obj (F.obj (Mod.regular (mop A.X)))).right_assoc
  middle_assoc := (Mod.rightModLeftAction_smul_comp_hom_unmop _).symm

/-- The carrier of `ofRightModFunctor F` is `F(A)`. -/
@[simp]
theorem ofRightModFunctor_X : (ofRightModFunctor F).X = unmop (F.obj (Mod.regular (mop A.X))).X :=
  (rfl)

/-- The left action of `A` on `F(A)` is `A ⊗ F(A) ⟶ F(A ⊗ A) ⟶ F(A)`. -/
@[simp]
theorem ofRightModFunctor_actLeft : (ofRightModFunctor F).actLeft =
    (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)).hom.unmop := (rfl)

/-- The right action of `B` on `F(A)` is its action as a right `B`-module. -/
@[simp]
theorem ofRightModFunctor_actRight :
    (ofRightModFunctor F).actRight = γ[mop B.X, (F.obj (Mod.regular (mop A.X))).X].unmop := (rfl)

variable {F} {G H : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [G.LaxLeftLinear C]
  [H.LaxLeftLinear C]

/-- A left-linear natural transformation `τ : F ⟶ G` induces the morphism of bimodules
`F(A) ⟶ G(A)` given by its component at the regular right module. -/
noncomputable def ofRightModFunctorMap (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    ofRightModFunctor F ⟶ ofRightModFunctor G where
  hom := (τ.app (Mod.regular (mop A.X))).hom.unmop
  left_act_hom := by
    simpa only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom] using
      congrArg (fun f ↦ f.hom.unmop) (μₗ_map_rightModMulHom_comp_app F τ)
  right_act_hom := ((ofRightMod B).map (τ.app (Mod.regular (mop A.X)))).right_act_hom

/-- The underlying morphism of `ofRightModFunctorMap τ` is the component of `τ` at `A`. -/
@[simp]
theorem ofRightModFunctorMap_hom (τ : F ⟶ G) [NatTrans.IsLeftLinear τ C] :
    (ofRightModFunctorMap τ).hom = (τ.app (Mod.regular (mop A.X))).hom.unmop := (rfl)

variable (F) in
/-- `ofRightModFunctorMap` preserves identities. -/
@[simp]
theorem ofRightModFunctorMap_id : ofRightModFunctorMap (𝟙 F) = 𝟙 (ofRightModFunctor F) :=
  (rfl)

/-- `ofRightModFunctorMap` preserves composition. -/
@[simp, reassoc]
theorem ofRightModFunctorMap_comp (τ : F ⟶ G) (σ : G ⟶ H) [NatTrans.IsLeftLinear τ C]
    [NatTrans.IsLeftLinear σ C] :
    ofRightModFunctorMap (τ ≫ σ) = ofRightModFunctorMap τ ≫ ofRightModFunctorMap σ :=
  (rfl)

variable (F)

/-- `ofRightModFunctorAct F M` in the ambient category, with source `M ⊗ F(A)`. -/
private noncomputable def actUnmop (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊗ (ofRightModFunctor F).X ⟶ unmop (F.obj M).X :=
  (ofRightModFunctorAct F M).hom.unmop

private theorem actUnmop_balanced (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ▷ (ofRightModFunctor F).X ≫ actUnmop F M =
      (α_ (unmop M.X) A.X (ofRightModFunctor F).X).hom ≫
        unmop M.X ◁ (ofRightModFunctor F).actLeft ≫ actUnmop F M := by
  have h := congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_smul_ofRightModFunctorAct F M)
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    Mod.rightModLeftAction_actionHomRight_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom] at h
  exact h

private theorem actUnmop_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (α_ (unmop M.X) (ofRightModFunctor F).X B.X).hom ≫
        unmop M.X ◁ (ofRightModFunctor F).actRight ≫ actUnmop F M =
      actUnmop F M ▷ B.X ≫ γ[mop B.X, (F.obj M).X].unmop :=
  Mod.rightModLeftAction_smul_comp_hom_unmop (ofRightModFunctorAct F M)

private theorem actUnmop_naturality {M N : Mod Cᴹᵒᵖ (mop A.X)} (f : M ⟶ N) :
    f.hom.unmop ▷ (ofRightModFunctor F).X ≫ actUnmop F N = actUnmop F M ≫ (F.map f).hom.unmop :=
  congrArg (fun f ↦ f.hom.unmop) (actionHomLeft_ofRightModFunctorAct F f)

private theorem actUnmop_actionObj (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    actUnmop F (X ⊙ₗ M) = (α_ X (unmop M.X) (ofRightModFunctor F).X).hom ≫
      X ◁ actUnmop F M ≫ (μₗ F X M).hom.unmop := by
  have h := congrArg (fun f ↦ f.hom.unmop) (ofRightModFunctorAct_actionObj F X M)
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionAssocIso_hom_hom,
    Mod.rightModLeftAction_actionHomRight_hom] at h
  exact h

end Evaluation

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Comparison

variable (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C]

/-- The comparison `M ⊗_A F(A) ⟶ F(M)` of underlying objects, induced by `ofRightModFunctorAct`. -/
private noncomputable def appHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop ((rightModTensor (ofRightModFunctor F)).obj M).X ⟶ unmop (F.obj M).X :=
  rightModTensorDesc _ (actUnmop F M) (actUnmop_balanced F M)

@[reassoc]
private theorem rightModTensorπ_appHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ _ M ≫ appHom F M = actUnmop F M :=
  rightModTensorπ_rightModTensorDesc _ _ _

private theorem appHom_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop B.X, ((rightModTensor (ofRightModFunctor F)).obj M).X].unmop ≫ appHom F M =
      appHom F M ▷ B.X ≫ γ[mop B.X, (F.obj M).X].unmop := by
  rw [← cancel_epi (rightModTensorπ _ M ▷ B.X), rightModTensorπ_whiskerRight_smul_assoc,
    rightModTensorπ_appHom, ← comp_whiskerRight_assoc, rightModTensorπ_appHom, actUnmop_smul]

/-- The comparison `M ⊗_A F(A) ⟶ F(M)` between tensoring with the bimodule `F(A)` and `F`, induced
by the balanced maps `ofRightModFunctorAct F M : M ⊗ F(A) ⟶ F(M)`. -/
noncomputable def rightModTensorOfRightModFunctorHom :
    rightModTensor (ofRightModFunctor F) ⟶ F where
  app M := Mod.Hom.mk' (appHom F M).mop (Quiver.Hom.unmop_inj (appHom_smul F M))
  naturality M N f := by
    ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.Hom.mk'_hom, Quiver.Hom.unmop_mop]
    rw [rightModTensorπ_map_hom_assoc, rightModTensorπ_appHom, rightModTensorπ_appHom_assoc,
      actUnmop_naturality]

/-- On representatives, the comparison `M ⊗_A F(A) ⟶ F(M)` is `ofRightModFunctorAct F M`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ _ M ≫ ((rightModTensorOfRightModFunctorHom F).app M).hom.unmop =
      (ofRightModFunctorAct F M).hom.unmop :=
  rightModTensorπ_appHom F M

/-- The comparison `M ⊗_A F(A) ⟶ F(M)` is a left-linear natural transformation. -/
theorem isLeftLinear_rightModTensorOfRightModFunctorHom :
    letI := rightModTensorLaxLeftLinear (ofRightModFunctor F)
    NatTrans.IsLeftLinear (rightModTensorOfRightModFunctorHom F) C := by
  let _ := rightModTensorLaxLeftLinear (ofRightModFunctor F)
  refine ⟨fun X M ↦ ?_⟩
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_whiskerLeft_hom_ext
  simp only [rightModTensorLaxLeftLinear_μₗ, Mod.comp_hom', unmop_comp,
    Mod.rightModLeftAction_actionHomRight_hom]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom, ← whiskerLeft_comp_assoc,
    rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom]
  exact (Iso.inv_comp_eq _).2 (actUnmop_actionObj F X M)

variable {F} in
/-- The comparison `M ⊗_A F(A) ⟶ F(M)` is natural in `F`. -/
@[reassoc]
theorem rightModTensorOfRightModFunctorHom_naturality
    {G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)} [G.LaxLeftLinear C] (τ : F ⟶ G)
    [NatTrans.IsLeftLinear τ C] :
    rightModTensorMap (ofRightModFunctorMap τ) ≫ rightModTensorOfRightModFunctorHom G =
      rightModTensorOfRightModFunctorHom F ≫ τ := by
  ext M : 2
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  simp only [NatTrans.comp_app, Mod.comp_hom', unmop_comp,
    rightModTensorπ_rightModTensorMap_app_hom_assoc, ofRightModFunctorMap_hom,
    rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom,
    rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom_assoc]
  exact (congrArg (fun f ↦ f.hom.unmop) (ofRightModFunctorAct_comp_app F τ M)).symm

end Comparison

section Regular

variable (V : Bimod A B)

/-- The quotient map `A ⊗ V ⟶ A ⊗_A V`, with source written as a tensor product with `A`. -/
private noncomputable def regularπ :
    letI := rightModTensorLaxLeftLinear V
    A.X ⊗ V.X ⟶ (ofRightModFunctor (rightModTensor V)).X :=
  rightModTensorπ V (Mod.regular (mop A.X))

-- `rightModTensor_whiskerLeft_hom_ext` restated with `regularπ`: the `rw` steps in the proof of
-- `ofRightModFunctorRightModTensorIso` need the source of `regularπ` written as `A.X ⊗ V.X`.
private theorem whiskerLeft_regularπ_hom_ext {X Z : C}
    {f g : letI := rightModTensorLaxLeftLinear V; X ⊗ (ofRightModFunctor (rightModTensor V)).X ⟶ Z}
    (h : X ◁ regularπ V ≫ f = X ◁ regularπ V ≫ g) : f = g :=
  rightModTensor_whiskerLeft_hom_ext V h

private theorem whiskerRight_regularπ_hom_ext {X Z : C}
    {f g : letI := rightModTensorLaxLeftLinear V; (ofRightModFunctor (rightModTensor V)).X ⊗ X ⟶ Z}
    (h : regularπ V ▷ X ≫ f = regularπ V ▷ X ≫ g) : f = g :=
  (cancel_epi (rightModTensorπ V (Mod.regular (mop A.X)) ▷ X)).1 h

/-- Mathlib's left unitor `A ⊗_A V ⟶ V` of bimodules, the action of `A` on `V`. -/
private noncomputable def regularHom :
    letI := rightModTensorLaxLeftLinear V
    (ofRightModFunctor (rightModTensor V)).X ⟶ V.X :=
  LeftUnitorBimod.hom V

/-- Mathlib's inverse left unitor `V ⟶ A ⊗_A V` of bimodules, inserting the unit of `A`. -/
private noncomputable def regularInv :
    letI := rightModTensorLaxLeftLinear V
    V.X ⟶ (ofRightModFunctor (rightModTensor V)).X :=
  LeftUnitorBimod.inv V

@[reassoc]
private theorem regularπ_regularHom : regularπ V ≫ regularHom V = V.actLeft :=
  coequalizer.π_desc _ _

@[reassoc]
private theorem whiskerLeft_regularπ_actLeft :
    letI := rightModTensorLaxLeftLinear V
    A.X ◁ regularπ V ≫ (ofRightModFunctor (rightModTensor V)).actLeft =
      (α_ A.X A.X V.X).inv ≫ μ[A.X] ▷ V.X ≫ regularπ V := by
  let _ := rightModTensorLaxLeftLinear V
  have h := whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc V A.X
    (Mod.regular (mop A.X)) ((rightModTensor V).map (Mod.rightModMulHom A.X)).hom.unmop
  rw [rightModTensorπ_map_hom, Mod.rightModMulHom_hom_unmop] at h
  rw [ofRightModFunctor_actLeft, Mod.comp_hom', unmop_comp, rightModTensorLaxLeftLinear_μₗ]
  exact h

@[reassoc]
private theorem regularπ_whiskerRight_actRight :
    letI := rightModTensorLaxLeftLinear V
    regularπ V ▷ B.X ≫ (ofRightModFunctor (rightModTensor V)).actRight =
      (α_ A.X V.X B.X).hom ≫ A.X ◁ V.actRight ≫ regularπ V :=
  rightModTensorπ_whiskerRight_smul V (Mod.regular (mop A.X))

/-- Evaluating the relative tensor product functor `- ⊗_A V` at the regular right module gives back
the bimodule `V`: the isomorphism of bimodules `A ⊗_A V ≅ V` induced by the action of `A` on
`V`. -/
noncomputable def ofRightModFunctorRightModTensorIso :
    letI := rightModTensorLaxLeftLinear V
    ofRightModFunctor (rightModTensor V) ≅ V :=
  letI := rightModTensorLaxLeftLinear V
  isoOfIso
    { hom := regularHom V
      inv := regularInv V
      hom_inv_id := LeftUnitorBimod.hom_inv_id V
      inv_hom_id := LeftUnitorBimod.inv_hom_id V }
    (by
      apply whiskerLeft_regularπ_hom_ext
      dsimp only
      rw [whiskerLeft_regularπ_actLeft_assoc, regularπ_regularHom, ← whiskerLeft_comp_assoc,
        regularπ_regularHom, Bimod.left_assoc, Iso.inv_hom_id_assoc])
    (by
      apply whiskerRight_regularπ_hom_ext
      dsimp only
      rw [regularπ_whiskerRight_actRight_assoc, regularπ_regularHom, ← comp_whiskerRight_assoc,
        regularπ_regularHom, Bimod.middle_assoc])

/-- On representatives, `A ⊗_A V ≅ V` is the action of `A` on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_ofRightModFunctorRightModTensorIso_hom_hom :
    letI := rightModTensorLaxLeftLinear V
    rightModTensorπ V (Mod.regular (mop A.X)) ≫ (ofRightModFunctorRightModTensorIso V).hom.hom =
      V.actLeft :=
  regularπ_regularHom V

/-- The inverse of `A ⊗_A V ≅ V` inserts the unit of `A`. -/
@[simp]
theorem ofRightModFunctorRightModTensorIso_inv_hom :
    letI := rightModTensorLaxLeftLinear V
    (ofRightModFunctorRightModTensorIso V).inv.hom =
      (λ_ V.X).inv ≫ η[A.X] ▷ V.X ≫ rightModTensorπ V (Mod.regular (mop A.X)) :=
  (rfl)

variable {V} {V' : Bimod A B}

/-- The isomorphism `A ⊗_A V ≅ V` is natural in `V`. -/
@[reassoc]
theorem ofRightModFunctorRightModTensorIso_hom_naturality (g : V ⟶ V') :
    letI := rightModTensorLaxLeftLinear V
    letI := rightModTensorLaxLeftLinear V'
    haveI := isLeftLinear_rightModTensorMap g
    ofRightModFunctorMap (rightModTensorMap g) ≫ (ofRightModFunctorRightModTensorIso V').hom =
      (ofRightModFunctorRightModTensorIso V).hom ≫ g := by
  let _ := rightModTensorLaxLeftLinear V
  let _ := rightModTensorLaxLeftLinear V'
  have _ := isLeftLinear_rightModTensorMap g
  ext
  apply rightModTensor_hom_ext V
  simp only [comp_hom', ofRightModFunctorMap_hom]
  rw [rightModTensorπ_rightModTensorMap_app_hom_assoc,
    rightModTensorπ_ofRightModFunctorRightModTensorIso_hom_hom,
    rightModTensorπ_ofRightModFunctorRightModTensorIso_hom_hom_assoc]
  exact (Hom.left_act_hom g).symm

/-- Evaluating the comparison `M ⊗_A F(A) ⟶ F(M)` at `A` gives the isomorphism `A ⊗_A F(A) ≅ F(A)`
of bimodules induced by the action of `A` on `F(A)`. -/
theorem ofRightModFunctorMap_rightModTensorOfRightModFunctorHom
    (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C] :
    letI := rightModTensorLaxLeftLinear (ofRightModFunctor F)
    haveI := isLeftLinear_rightModTensorOfRightModFunctorHom F
    ofRightModFunctorMap (rightModTensorOfRightModFunctorHom F) =
      (ofRightModFunctorRightModTensorIso (ofRightModFunctor F)).hom := by
  let _ := rightModTensorLaxLeftLinear (ofRightModFunctor F)
  have _ := isLeftLinear_rightModTensorOfRightModFunctorHom F
  ext
  apply rightModTensor_hom_ext (ofRightModFunctor F)
  rw [ofRightModFunctorMap_hom, rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom,
    rightModTensorπ_ofRightModFunctorRightModTensorIso_hom_hom, ofRightModFunctor_actLeft]
  exact congrArg (fun s ↦ (μₗ F _ _ ≫ F.map s).hom.unmop) Mod.rightModSmulHom_regular

/-- The comparison `M ⊗_A F(A) ⟶ F(M)` is invertible at the regular right module `M = A`. -/
theorem isIso_rightModTensorOfRightModFunctorHom_app_regular
    (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C] :
    IsIso ((rightModTensorOfRightModFunctorHom F).app (Mod.regular (mop A.X))) := by
  let _ := rightModTensorLaxLeftLinear (ofRightModFunctor F)
  have h : ((rightModTensorOfRightModFunctorHom F).app (Mod.regular (mop A.X))).hom =
      ((ofRightModFunctorRightModTensorIso (ofRightModFunctor F)).hom.hom).mop :=
    Quiver.Hom.unmop_inj
      (congrArg Hom.hom (ofRightModFunctorMap_rightModTensorOfRightModFunctorHom F))
  have : IsIso (ofRightModFunctorRightModTensorIso (ofRightModFunctor F)).hom.hom :=
    inferInstanceAs
      (IsIso ((Bimod.forget A).map (ofRightModFunctorRightModTensorIso (ofRightModFunctor F)).hom))
  have : IsIso ((Mod.forget (mop B.X)).map
      ((rightModTensorOfRightModFunctorHom F).app (Mod.regular (mop A.X)))) := by
    rw [Mod.forget_map, h]
    exact (mopFunctor C).map_isIso _
  exact isIso_of_reflects_iso _ (Mod.forget _)

end Regular

section RightExact

/-! ### Right exact module functors

A right `A`-module `M` is the coequalizer of the free right modules `(M ⊗ A) ⊗ A ⇉ M ⊗ A`
(`Mod.isColimitRightModSmulHomCofork`). If `F` preserves coequalizers and its lineator is invertible
on free modules, `F(M)` is therefore the coequalizer of `(M ⊗ A) ⊗ F(A) ⇉ M ⊗ F(A)`, as is
`M ⊗_A F(A)`, and the comparison `M ⊗_A F(A) ⟶ F(M)` is invertible. -/

variable (F : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)) [F.LaxLeftLinear C]

/-- The quotient map `M ⊗ F(A) ⟶ M ⊗_A F(A)` is compatible with the actions of `B`. -/
private theorem rightModTensorπ_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop B.X, (unmop M.X ⊙ₗ F.obj (Mod.regular (mop A.X))).X].unmop ≫
        rightModTensorπ (ofRightModFunctor F) M =
      rightModTensorπ (ofRightModFunctor F) M ▷ B.X ≫
        γ[mop B.X, ((rightModTensor (ofRightModFunctor F)).obj M).X].unmop := by
  rw [Mod.rightModLeftAction_actionObj_smul, rightModTensorπ_whiskerRight_smul,
    ofRightModFunctor_actRight, Category.assoc]

/-- The quotient map `M ⊗ F(A) ⟶ M ⊗_A F(A)`, as a morphism of right `B`-modules. -/
private noncomputable def πHom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊙ₗ F.obj (Mod.regular (mop A.X)) ⟶ (rightModTensor (ofRightModFunctor F)).obj M :=
  Mod.Hom.mk' (rightModTensorπ (ofRightModFunctor F) M).mop
    (Quiver.Hom.unmop_inj (rightModTensorπ_smul F M))

private theorem πHom_hom_unmop (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (πHom F M).hom.unmop = rightModTensorπ (ofRightModFunctor F) M := (rfl)

private theorem πHom_hom_ext {M : Mod Cᴹᵒᵖ (mop A.X)} {N : Mod Cᴹᵒᵖ (mop B.X)}
    {f g : (rightModTensor (ofRightModFunctor F)).obj M ⟶ N}
    (h : πHom F M ≫ f = πHom F M ≫ g) : f = g := by
  ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  have h' := congrArg (fun f ↦ f.hom.unmop) h
  simp only [Mod.comp_hom', unmop_comp, πHom_hom_unmop] at h'
  exact h'

@[reassoc]
private theorem πHom_app (M : Mod Cᴹᵒᵖ (mop A.X)) :
    πHom F M ≫ (rightModTensorOfRightModFunctorHom F).app M = ofRightModFunctorAct F M := by
  ext
  apply Quiver.Hom.unmop_inj
  rw [Mod.comp_hom', unmop_comp, πHom_hom_unmop]
  exact rightModTensorπ_rightModTensorOfRightModFunctorHom_app_hom F M

/-- The quotient map `M ⊗ F(A) ⟶ M ⊗_A F(A)` identifies the actions of `A` on `M` and on `F(A)`,
as morphisms of right `B`-modules. -/
private theorem πHom_condition (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ⊵ₗ F.obj (Mod.regular (mop A.X)) ≫ πHom F M =
      (αₗ (unmop M.X) A.X (F.obj (Mod.regular (mop A.X)))).hom ≫
        unmop M.X ⊴ₗ (μₗ F A.X (Mod.regular (mop A.X)) ≫ F.map (Mod.rightModMulHom A.X)) ≫
          πHom F M := by
  ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom,
    Mod.rightModLeftAction_actionAssocIso_hom_hom, Mod.rightModLeftAction_actionHomRight_hom,
    πHom_hom_unmop]
  have h := rightModTensorπ_condition (ofRightModFunctor F) M
  rw [ofRightModFunctor_actLeft, Mod.comp_hom', unmop_comp] at h
  exact h

variable [∀ X : C, IsIso (μₗ F X (Mod.regular (mop A.X)))]

/-- The morphism `F(M ⊗ A) ≅ M ⊗ F(A) ⟶ M ⊗_A F(A)` coequalizes the images under `F` of the two
morphisms `(M ⊗ A) ⊗ A ⇉ M ⊗ A` presenting `M`. -/
private theorem inv_μₗ_πHom_condition (M : Mod Cᴹᵒᵖ (mop A.X)) :
    F.map (γ[mop A.X, M.X].unmop ⊵ₗ Mod.regular (mop A.X)) ≫
        inv (μₗ F (unmop M.X) (Mod.regular (mop A.X))) ≫ πHom F M =
      F.map ((αₗ (unmop M.X) A.X (Mod.regular (mop A.X))).hom ≫
          unmop M.X ⊴ₗ Mod.rightModMulHom A.X) ≫
        inv (μₗ F (unmop M.X) (Mod.regular (mop A.X))) ≫ πHom F M := by
  rw [← cancel_epi (μₗ F (unmop M.X ⊗ A.X) (Mod.regular (mop A.X))),
    ← μₗ_naturality_left_assoc, IsIso.hom_inv_id_assoc, πHom_condition, F.map_comp_assoc,
    μₗ_associativity_assoc, ← μₗ_naturality_right_assoc, IsIso.hom_inv_id_assoc,
    actionHomRight_comp_assoc]

variable [PreservesColimitsOfShape WalkingParallelPair F]

/-- `F(M)` is the coequalizer of the images under `F` of the free modules presenting `M`. -/
private noncomputable def isColimitMap (M : Mod Cᴹᵒᵖ (mop A.X)) :=
  isColimitCoforkMapOfIsColimit F _ (Mod.isColimitRightModSmulHomCofork M)

/-- The inverse `F(M) ⟶ M ⊗_A F(A)` of the comparison, induced by the coequalizer `F(M)`. -/
private noncomputable def invApp (M : Mod Cᴹᵒᵖ (mop A.X)) :
    F.obj M ⟶ (rightModTensor (ofRightModFunctor F)).obj M :=
  Cofork.IsColimit.desc (isColimitMap F M)
    (inv (μₗ F (unmop M.X) (Mod.regular (mop A.X))) ≫ πHom F M) (inv_μₗ_πHom_condition F M)

@[reassoc]
private theorem map_rightModSmulHom_invApp (M : Mod Cᴹᵒᵖ (mop A.X)) :
    F.map (Mod.rightModSmulHom M) ≫ invApp F M =
      inv (μₗ F (unmop M.X) (Mod.regular (mop A.X))) ≫ πHom F M :=
  Cofork.IsColimit.π_desc' (isColimitMap F M) _ _

/-- For a functor `F` from right `A`-modules to right `B`-modules that preserves coequalizers and
whose lineator is invertible on free modules, the comparison `M ⊗_A F(A) ⟶ F(M)` is invertible
for every right `A`-module `M`. -/
instance isIso_rightModTensorOfRightModFunctorHom_app (M : Mod Cᴹᵒᵖ (mop A.X)) :
    IsIso ((rightModTensorOfRightModFunctorHom F).app M) :=
  ⟨invApp F M,
    πHom_hom_ext F (by
      rw [πHom_app_assoc, ofRightModFunctorAct_def, Category.assoc, map_rightModSmulHom_invApp,
        IsIso.hom_inv_id_assoc, Category.comp_id]),
    Cofork.IsColimit.hom_ext (isColimitMap F M) (by
      simp only [Cofork.π_ofπ]
      rw [map_rightModSmulHom_invApp_assoc, πHom_app, ofRightModFunctorAct_def,
        IsIso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm)⟩

/-- For a functor `F` from right `A`-modules to right `B`-modules that preserves coequalizers and
whose lineator is invertible on free modules, the comparison `- ⊗_A F(A) ⟶ F` is a natural
isomorphism. -/
instance isIso_rightModTensorOfRightModFunctorHom :
    IsIso (rightModTensorOfRightModFunctorHom F) :=
  NatIso.isIso_of_isIso_app _

/-- A functor `F` from right `A`-modules to right `B`-modules that preserves coequalizers and whose
lineator is invertible on free modules is tensoring with the bimodule `F(A)`:
`M ⊗_A F(A) ≅ F(M)`, naturally in `M`. This isomorphism is left-linear
(`Bimod.isLeftLinear_rightModTensorOfRightModFunctorHom`). -/
noncomputable def rightModTensorOfRightModFunctorIso :
    rightModTensor (ofRightModFunctor F) ≅ F :=
  asIso (rightModTensorOfRightModFunctorHom F)

@[simp]
theorem rightModTensorOfRightModFunctorIso_hom :
    (rightModTensorOfRightModFunctorIso F).hom = rightModTensorOfRightModFunctorHom F := (rfl)

variable {F} in
/-- For a functor `F` from right `A`-modules to right `B`-modules that preserves coequalizers and
whose lineator is invertible on free modules, and any lax left-linear `G`, evaluation at the regular
module `A` is a bijection between left-linear natural transformations `F ⟶ G` and morphisms of
bimodules `F(A) ⟶ G(A)`. The inverse sends `g` to `F ≅ - ⊗_A F(A) ⟶ - ⊗_A G(A) ⟶ G`. -/
noncomputable def ofRightModFunctorMapEquiv (G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X))
    [G.LaxLeftLinear C] :
    {τ : F ⟶ G // NatTrans.IsLeftLinear τ C} ≃ (ofRightModFunctor F ⟶ ofRightModFunctor G) where
  toFun τ := haveI := τ.property; ofRightModFunctorMap τ.val
  invFun g :=
    letI := rightModTensorLaxLeftLinear (ofRightModFunctor F)
    letI := rightModTensorLaxLeftLinear (ofRightModFunctor G)
    haveI := isLeftLinear_rightModTensorOfRightModFunctorHom F
    haveI := isLeftLinear_rightModTensorOfRightModFunctorHom G
    haveI := isLeftLinear_rightModTensorMap g
    ⟨inv (rightModTensorOfRightModFunctorHom F) ≫ rightModTensorMap g ≫
      rightModTensorOfRightModFunctorHom G, inferInstance⟩
  left_inv τ := by
    have _ := τ.property
    apply Subtype.ext
    dsimp only
    rw [rightModTensorOfRightModFunctorHom_naturality, IsIso.inv_hom_id_assoc]
  right_inv g := by
    let _ := rightModTensorLaxLeftLinear (ofRightModFunctor F)
    let _ := rightModTensorLaxLeftLinear (ofRightModFunctor G)
    have _ := isLeftLinear_rightModTensorOfRightModFunctorHom F
    have _ := isLeftLinear_rightModTensorOfRightModFunctorHom G
    have _ := isLeftLinear_rightModTensorMap g
    dsimp only
    rw [ofRightModFunctorMap_comp, ofRightModFunctorMap_comp,
      ofRightModFunctorMap_rightModTensorOfRightModFunctorHom G,
      ofRightModFunctorRightModTensorIso_hom_naturality,
      ← ofRightModFunctorMap_rightModTensorOfRightModFunctorHom F]
    simp only [← ofRightModFunctorMap_comp_assoc, IsIso.inv_hom_id, ofRightModFunctorMap_id,
      Category.id_comp]

variable {F} in
/-- `ofRightModFunctorMapEquiv` is evaluation at the regular module. -/
@[simp]
theorem ofRightModFunctorMapEquiv_apply (G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X))
    [G.LaxLeftLinear C] (τ : {τ : F ⟶ G // NatTrans.IsLeftLinear τ C}) :
    haveI := τ.property
    ofRightModFunctorMapEquiv G τ = ofRightModFunctorMap τ.val := (rfl)

variable {F} in
/-- The inverse of `ofRightModFunctorMapEquiv` sends a morphism of bimodules `g : F(A) ⟶ G(A)` to
the composite `F ≅ - ⊗_A F(A) ⟶ - ⊗_A G(A) ⟶ G`. -/
@[simp]
theorem ofRightModFunctorMapEquiv_symm_apply_val (G : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X))
    [G.LaxLeftLinear C] (g : ofRightModFunctor F ⟶ ofRightModFunctor G) :
    ((ofRightModFunctorMapEquiv G).symm g).val = inv (rightModTensorOfRightModFunctorHom F) ≫
      rightModTensorMap g ≫ rightModTensorOfRightModFunctorHom G := (rfl)

end RightExact

end Bimod
