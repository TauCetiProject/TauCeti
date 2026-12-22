/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Tensoring right modules with a bimodule

Let `A` and `B` be monoid objects in a monoidal category `C` with coequalizers, such that tensoring
on either side preserves (universe-`0` small) colimits; for instance a rigid abelian monoidal
category. Right `A`-modules are encoded, as in `TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, as
left modules over `mop A.X` in the monoidal opposite `Cᴹᵒᵖ`. An `A`-`B`-bimodule `V` defines the
relative tensor product functor

```text
- ⊗_A V : Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X)
```

(`Bimod.rightModTensor V`), sending a right `A`-module `M` to the coequalizer `M ⊗_A V` of the two
actions of `A` on `M ⊗ A ⊗ V`, with `B` acting through `V`. It is obtained by transporting
Mathlib's tensor product of bimodules `Bimod.tensorBimod` along the identification of right
`A`-modules with bimodules over the trivial monoid and `A` (`Bimod.rightModEquivalence`).

This file records the structure of these functors:

* they depend functorially on `V` (`Bimod.rightModTensorFunctor`);
* tensoring with `V` and then with `W` is tensoring with `V ⊗_B W`
  (`Bimod.rightModTensorCompIso`), and tensoring with the regular bimodule `A` is the identity
  (`Bimod.rightModTensorRegularIso`);
* they are functors of left `C`-module categories, for the action `X ⊙ₗ M = X ⊗ M` of `C` on right
  modules (`Mod.rightModLeftAction`, used as a local instance): the comparison
  `X ⊗ (M ⊗_A V) ≅ (X ⊗ M) ⊗_A V` (`Bimod.rightModTensorLineatorIso`) makes `- ⊗_A V` left-linear
  (`Bimod.rightModTensorLeftLinear`). Morphisms of bimodules induce left-linear natural
  transformations (`Bimod.isLeftLinear_rightModTensorMap`), and the composition and unit
  isomorphisms are left-linear (`Bimod.isLeftLinear_rightModTensorCompIso_hom`,
  `Bimod.isLeftLinear_rightModTensorRegularIso_hom`).

The left-linear functors `- ⊗_A V` are the module functors between categories of right modules
represented by bimodules.

## Main definitions

* `Bimod.rightModTensor V`: the functor `- ⊗_A V` from right `A`-modules to right `B`-modules, and
  `Bimod.rightModTensorπ V M : M ⊗ V ⟶ M ⊗_A V`, the quotient map.
* `Bimod.rightModTensorMap g`: the natural transformation `- ⊗_A V ⟶ - ⊗_A V'` induced by a
  morphism of bimodules `g : V ⟶ V'`, and `Bimod.rightModTensorFunctor A B`, the functor
  `V ↦ - ⊗_A V`.
* `Bimod.rightModTensorCompIso V W : rightModTensor V ⋙ rightModTensor W ≅
  rightModTensor (V.tensorBimod W)` and `Bimod.rightModTensorRegularIso A : rightModTensor
  (regular A) ≅ 𝟭 _`.
* `Bimod.rightModTensorLineatorIso V X M : X ⊙ₗ (M ⊗_A V) ≅ (X ⊙ₗ M) ⊗_A V`, and the left-linear
  structure `Bimod.rightModTensorLeftLinear V` it defines.

## Main statements

* `Bimod.rightModTensor_hom_ext`, `Bimod.rightModTensorπ_condition`, `Bimod.rightModTensorπ_smul`
  and `Bimod.rightModTensorπ_map_hom`: the quotient map is an epimorphism, it identifies the two
  actions of `A`, and it is compatible with the action of `B` and with morphisms of modules;
  `Bimod.rightModTensorπ_rightModTensorMap_app_hom` describes the action of bimodule morphisms.
* `Bimod.rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom` and
  `Bimod.rightModTensorπ_rightModTensorRegularIso_hom_app_hom`: the composition and unit
  isomorphisms on representatives.
* `Bimod.whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom`: the lineator on
  representatives, where it is the inverse associator `X ⊗ (M ⊗ V) ≅ (X ⊗ M) ⊗ V`.
* `Bimod.isLeftLinear_rightModTensorMap`, `Bimod.isLeftLinear_rightModTensorCompIso_hom` and
  `Bimod.isLeftLinear_rightModTensorRegularIso_hom`: the induced natural transformations and the
  composition and unit isomorphisms are left-linear.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Sections 7.8 and 7.11.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite Limits MonObj
open scoped MonoidalLeftAction

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B D : Mon C}

section Functor

/-- The relative tensor product functor `M ↦ M ⊗_A V` from right `A`-modules to right `B`-modules,
for an `A`-`B`-bimodule `V`: Mathlib's tensor product of bimodules, transported along the
identification of right modules with bimodules over the trivial monoid. -/
noncomputable def rightModTensor (V : Bimod A B) :
    Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X) where
  obj M := (toRightMod _ B).obj (((ofRightMod A).obj M).tensorBimod V)
  map f := (toRightMod _ B).map (whiskerRight ((ofRightMod A).map f) V)
  map_id M := by
    rw [(ofRightMod A).map_id, id_whiskerRight_bimod, (toRightMod _ B).map_id]
  map_comp f g := by
    rw [(ofRightMod A).map_comp, comp_whiskerRight_bimod, (toRightMod _ B).map_comp]

variable (V : Bimod A B)

/-- The quotient map `M ⊗ V ⟶ M ⊗_A V`. -/
noncomputable def rightModTensorπ (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ⊗ V.X ⟶ unmop ((rightModTensor V).obj M).X :=
  tensorπ ((ofRightMod A).obj M) V

instance (M : Mod Cᴹᵒᵖ (mop A.X)) : Epi (rightModTensorπ V M) :=
  inferInstanceAs (Epi (tensorπ ((ofRightMod A).obj M) V))

instance (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) : Epi (rightModTensorπ V M ▷ X) :=
  inferInstanceAs (Epi (tensorπ ((ofRightMod A).obj M) V ▷ X))

instance (M : Mod Cᴹᵒᵖ (mop A.X)) (X : C) : Epi (X ◁ rightModTensorπ V M) :=
  inferInstanceAs (Epi (X ◁ tensorπ ((ofRightMod A).obj M) V))

instance (M : Mod Cᴹᵒᵖ (mop A.X)) (X Y : C) : Epi (X ◁ rightModTensorπ V M ▷ Y) :=
  inferInstanceAs (Epi ((tensorLeft X).map _))

/-- Morphisms out of `M ⊗_A V` are determined by their composites with the quotient map. -/
theorem rightModTensor_hom_ext {M : Mod Cᴹᵒᵖ (mop A.X)} {Z : C}
    {f g : unmop ((rightModTensor V).obj M).X ⟶ Z}
    (h : rightModTensorπ V M ≫ f = rightModTensorπ V M ≫ g) : f = g :=
  (cancel_epi _).1 h

/-- Morphisms out of `X ⊗ (M ⊗_A V)` are determined by their composites with the whiskered
quotient map. -/
theorem rightModTensor_whiskerLeft_hom_ext {M : Mod Cᴹᵒᵖ (mop A.X)} {X Z : C}
    {f g : X ⊗ unmop ((rightModTensor V).obj M).X ⟶ Z}
    (h : X ◁ rightModTensorπ V M ≫ f = X ◁ rightModTensorπ V M ≫ g) : f = g :=
  (cancel_epi _).1 h

/-- The quotient map `M ⊗ V ⟶ M ⊗_A V` identifies the action of `A` on `M` with its action on
`V`. -/
@[reassoc]
theorem rightModTensorπ_condition (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop A.X, M.X].unmop ▷ V.X ≫ rightModTensorπ V M =
      (α_ (unmop M.X) A.X V.X).hom ≫ unmop M.X ◁ V.actLeft ≫ rightModTensorπ V M :=
  tensorπ_condition ((ofRightMod A).obj M) V

/-- The monoid `B` acts on `M ⊗_A V` through its action on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ▷ B.X ≫ γ[mop B.X, ((rightModTensor V).obj M).X].unmop =
      (α_ (unmop M.X) V.X B.X).hom ≫ unmop M.X ◁ V.actRight ≫ rightModTensorπ V M :=
  tensorπ_whiskerRight_actRight _ _

/-- A morphism of right `A`-modules acts on `M ⊗_A V` through its action on `M`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_map_hom {M N : Mod Cᴹᵒᵖ (mop A.X)} (f : M ⟶ N) :
    rightModTensorπ V M ≫ ((rightModTensor V).map f).hom.unmop =
      f.hom.unmop ▷ V.X ≫ rightModTensorπ V N :=
  tensorπ_whiskerRight_hom _ _

variable {V} {V' V'' : Bimod A B}

/-- The natural transformation `- ⊗_A V ⟶ - ⊗_A V'` induced by a morphism of bimodules. -/
noncomputable def rightModTensorMap (g : V ⟶ V') : rightModTensor V ⟶ rightModTensor V' where
  app M := (toRightMod _ B).map (whiskerLeft ((ofRightMod A).obj M) g)
  naturality _ _ f := by
    -- Both functors act on morphisms by applying `toRightMod` to a whiskering of bimodules.
    change (toRightMod _ B).map _ ≫ (toRightMod _ B).map _ =
      (toRightMod _ B).map _ ≫ (toRightMod _ B).map _
    rw [← (toRightMod _ B).map_comp, ← (toRightMod _ B).map_comp, whisker_exchange_bimod]

/-- A morphism of bimodules acts on `M ⊗_A V` through its action on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorMap_app_hom (g : V ⟶ V') (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ≫ ((rightModTensorMap g).app M).hom.unmop =
      unmop M.X ◁ g.hom ≫ rightModTensorπ V' M :=
  tensorπ_whiskerLeft_hom _ _

@[simp]
theorem rightModTensorMap_id : rightModTensorMap (𝟙 V) = 𝟙 (rightModTensor V) := by
  ext M : 3
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  simp

@[simp]
theorem rightModTensorMap_comp (g : V ⟶ V') (g' : V' ⟶ V'') :
    rightModTensorMap (g ≫ g') = rightModTensorMap g ≫ rightModTensorMap g' := by
  ext M : 3
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext
  simp

variable (A B) in
/-- The functor `V ↦ - ⊗_A V` from `A`-`B`-bimodules to functors from right `A`-modules to right
`B`-modules. -/
-- The body is exposed so that its `simps` lemmas identify objects and morphisms on the nose.
@[expose, simps]
noncomputable def rightModTensorFunctor :
    Bimod A B ⥤ Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X) where
  obj := rightModTensor
  map := rightModTensorMap

end Functor

section Composition

variable (V : Bimod A B) (W : Bimod B D)

/-- Regarding `M ⊗_A V` as a right `B`-module and back changes only the (trivial) left action, so
it does not change its tensor product with `W`. -/
private noncomputable def compIsoAux (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ((ofRightMod B).obj ((rightModTensor V).obj M)).tensorBimod W ≅
      (((ofRightMod A).obj M).tensorBimod V).tensorBimod W where
  hom := whiskerRight ((rightModEquivalence B).unitIso.inv.app
    (((ofRightMod A).obj M).tensorBimod V)) W
  inv := whiskerRight ((rightModEquivalence B).unitIso.hom.app
    (((ofRightMod A).obj M).tensorBimod V)) W
  hom_inv_id :=
    (comp_whiskerRight_bimod _ _ W).symm.trans
      ((congrArg (whiskerRight · W) ((rightModEquivalence B).unitIso.inv_hom_id_app _)).trans
        id_whiskerRight_bimod)
  inv_hom_id :=
    (comp_whiskerRight_bimod _ _ W).symm.trans
      ((congrArg (whiskerRight · W) ((rightModEquivalence B).unitIso.hom_inv_id_app _)).trans
        id_whiskerRight_bimod)

private theorem tensorπ_compIsoAux_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ W ((rightModTensor V).obj M) ≫ (compIsoAux V W M).hom.hom =
      tensorπ (((ofRightMod A).obj M).tensorBimod V) W := by
  refine (tensorπ_whiskerRight_hom _ W).trans ?_
  rw [rightModEquivalence_unitIso_inv_app_hom]
  -- The rewritten identity has the type of the unit's component, which is only definitionally the
  -- identity of `(M ⊗_A V).X`, so the unit laws are applied up to this unfolding.
  exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-- The component at `M` of `Bimod.rightModTensorCompIso`. -/
private noncomputable def compIsoApp (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (rightModTensor V ⋙ rightModTensor W).obj M ≅ (rightModTensor (V.tensorBimod W)).obj M :=
  (toRightMod _ D).mapIso (compIsoAux V W M ≪≫ associatorBimod _ V W)

@[reassoc]
private theorem compIsoApp_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ▷ W.X ≫ rightModTensorπ W ((rightModTensor V).obj M) ≫
        (compIsoApp V W M).hom.hom.unmop =
      (α_ (unmop M.X) V.X W.X).hom ≫ unmop M.X ◁ tensorπ V W ≫
        rightModTensorπ (V.tensorBimod W) M := by
  have h := tensorπ_associatorBimod_hom_hom ((ofRightMod A).obj M) V W
  rw [← tensorπ_compIsoAux_hom] at h
  -- `compIsoApp` is `toRightMod` applied to `compIsoAux` followed by the associator, and
  -- `rightModTensorπ` is `tensorπ`.
  exact (congrArg (_ ≫ ·) (Category.assoc (rightModTensorπ W ((rightModTensor V).obj M))
    (compIsoAux V W M).hom.hom (associatorBimod ((ofRightMod A).obj M) V W).hom.hom)).symm.trans h

/-- Tensoring with `V` and then with `W` is tensoring with `V ⊗_B W`: the natural isomorphism
`(M ⊗_A V) ⊗_B W ≅ M ⊗_A (V ⊗_B W)` induced by the associator of `C`. -/
noncomputable def rightModTensorCompIso :
    rightModTensor V ⋙ rightModTensor W ≅ rightModTensor (V.tensorBimod W) :=
  NatIso.ofComponents (compIsoApp V W) fun {M N} f ↦ by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext
    rw [← cancel_epi (rightModTensorπ V M ▷ W.X)]
    simp only [Functor.comp_map, Mod.comp_hom', unmop_comp]
    rw [rightModTensorπ_map_hom_assoc, ← comp_whiskerRight_assoc, rightModTensorπ_map_hom,
      comp_whiskerRight_assoc, compIsoApp_hom, compIsoApp_hom_assoc, rightModTensorπ_map_hom,
      associator_naturality_left_assoc, ← whisker_exchange_assoc]
    -- The carrier of `V.tensorBimod W` is `TensorBimod.X V W` by definition.
    rfl

/-- On representatives, `(M ⊗_A V) ⊗_B W ≅ M ⊗_A (V ⊗_B W)` is the associator of `C`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ▷ W.X ≫ rightModTensorπ W ((rightModTensor V).obj M) ≫
        ((rightModTensorCompIso V W).hom.app M).hom.unmop =
      (α_ (unmop M.X) V.X W.X).hom ≫ unmop M.X ◁ tensorπ V W ≫
        rightModTensorπ (V.tensorBimod W) M :=
  compIsoApp_hom V W M

variable (A) in
/-- The component at `M` of `Bimod.rightModTensorRegularIso`: the right unitor of bimodules. -/
private noncomputable def regularIsoApp (M : Mod Cᴹᵒᵖ (mop A.X)) :
    (rightModTensor (regular A)).obj M ≅ M :=
  (toRightMod _ A).mapIso (rightUnitorBimod ((ofRightMod A).obj M)) ≪≫
    (rightModEquivalence A).counitIso.app M

private theorem regularIsoApp_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ (regular A) M ≫ (regularIsoApp A M).hom.hom.unmop =
      γ[mop A.X, M.X].unmop := by
  have h := tensorπ_rightUnitorBimod_hom_hom ((ofRightMod A).obj M)
  rw [← Category.comp_id (rightUnitorBimod ((ofRightMod A).obj M)).hom.hom] at h
  -- `regularIsoApp` is `toRightMod` applied to the right unitor, followed by the identity
  -- counit of `rightModEquivalence`, and `rightModTensorπ` is `tensorπ`.
  exact h

variable (A) in
/-- Tensoring with the regular bimodule is the identity: the natural isomorphism `M ⊗_A A ≅ M`
induced by the action of `A` on `M`. -/
noncomputable def rightModTensorRegularIso : rightModTensor (regular A) ≅ 𝟭 _ :=
  NatIso.ofComponents (regularIsoApp A) fun {M N} f ↦ by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext
    simp only [Functor.id_map, Mod.comp_hom', unmop_comp]
    rw [rightModTensorπ_map_hom_assoc, regularIsoApp_hom, reassoc_of% (regularIsoApp_hom M)]
    exact ((ofRightMod A).map f).right_act_hom.symm

/-- On representatives, `M ⊗_A A ≅ M` is the action of `A` on `M`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorRegularIso_hom_app_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ (regular A) M ≫ ((rightModTensorRegularIso A).hom.app M).hom.unmop =
      γ[mop A.X, M.X].unmop :=
  regularIsoApp_hom M

end Composition

section Linear

attribute [local instance] Mod.rightModLeftAction

variable (V : Bimod A B)

private theorem lineator_balanced (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ◁ ((ofRightMod A).obj M).actRight ▷ V.X ≫ (α_ X (unmop M.X) V.X).inv ≫
        rightModTensorπ V (X ⊙ₗ M) =
      X ◁ (α_ (unmop M.X) A.X V.X).hom ≫ X ◁ unmop M.X ◁ V.actLeft ≫
        (α_ X (unmop M.X) V.X).inv ≫ rightModTensorπ V (X ⊙ₗ M) := by
  have h := rightModTensorπ_condition V (X ⊙ₗ M)
  rw [Mod.rightModLeftAction_actionObj_smul, comp_whiskerRight_assoc] at h
  have h' := (α_ X (unmop M.X) A.X).inv ▷ V.X ≫= h
  rw [inv_hom_whiskerRight_assoc] at h'
  rw [ofRightMod_obj_actRight, associator_inv_naturality_middle_assoc, h']
  monoidal

private theorem lineatorInv_balanced (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ((ofRightMod A).obj (X ⊙ₗ M)).actRight ▷ V.X ≫ (α_ X (unmop M.X) V.X).hom ≫
        X ◁ rightModTensorπ V M =
      (α_ (X ⊗ unmop M.X) A.X V.X).hom ≫ (X ⊗ unmop M.X) ◁ V.actLeft ≫
        (α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M := by
  rw [ofRightMod_obj_actRight, Mod.rightModLeftAction_actionObj_smul, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp, rightModTensorπ_condition]
  monoidal

/-- The comparison `(X ⊗ M) ⊗_A V ⟶ X ⊗ (M ⊗_A V)` of underlying objects, induced by the
associator. -/
private noncomputable def lineatorInvHom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop ((rightModTensor V).obj (X ⊙ₗ M)).X ⟶ X ⊗ unmop ((rightModTensor V).obj M).X :=
  tensorDesc ((α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M) (lineatorInv_balanced V X M)

/-- The comparison `X ⊗ (M ⊗_A V) ⟶ (X ⊗ M) ⊗_A V` of underlying objects, induced by the inverse
associator; it exists because tensoring with `X` preserves the coequalizer `M ⊗_A V`. -/
private noncomputable def lineatorHom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ⊗ unmop ((rightModTensor V).obj M).X ⟶ unmop ((rightModTensor V).obj (X ⊙ₗ M)).X :=
  whiskerLeftTensorDesc X ((α_ X (unmop M.X) V.X).inv ≫ rightModTensorπ V (X ⊙ₗ M))
    (lineator_balanced V X M)

@[reassoc]
private theorem rightModTensorπ_lineatorInvHom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V (X ⊙ₗ M) ≫ lineatorInvHom V X M =
      (α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M :=
  tensorπ_tensorDesc _ _

@[reassoc]
private theorem whiskerLeft_rightModTensorπ_lineatorHom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ◁ rightModTensorπ V M ≫ lineatorHom V X M =
      (α_ X (unmop M.X) V.X).inv ≫ rightModTensorπ V (X ⊙ₗ M) :=
  whiskerLeft_tensorπ_whiskerLeftTensorDesc _ _ _

/-- The comparison `(X ⊗ M) ⊗_A V ≅ X ⊗ (M ⊗_A V)` of underlying objects. -/
private noncomputable def actionObjTensorIso (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop ((rightModTensor V).obj (X ⊙ₗ M)).X ≅ X ⊗ unmop ((rightModTensor V).obj M).X where
  hom := lineatorInvHom V X M
  inv := lineatorHom V X M
  hom_inv_id := by
    apply rightModTensor_hom_ext
    rw [rightModTensorπ_lineatorInvHom_assoc, whiskerLeft_rightModTensorπ_lineatorHom,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    apply rightModTensor_whiskerLeft_hom_ext
    rw [whiskerLeft_rightModTensorπ_lineatorHom_assoc, rightModTensorπ_lineatorInvHom,
      Iso.inv_hom_id_assoc, Category.comp_id]

/-- The comparison `(X ⊗ M) ⊗_A V ⟶ X ⊗ (M ⊗_A V)` is compatible with the actions of `B`. -/
private theorem lineatorInvHom_smul (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    γ[mop B.X, ((rightModTensor V).obj (X ⊙ₗ M)).X].unmop ≫ lineatorInvHom V X M =
      lineatorInvHom V X M ▷ B.X ≫ γ[mop B.X, (X ⊙ₗ (rightModTensor V).obj M).X].unmop := by
  rw [Mod.rightModLeftAction_actionObj_smul]
  rw [← cancel_epi (rightModTensorπ V (X ⊙ₗ M) ▷ B.X), rightModTensorπ_smul_assoc,
    rightModTensorπ_lineatorInvHom, ← comp_whiskerRight_assoc, rightModTensorπ_lineatorInvHom,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
    rightModTensorπ_smul]
  monoidal

/-- The comparison `(X ⊗ M) ⊗_A V ≅ X ⊗ (M ⊗_A V)` in the monoidal opposite. -/
private noncomputable def actionObjTensorIsoMop (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ((rightModTensor V).obj (X ⊙ₗ M)).X ≅ (X ⊙ₗ (rightModTensor V).obj M).X :=
  (mopFunctor C).mapIso (actionObjTensorIso V X M)

private instance (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    IsModHom (mop B.X) (actionObjTensorIsoMop V X M).hom :=
  ⟨Quiver.Hom.unmop_inj (lineatorInvHom_smul V X M)⟩

/-- The lineator `X ⊗ (M ⊗_A V) ≅ (X ⊗ M) ⊗_A V` of the relative tensor product functor, an
isomorphism of right `B`-modules induced by the inverse associator of `C`. -/
noncomputable def rightModTensorLineatorIso (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ⊙ₗ (rightModTensor V).obj M ≅ (rightModTensor V).obj (X ⊙ₗ M) where
  hom := ⟨(actionObjTensorIsoMop V X M).inv⟩
  inv := ⟨(actionObjTensorIsoMop V X M).hom⟩
  hom_inv_id := Mod.hom_ext _ _ (actionObjTensorIsoMop V X M).inv_hom_id
  inv_hom_id := Mod.hom_ext _ _ (actionObjTensorIsoMop V X M).hom_inv_id

/-- On representatives, the lineator `X ⊗ (M ⊗_A V) ≅ (X ⊗ M) ⊗_A V` is the inverse associator. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom (X : C)
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ◁ rightModTensorπ V M ≫ (rightModTensorLineatorIso V X M).hom.hom.unmop =
      (α_ X (unmop M.X) V.X).inv ≫ rightModTensorπ V (X ⊙ₗ M) :=
  whiskerLeft_rightModTensorπ_lineatorHom V X M

/-- On representatives, the inverse lineator `(X ⊗ M) ⊗_A V ≅ X ⊗ (M ⊗_A V)` is the associator. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorLineatorIso_inv_hom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V (X ⊙ₗ M) ≫ (rightModTensorLineatorIso V X M).inv.hom.unmop =
      (α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M :=
  rightModTensorπ_lineatorInvHom V X M

/-- The relative tensor product functor `- ⊗_A V` is lax left-linear for the actions of `C` on
right modules, with lineator `Bimod.rightModTensorLineatorIso`. -/
@[instance_reducible]
noncomputable def rightModTensorLaxLeftLinear : (rightModTensor V).LaxLeftLinear C where
  μₗ X M := (rightModTensorLineatorIso V X M).hom
  μₗ_naturality_left {X X'} f M := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_whiskerLeft_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomLeft_hom]
    rw [whisker_exchange_assoc, whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom,
      whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
      rightModTensorπ_map_hom, Mod.rightModLeftAction_actionHomLeft_hom,
      associator_inv_naturality_left_assoc]
  μₗ_naturality_right X {M N} g := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_whiskerLeft_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom]
    rw [← whiskerLeft_comp_assoc, rightModTensorπ_map_hom, whiskerLeft_comp_assoc,
      whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom,
      whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
      rightModTensorπ_map_hom, Mod.rightModLeftAction_actionHomRight_hom,
      associator_inv_naturality_middle_assoc]
  μₗ_associativity X Y M := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_whiskerLeft_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionHomRight_hom,
      Mod.rightModLeftAction_actionAssocIso_hom_hom]
    rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
      rightModTensorπ_map_hom, Mod.rightModLeftAction_actionAssocIso_hom_hom,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom, whiskerLeft_comp_assoc,
      whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom]
    monoidal
  μₗ_unitality M := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_whiskerLeft_hom_ext
    simp only [Mod.comp_hom', unmop_comp, Mod.rightModLeftAction_actionUnitIso_hom_hom]
    rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
      rightModTensorπ_map_hom, Mod.rightModLeftAction_actionUnitIso_hom_hom,
      leftUnitor_naturality]
    monoidal

/-- The lax lineator of `- ⊗_A V` is `Bimod.rightModTensorLineatorIso`. -/
theorem rightModTensorLaxLeftLinear_μₗ (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    letI := rightModTensorLaxLeftLinear V
    Functor.LaxLeftLinear.μₗ (rightModTensor V) X M = (rightModTensorLineatorIso V X M).hom :=
  (rfl)

/-- The relative tensor product functor `- ⊗_A V` is a functor of left `C`-module categories:
it is left-linear, with lineator `Bimod.rightModTensorLineatorIso`. -/
@[instance_reducible]
noncomputable def rightModTensorLeftLinear : (rightModTensor V).LeftLinear C :=
  letI := rightModTensorLaxLeftLinear V
  haveI (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
      IsIso (Functor.LaxLeftLinear.μₗ (rightModTensor V) X M) := by
    rw [rightModTensorLaxLeftLinear_μₗ]
    infer_instance
  Functor.LeftLinear.ofLaxLeftLinear (rightModTensor V)

/-- The lineator of the left-linear functor `- ⊗_A V` is `Bimod.rightModTensorLineatorIso`. -/
theorem rightModTensorLeftLinear_μₗ (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    letI := rightModTensorLeftLinear V
    Functor.LaxLeftLinear.μₗ (rightModTensor V) X M = (rightModTensorLineatorIso V X M).hom := by
  let _ := rightModTensorLaxLeftLinear V
  unfold rightModTensorLeftLinear
  rw [Functor.LeftLinear.ofLaxLeftLinear_μₗ]
  exact rightModTensorLaxLeftLinear_μₗ V X M

/-- The inverse lineator of the left-linear functor `- ⊗_A V` is the inverse of
`Bimod.rightModTensorLineatorIso`. -/
theorem rightModTensorLeftLinear_δₗ (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    letI := rightModTensorLeftLinear V
    Functor.OplaxLeftLinear.δₗ (rightModTensor V) X M = (rightModTensorLineatorIso V X M).inv := by
  let _ := rightModTensorLeftLinear V
  rw [← cancel_epi (Functor.LaxLeftLinear.μₗ (rightModTensor V) X M),
    Functor.LeftLinear.μₗ_comp_δₗ, rightModTensorLeftLinear_μₗ, Iso.hom_inv_id]

variable {V} {V' : Bimod A B}

/-- A morphism of bimodules `V ⟶ V'` induces a left-linear natural transformation
`- ⊗_A V ⟶ - ⊗_A V'`. -/
theorem isLeftLinear_rightModTensorMap (g : V ⟶ V') :
    letI := rightModTensorLaxLeftLinear V
    letI := rightModTensorLaxLeftLinear V'
    NatTrans.IsLeftLinear (rightModTensorMap g) C := by
  let _ := rightModTensorLaxLeftLinear V
  let _ := rightModTensorLaxLeftLinear V'
  refine ⟨fun X M ↦ ?_⟩
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_whiskerLeft_hom_ext
  simp only [rightModTensorLaxLeftLinear_μₗ, Mod.comp_hom', unmop_comp,
    Mod.rightModLeftAction_actionHomRight_hom]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, ← whiskerLeft_comp_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, whiskerLeft_comp_assoc,
    whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom,
    associator_inv_naturality_right_assoc]
  -- The underlying object of `X ⊙ₗ M` is `X ⊗ M` by definition.
  rfl

variable (A) in
/-- The isomorphism `M ⊗_A A ≅ M` is left-linear. -/
theorem isLeftLinear_rightModTensorRegularIso_hom :
    letI := rightModTensorLaxLeftLinear (regular A)
    NatTrans.IsLeftLinear (rightModTensorRegularIso A).hom C := by
  let _ := rightModTensorLaxLeftLinear (regular A)
  refine ⟨fun X M ↦ ?_⟩
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_whiskerLeft_hom_ext
  simp only [rightModTensorLaxLeftLinear_μₗ, Functor.LaxLeftLinear.id_μₗ, Mod.comp_hom',
    unmop_comp, Category.comp_id, Mod.rightModLeftAction_actionHomRight_hom]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_rightModTensorRegularIso_hom_app_hom, ← whiskerLeft_comp,
    rightModTensorπ_rightModTensorRegularIso_hom_app_hom, Mod.rightModLeftAction_actionObj_smul]
  -- The carrier of the regular bimodule `A` is `A.X` by definition.
  exact Iso.inv_hom_id_assoc _ _

variable (V) in
/-- The isomorphism `(M ⊗_A V) ⊗_B W ≅ M ⊗_A (V ⊗_B W)` is left-linear. -/
theorem isLeftLinear_rightModTensorCompIso_hom (W : Bimod B D) :
    letI := rightModTensorLaxLeftLinear V
    letI := rightModTensorLaxLeftLinear W
    letI := rightModTensorLaxLeftLinear (V.tensorBimod W)
    NatTrans.IsLeftLinear (rightModTensorCompIso V W).hom C := by
  let _ := rightModTensorLaxLeftLinear V
  let _ := rightModTensorLaxLeftLinear W
  let _ := rightModTensorLaxLeftLinear (V.tensorBimod W)
  refine ⟨fun X M ↦ ?_⟩
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_whiskerLeft_hom_ext
  rw [← cancel_epi (X ◁ rightModTensorπ V M ▷ W.X)]
  simp only [Functor.LaxLeftLinear.comp_μₗ, rightModTensorLaxLeftLinear_μₗ, Mod.comp_hom',
    unmop_comp, Mod.rightModLeftAction_actionHomRight_hom, Category.assoc]
  rw [whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom_assoc,
    rightModTensorπ_map_hom_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom,
    comp_whiskerRight_assoc,
    rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom,
    whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
    whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom]
  monoidal

end Linear

end Bimod
