/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

import TauCeti.CategoryTheory.Limits.Shapes.Equalizers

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
Mathlib's postcomposition functors `Bicategory.postcomposing` in the bicategory of bimodules
`Bimod.monBicategory`, whose composition is the tensor product of bimodules `Bimod.tensorBimod`,
along the identification of right `A`-modules with bimodules over the trivial monoid and `A`
(`Bimod.rightModEquivalence`).

This file records the structure of these functors:

* they depend functorially on `V` (`Bimod.rightModTensorFunctor`);
* for fixed `V`, they preserve colimits of every small shape that `C` has, in particular
  coequalizers (`Bimod.isColimitMapCoconeRightModTensorOfIsColimit`,
  `Bimod.preservesColimitsOfShape_rightModTensor` and
  `Bimod.preservesColimitsOfSize_rightModTensor`);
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

* `Bimod.rightModTensor V`: the functor `- ⊗_A V` from right `A`-modules to right `B`-modules,
  `Bimod.rightModTensorπ V M : M ⊗ V ⟶ M ⊗_A V`, the quotient map, and `Bimod.rightModTensorDesc`,
  the factorization of a balanced morphism through it.
* `Bimod.rightModTensorMap g`: the natural transformation `- ⊗_A V ⟶ - ⊗_A V'` induced by a
  morphism of bimodules `g : V ⟶ V'`, and `Bimod.rightModTensorFunctor A B`, the functor
  `V ↦ - ⊗_A V`.
* `Bimod.rightModTensorCompIso V W : rightModTensor V ⋙ rightModTensor W ≅
  rightModTensor (V.tensorBimod W)` and `Bimod.rightModTensorRegularIso A : rightModTensor
  (regular A) ≅ 𝟭 _`.
* `Bimod.rightModTensorLineatorIso V X M : X ⊙ₗ (M ⊗_A V) ≅ (X ⊙ₗ M) ⊗_A V`, and the left-linear
  structure `Bimod.rightModTensorLeftLinear V` it defines.

## Main statements

* `Bimod.rightModTensor_hom_ext`, `Bimod.rightModTensorπ_condition`,
  `Bimod.rightModTensorπ_whiskerRight_smul` and `Bimod.rightModTensorπ_map_hom`: the quotient map is
  an epimorphism, it identifies the two actions of `A`, and it is compatible with the action of `B`
  and with morphisms of modules;
  `Bimod.rightModTensorπ_rightModTensorMap_app_hom` describes the action of bimodule morphisms.
* `Bimod.rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom`,
  `Bimod.whiskerLeft_tensorπ_rightModTensorπ_rightModTensorCompIso_inv_app_hom`,
  `Bimod.rightModTensorπ_rightModTensorRegularIso_hom_app_hom` and
  `Bimod.rightModTensorRegularIso_inv_app_hom`: the composition and unit isomorphisms and their
  inverses on representatives.
* `Bimod.rightModTensorCompIso_hom_rightModTensorMap_leftUnitorBimod_hom` and
  `Bimod.rightModTensorCompIso_hom_rightModTensorMap_rightUnitorBimod_hom`: the composition
  comparison is compatible with the regular bimodule on either side.
* `Bimod.rightModTensorCompIso_hom_pentagon`: the two ways to compare successive tensoring
  with three bimodules to tensoring with their right-associated product agree.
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

variable (A B) in
/-- The functor `V ↦ - ⊗_A V` from `A`-`B`-bimodules to functors from right `A`-modules to right
`B`-modules: Mathlib's postcomposition functor `Bicategory.postcomposing` of the bicategory of
bimodules `Bimod.monBicategory`, transported along the identification of right modules with
bimodules over the trivial monoid. -/
noncomputable def rightModTensorFunctor :
    Bimod A B ⥤ Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X) :=
  @Bicategory.postcomposing _ monBicategory (Mon.mk (𝟙_ C)) A B ⋙
    (Functor.whiskeringLeft _ _ _).obj (ofRightMod A) ⋙
      (Functor.whiskeringRight _ _ _).obj (toRightMod _ B)

/-- The relative tensor product functor `M ↦ M ⊗_A V` from right `A`-modules to right `B`-modules,
for an `A`-`B`-bimodule `V`: Mathlib's tensor product of bimodules, transported along the
identification of right modules with bimodules over the trivial monoid. -/
noncomputable abbrev rightModTensor (V : Bimod A B) :
    Mod Cᴹᵒᵖ (mop A.X) ⥤ Mod Cᴹᵒᵖ (mop B.X) :=
  (rightModTensorFunctor A B).obj V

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

/-- A morphism out of `M ⊗ V` identifying the action of `A` on `M` with its action on `V` factors
through `M ⊗_A V`. -/
noncomputable def rightModTensorDesc {M : Mod Cᴹᵒᵖ (mop A.X)} {Z : C} (f : unmop M.X ⊗ V.X ⟶ Z)
    (hf : γ[mop A.X,M.X].unmop ▷ V.X ≫ f =
      (α_ (unmop M.X) A.X V.X).hom ≫ unmop M.X ◁ V.actLeft ≫ f) :
    unmop ((rightModTensor V).obj M).X ⟶ Z :=
  tensorDesc (P := (ofRightMod A).obj M) f hf

/-- The factorization through `M ⊗_A V` restricts to the given morphism. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorDesc {M : Mod Cᴹᵒᵖ (mop A.X)} {Z : C}
    (f : unmop M.X ⊗ V.X ⟶ Z)
    (hf : γ[mop A.X,M.X].unmop ▷ V.X ≫ f =
      (α_ (unmop M.X) A.X V.X).hom ≫ unmop M.X ◁ V.actLeft ≫ f) :
    rightModTensorπ V M ≫ rightModTensorDesc V f hf = f :=
  tensorπ_tensorDesc (P := (ofRightMod A).obj M) f hf

/-- The monoid `B` acts on `M ⊗_A V` through its action on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_whiskerRight_smul (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ▷ B.X ≫ γ[mop B.X, ((rightModTensor V).obj M).X].unmop =
      (α_ (unmop M.X) V.X B.X).hom ≫ unmop M.X ◁ V.actRight ≫ rightModTensorπ V M :=
  tensorπ_whiskerRight_actRight _ _

/-- A morphism of right `A`-modules acts on `M ⊗_A V` through its action on `M`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_map_hom {M N : Mod Cᴹᵒᵖ (mop A.X)} (f : M ⟶ N) :
    rightModTensorπ V M ≫ ((rightModTensor V).map f).hom.unmop =
      f.hom.unmop ▷ V.X ≫ rightModTensorπ V N :=
  -- In `Bimod.monBicategory`, whiskering on the right is `Bimod.whiskerRight`.
  tensorπ_whiskerRight_hom _ _

variable {V} {V' : Bimod A B}

/-- The natural transformation `- ⊗_A V ⟶ - ⊗_A V'` induced by a morphism of bimodules, the action
of `Bimod.rightModTensorFunctor` on morphisms. -/
noncomputable abbrev rightModTensorMap (g : V ⟶ V') : rightModTensor V ⟶ rightModTensor V' :=
  (rightModTensorFunctor A B).map g

/-- A morphism of bimodules acts on `M ⊗_A V` through its action on `V`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorMap_app_hom (g : V ⟶ V') (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ≫ ((rightModTensorMap g).app M).hom.unmop =
      unmop M.X ◁ g.hom ≫ rightModTensorπ V' M :=
  -- In `Bimod.monBicategory`, whiskering on the left is `Bimod.whiskerLeft`.
  tensorπ_whiskerLeft_hom _ _

end Functor

section Composition

variable (V : Bimod A B) (W : Bimod B D)

/-- Tensoring with `V` and then with `W` is tensoring with `V ⊗_B W`: the natural isomorphism
`(M ⊗_A V) ⊗_B W ≅ M ⊗_A (V ⊗_B W)` induced by the associator of `C`. It is Mathlib's
`Bicategory.associatorNatIsoLeft` in `Bimod.monBicategory`, after identifying the right
`B`-module `M ⊗_A V` with the bimodule it comes from. -/
noncomputable def rightModTensorCompIso :
    rightModTensor V ⋙ rightModTensor W ≅ rightModTensor (V.tensorBimod W) :=
  Functor.isoWhiskerLeft (ofRightMod A) (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (@Bicategory.postcomp _ monBicategory _ _ (Mon.mk (𝟙_ C)) V)
        (Functor.isoWhiskerRight (rightModEquivalence B).unitIso.symm
          (@Bicategory.postcomp _ monBicategory _ _ (Mon.mk (𝟙_ C)) W)) ≪≫
      @Bicategory.associatorNatIsoLeft _ monBicategory _ _ _ (Mon.mk (𝟙_ C)) V W)
    (toRightMod _ D))

/-- On representatives, `(M ⊗_A V) ⊗_B W ≅ M ⊗_A (V ⊗_B W)` is the associator of `C`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V M ▷ W.X ≫ rightModTensorπ W ((rightModTensor V).obj M) ≫
        ((rightModTensorCompIso V W).hom.app M).hom.unmop =
      (α_ (unmop M.X) V.X W.X).hom ≫ unmop M.X ◁ tensorπ V W ≫
        rightModTensorπ (V.tensorBimod W) M := by
  -- `rightModTensorπ` is `tensorπ`. In `Bimod.monBicategory`, whiskering on the right is
  -- `Bimod.whiskerRight` and the associator is `Bimod.associatorBimod`, and the other factors of
  -- `Bimod.rightModTensorCompIso` are whiskerings that do not change underlying morphisms.
  change tensorπ ((ofRightMod A).obj M) V ▷ W.X ≫
      tensorπ ((ofRightMod B).obj ((toRightMod _ B).obj (((ofRightMod A).obj M).tensorBimod V))) W ≫
        (whiskerRight ((rightModEquivalence B).unitIso.inv.app
          (((ofRightMod A).obj M).tensorBimod V)) W).hom ≫
            (associatorBimod ((ofRightMod A).obj M) V W).hom.hom = _
  -- The unit of `Bimod.rightModEquivalence` is typed through `Functor.comp` and `Functor.id`, so
  -- the rewrites below match its source and target only up to unfolding these.
  erw [tensorπ_whiskerRight_hom_assoc, rightModEquivalence_unitIso_inv_app_hom, id_whiskerRight,
    Category.id_comp]
  exact tensorπ_associatorBimod_hom_hom _ V W

/-- On representatives, `M ⊗_A (V ⊗_B W) ≅ (M ⊗_A V) ⊗_B W` is the inverse associator of `C`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_tensorπ_rightModTensorπ_rightModTensorCompIso_inv_app_hom
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    unmop M.X ◁ tensorπ V W ≫ rightModTensorπ (V.tensorBimod W) M ≫
        ((rightModTensorCompIso V W).inv.app M).hom.unmop =
      (α_ (unmop M.X) V.X W.X).inv ≫ rightModTensorπ V M ▷ W.X ≫
        rightModTensorπ W ((rightModTensor V).obj M) := by
  have h : ((rightModTensorCompIso V W).hom.app M).hom.unmop ≫
      ((rightModTensorCompIso V W).inv.app M).hom.unmop =
        𝟙 (unmop ((rightModTensor W).obj ((rightModTensor V).obj M)).X) := by
    rw [← unmop_comp, ← Mod.comp_hom', Iso.hom_inv_id_app]
    simp only [Mod.id_hom', unmop_id, Functor.comp_obj]
  rw [Iso.eq_inv_comp, ←
    rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom_assoc, h,
    Category.comp_id]

/-- The comparison for successive relative tensor products satisfies the associativity
coherence for three bimodules. This is the bicategory pentagon with a right module as
its first input (Mac Lane, *Categories for the Working Mathematician*, §XII.6, (7)). -/
@[reassoc]
theorem rightModTensorCompIso_hom_pentagon {E : Mon C} (U : Bimod D E) :
    Functor.whiskerRight (rightModTensorCompIso V W).hom (rightModTensor U) ≫
        (rightModTensorCompIso (V.tensorBimod W) U).hom ≫
          rightModTensorMap (associatorBimod V W U).hom =
      (Functor.associator (rightModTensor V) (rightModTensor W) (rightModTensor U)).hom ≫
        Functor.whiskerLeft (rightModTensor V) (rightModTensorCompIso W U).hom ≫
          (rightModTensorCompIso V (W.tensorBimod U)).hom := by
  -- The proof follows Mathlib's `Bimod.pentagon_bimod`, replacing its coequalizer computations
  -- with the representative formulas for `rightModTensorCompIso`.
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  -- Test the two paths on representatives of all three successive coequalizers.
  apply rightModTensor_hom_ext U
  rw [← cancel_epi (rightModTensorπ W ((rightModTensor V).obj M) ▷ U.X)]
  have : Epi ((rightModTensorπ V M ▷ W.X) ▷ U.X) :=
    inferInstanceAs (Epi ((tensorRight U.X).map (rightModTensorπ V M ▷ W.X)))
  rw [← cancel_epi ((rightModTensorπ V M ▷ W.X) ▷ U.X)]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.comp_obj, Mod.comp_hom', unmop_comp,
    Category.id_comp]
  rw [rightModTensorπ_map_hom_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc (rightModTensorπ V M ▷ W.X),
    rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom]
  simp only [comp_whiskerRight, Category.assoc]
  slice_lhs 3 5 =>
    rw [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom]
  -- `tensorπ P Q` lands in `TensorBimod.X P Q`, definitionally equal to
  -- `(P.tensorBimod Q).X` after unfolding `tensorBimod`. This is why all four affected
  -- slices below close with `exact` rather than `rw` across the two presentations of
  -- the same object.
  slice_lhs 2 3 => exact associator_naturality_middle (unmop M.X) (tensorπ V W) U.X
  slice_lhs 5 6 => rw [rightModTensorπ_rightModTensorMap_app_hom]
  slice_lhs 3 5 =>
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      tensorπ_associatorBimod_hom_hom, whiskerLeft_comp, whiskerLeft_comp]
  slice_rhs 2 4 =>
    rw [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom]
  slice_rhs 1 2 => exact associator_naturality_left (rightModTensorπ V M) W.X U.X
  slice_rhs 2 3 => exact (whisker_exchange (rightModTensorπ V M) (tensorπ W U)).symm
  slice_rhs 3 5 =>
    exact rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom
      V (W.tensorBimod U) M
  slice_rhs 2 3 => exact associator_naturality_right (unmop M.X) V.X (tensorπ W U)
  -- After the quotient maps are moved to the end, only the ambient pentagon remains.
  monoidal

variable (A) in
/-- Tensoring with the regular bimodule is the identity: the natural isomorphism `M ⊗_A A ≅ M`
induced by the action of `A` on `M`. It is Mathlib's `Bicategory.rightUnitorNatIso` in
`Bimod.monBicategory`, followed by the counit of `Bimod.rightModEquivalence`. -/
noncomputable def rightModTensorRegularIso : rightModTensor (regular A) ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (ofRightMod A)
      (Functor.isoWhiskerRight (@Bicategory.rightUnitorNatIso _ monBicategory (Mon.mk (𝟙_ C)) A)
        (toRightMod _ A)) ≪≫
    (rightModEquivalence A).counitIso

/-- On representatives, `M ⊗_A A ≅ M` is the action of `A` on `M`. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorRegularIso_hom_app_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ (regular A) M ≫ ((rightModTensorRegularIso A).hom.app M).hom.unmop =
      γ[mop A.X, M.X].unmop := by
  -- `rightModTensorπ` is `tensorπ`. In `Bimod.monBicategory`, the right unitor is
  -- `Bimod.rightUnitorBimod`, and the other factors of `Bimod.rightModTensorRegularIso` do not
  -- change underlying morphisms.
  change tensorπ ((ofRightMod A).obj M) (regular A) ≫
      (rightUnitorBimod ((ofRightMod A).obj M)).hom.hom ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact tensorπ_rightUnitorBimod_hom_hom _

/-- Tensoring first with the regular left bimodule and then with a bimodule `V`
agrees with tensoring just with `V`, along either unit comparison. This is the
unit triangle of Mac Lane, *Categories for the Working Mathematician*, §XII.6, (8),
with a right module as the first input. -/
@[reassoc]
theorem rightModTensorCompIso_hom_rightModTensorMap_leftUnitorBimod_hom :
    (rightModTensorCompIso (regular A) V).hom ≫ rightModTensorMap (leftUnitorBimod V).hom =
      Functor.whiskerRight (rightModTensorRegularIso A).hom (rightModTensor V) ≫
        (Functor.leftUnitor (rightModTensor V)).hom := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext V
  rw [← cancel_epi (rightModTensorπ (regular A) M ▷ V.X)]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, Category.comp_id]
  simp only [Mod.comp_hom', unmop_comp]
  rw [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, ← whiskerLeft_comp_assoc,
    tensorπ_leftUnitorBimod_hom_hom]
  rw [rightModTensorπ_map_hom,
    ← comp_whiskerRight_assoc, rightModTensorπ_rightModTensorRegularIso_hom_app_hom]
  exact (rightModTensorπ_condition V M).symm

/-- Tensoring with a bimodule `V` and then with the regular right bimodule
agrees with tensoring just with `V`, along either unit comparison. -/
@[reassoc]
theorem rightModTensorCompIso_hom_rightModTensorMap_rightUnitorBimod_hom :
    (rightModTensorCompIso V (regular B)).hom ≫ rightModTensorMap (rightUnitorBimod V).hom =
      Functor.whiskerLeft (rightModTensor V) (rightModTensorRegularIso B).hom ≫
        (Functor.rightUnitor (rightModTensor V)).hom := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext (regular B)
  rw [← cancel_epi (rightModTensorπ V M ▷ (regular B).X)]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, Category.comp_id]
  simp only [Mod.comp_hom', unmop_comp]
  rw [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, ← whiskerLeft_comp_assoc,
    tensorπ_rightUnitorBimod_hom_hom]
  rw [rightModTensorπ_rightModTensorRegularIso_hom_app_hom]
  exact (rightModTensorπ_whiskerRight_smul V M).symm

/-- The inverse of `M ⊗_A A ≅ M` is induced by the unit of `A`. -/
@[simp]
theorem rightModTensorRegularIso_inv_app_hom (M : Mod Cᴹᵒᵖ (mop A.X)) :
    ((rightModTensorRegularIso A).inv.app M).hom.unmop =
      (ρ_ (unmop M.X)).inv ≫ unmop M.X ◁ η[A.X] ≫ rightModTensorπ (regular A) M := by
  have h : ((rightModTensorRegularIso A).hom.app M).hom.unmop ≫
      ((rightModTensorRegularIso A).inv.app M).hom.unmop = 𝟙 _ := by
    rw [← unmop_comp, ← Mod.comp_hom', Iso.hom_inv_id_app]
    simp only [Mod.id_hom', unmop_id]
  rw [← Category.comp_id (rightModTensorπ (regular A) M), ← h,
    rightModTensorπ_rightModTensorRegularIso_hom_app_hom_assoc]
  -- The unit law of the right action of `M`, whose source `M ⊗ A` is that of the quotient map onto
  -- `M ⊗_A A` only after unfolding the regular bimodule.
  erw [actRight_one_assoc ((ofRightMod A).obj M)]
  rw [Iso.inv_hom_id_assoc]

variable {V W} in
/-- The comparison for successive relative tensor products is natural in both bimodules.
Horizontal composition of the induced transformations is as in Mac Lane,
*Categories for the Working Mathematician*, §II.5. -/
@[reassoc]
theorem rightModTensorCompIso_hom_naturality {V' : Bimod A B} {W' : Bimod B D}
    (f : V ⟶ V') (g : W ⟶ W') :
    NatTrans.hcomp (rightModTensorMap f) (rightModTensorMap g) ≫
        (rightModTensorCompIso V' W').hom =
      (rightModTensorCompIso V W).hom ≫
        rightModTensorMap (whiskerRight f W ≫ whiskerLeft V' g) := by
  apply NatTrans.ext
  funext M
  apply Mod.hom_ext
  apply Quiver.Hom.unmop_inj
  apply rightModTensor_hom_ext W
  rw [← cancel_epi (rightModTensorπ V M ▷ W.X)]
  simp only [Functor.NatTrans.hcomp_eq_whiskerRight_comp_whiskerLeft, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Mod.comp_hom', unmop_comp, Category.assoc]
  rw [rightModTensorπ_map_hom_assoc, ← comp_whiskerRight_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, comp_whiskerRight_assoc]
  rw [rightModTensorπ_rightModTensorMap_app_hom_assoc,
    ← whisker_exchange_assoc (rightModTensorπ V' M) g.hom]
  simp only [rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom,
    rightModTensorπ_whiskerRight_rightModTensorπ_rightModTensorCompIso_hom_app_hom_assoc,
    rightModTensorπ_rightModTensorMap_app_hom, comp_hom']
  rw [← whiskerLeft_comp_assoc, tensorπ_whiskerRight_hom_assoc, tensorπ_whiskerLeft_hom]
  simp only [whiskerLeft_comp, Category.assoc, associator_naturality_middle_assoc,
    associator_naturality_right_assoc]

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
  rightModTensorDesc V ((α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M)
    (lineatorInv_balanced V X M)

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
  rightModTensorπ_rightModTensorDesc _ _ _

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
  rw [← cancel_epi (rightModTensorπ V (X ⊙ₗ M) ▷ B.X), rightModTensorπ_whiskerRight_smul_assoc,
    rightModTensorπ_lineatorInvHom, ← comp_whiskerRight_assoc, rightModTensorπ_lineatorInvHom,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp,
    rightModTensorπ_whiskerRight_smul]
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
    X ⊙ₗ (rightModTensor V).obj M ≅ (rightModTensor V).obj (X ⊙ₗ M) :=
  (Mod.mkIso' (actionObjTensorIsoMop V X M)).symm

/-- On representatives, the lineator `X ⊗ (M ⊗_A V) ≅ (X ⊗ M) ⊗_A V` is the inverse associator. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_rightModTensorπ_rightModTensorLineatorIso_hom_hom (X : C)
    (M : Mod Cᴹᵒᵖ (mop A.X)) :
    X ◁ rightModTensorπ V M ≫ (rightModTensorLineatorIso V X M).hom.hom.unmop =
      (α_ X (unmop M.X) V.X).inv ≫ rightModTensorπ V (X ⊙ₗ M) := by
  rw [rightModTensorLineatorIso, Iso.symm_hom, Mod.mkIso'_inv_hom]
  simp only [actionObjTensorIsoMop, actionObjTensorIso]
  exact whiskerLeft_rightModTensorπ_lineatorHom V X M

/-- On representatives, the inverse lineator `(X ⊗ M) ⊗_A V ≅ X ⊗ (M ⊗_A V)` is the associator. -/
@[reassoc (attr := simp)]
theorem rightModTensorπ_rightModTensorLineatorIso_inv_hom (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    rightModTensorπ V (X ⊙ₗ M) ≫ (rightModTensorLineatorIso V X M).inv.hom.unmop =
      (α_ X (unmop M.X) V.X).hom ≫ X ◁ rightModTensorπ V M := by
  rw [rightModTensorLineatorIso, Iso.symm_inv, Mod.mkIso'_hom_hom]
  simp only [actionObjTensorIsoMop, actionObjTensorIso]
  exact rightModTensorπ_lineatorInvHom V X M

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

section Coequalizers

variable (V : Bimod A B)

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The right action of `A`, tensored with `V`, is natural in the right module. -/
@[reassoc]
theorem whiskerRight_whiskerRight_smul_whiskerRight {M N : Mod Cᴹᵒᵖ (mop A.X)} (h : M ⟶ N) :
    (h.hom.unmop ▷ A.X) ▷ V.X ≫ γ[mop A.X, N.X].unmop ▷ V.X =
      γ[mop A.X, M.X].unmop ▷ V.X ≫ h.hom.unmop ▷ V.X := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, ((ofRightMod A).map h).right_act_hom]

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The action of `A` on `V`, after reassociating, is natural in the right module. -/
@[reassoc]
theorem whiskerRight_whiskerRight_associator_hom_whiskerLeft_actLeft
    {M N : Mod Cᴹᵒᵖ (mop A.X)} (h : M ⟶ N) :
    (h.hom.unmop ▷ A.X) ▷ V.X ≫ (α_ (unmop N.X) A.X V.X).hom ≫ unmop N.X ◁ V.actLeft =
      ((α_ (unmop M.X) A.X V.X).hom ≫ unmop M.X ◁ V.actLeft) ≫ h.hom.unmop ▷ V.X := by
  rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]

/-- Tensoring with a fixed bimodule maps every colimit cocone of right modules, over a small shape
`J` for which `C` has colimits, to a colimit cocone. -/
noncomputable def isColimitMapCoconeRightModTensorOfIsColimit {J : Type} [SmallCategory J]
    [HasColimitsOfShape J C] {K : J ⥤ Mod Cᴹᵒᵖ (mop A.X)} {c : Cocone K} (hc : IsColimit c) :
    IsColimit ((rightModTensor V).mapCocone c) := by
  -- On carriers this is `TauCeti.isColimitOfIsColimitCofork`: the cocone tensored with `A ⊗ V`
  -- and with `V` stays colimiting, and `M ⊗_A V` is pointwise the coequalizer of the two actions
  -- of `A`. The carrier functors `U` preserves these colimits because `C` has them and the
  -- tensor functors preserve them; `W` reflects colimits.
  let U := Mod.forget (D := Cᴹᵒᵖ) (mop A.X) ⋙ unmopFunctor C
  let W := Mod.forget (D := Cᴹᵒᵖ) (mop B.X) ⋙ unmopFunctor C
  let α : K ⋙ U ⋙ tensorRight A.X ⋙ tensorRight V.X ⟶ K ⋙ U ⋙ tensorRight V.X :=
    { app j := γ[mop A.X, (K.obj j).X].unmop ▷ V.X
      naturality _ _ u := whiskerRight_whiskerRight_smul_whiskerRight V (K.map u) }
  let β : K ⋙ U ⋙ tensorRight A.X ⋙ tensorRight V.X ⟶ K ⋙ U ⋙ tensorRight V.X :=
    { app j := (α_ (unmop (K.obj j).X) A.X V.X).hom ≫ unmop (K.obj j).X ◁ V.actLeft
      naturality _ _ u :=
        whiskerRight_whiskerRight_associator_hom_whiskerLeft_actLeft V (K.map u) }
  let π : K ⋙ U ⋙ tensorRight V.X ⟶ K ⋙ rightModTensor V ⋙ W :=
    { app j := rightModTensorπ V (K.obj j)
      naturality _ _ u := (rightModTensorπ_map_hom V (K.map u)).symm }
  have hπ (N : Mod Cᴹᵒᵖ (mop A.X)) :
      IsColimit (Cofork.ofπ (rightModTensorπ V N)
          ((rightModTensorπ_condition V N).trans (Category.assoc _ _ _).symm) :
        Cofork (γ[mop A.X, N.X].unmop ▷ V.X)
          ((α_ (unmop N.X) A.X V.X).hom ≫ unmop N.X ◁ V.actLeft)) :=
    tensorπIsColimit ((ofRightMod A).obj N) V
  exact isColimitOfReflects W (TauCeti.isColimitOfIsColimitCofork (α := α) (β := β) (π := π)
    (cH := W.mapCocone ((rightModTensor V).mapCocone c))
    (f := γ[mop A.X, c.pt.X].unmop ▷ V.X)
    (g := (α_ (unmop c.pt.X) A.X V.X).hom ≫ unmop c.pt.X ◁ V.actLeft)
    (p := rightModTensorπ V c.pt) (fun j ↦ hπ (K.obj j))
    (isColimitOfPreserves (U ⋙ tensorRight A.X ⋙ tensorRight V.X) hc)
    (isColimitOfPreserves (U ⋙ tensorRight V.X) hc)
    (fun j ↦ whiskerRight_whiskerRight_smul_whiskerRight V (c.ι.app j))
    (fun j ↦ whiskerRight_whiskerRight_associator_hom_whiskerLeft_actLeft V (c.ι.app j))
    (fun j ↦ (rightModTensorπ_map_hom V (c.ι.app j)).symm) (hπ c.pt))

/-- Relative tensoring with a fixed bimodule preserves colimits of every small shape `J` for
which `C` has colimits. With the ambient `HasCoequalizers C`, this gives preservation of
coequalizers by instance inference. -/
instance preservesColimitsOfShape_rightModTensor (J : Type) [SmallCategory J]
    [HasColimitsOfShape J C] : PreservesColimitsOfShape J (rightModTensor V) where
  preservesColimit := { preserves := fun hc ↦ ⟨isColimitMapCoconeRightModTensorOfIsColimit V hc⟩ }

/-- If `C` has all small colimits, relative tensoring with a fixed bimodule preserves them. -/
instance preservesColimitsOfSize_rightModTensor [HasColimitsOfSize.{0, 0} C] :
    PreservesColimitsOfSize.{0, 0} (rightModTensor V) where
  preservesColimitsOfShape := preservesColimitsOfShape_rightModTensor V _

end Coequalizers

end Bimod
