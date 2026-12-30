/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Bimod.Enrichment
public import TauCeti.CategoryTheory.Monoidal.Action.ModuleFunctor

/-!
# Scalar-linear relative tensor functors

Throughout, `C` is a monoidal category with coequalizers in which tensoring on either side with
any object preserves (universe-`0` small) colimits: the context in which Mathlib forms the tensor
product of bimodules `Bimod.tensorBimod`, and in which `Bimod.rightModTensor` is defined.

For monoid objects `X`, `Y` and `Z` of such a preadditive `C`, whiskering of mixed bimodules is
additive (`Bimod.whiskerRight_add`, `Bimod.whiskerLeft_add`). These statements only assume that
the tensoring functors they use are additive: tensoring on the left with `X` and on the right with
`Z`, for the additive structure of `Bimod X Z`, and tensoring on the right with `Y` and with the
fixed bimodule (resp. on the left with `Y` and with the fixed bimodule). If `C` is `R`-linear and
these tensoring functors are `R`-linear, whiskering is `R`-linear (`Bimod.whiskerRight_smul`,
`Bimod.whiskerLeft_smul`).

For monoid objects `A` and `B` of a monoidal preadditive `C`, right `A`-modules are bimodules over
the trivial monoid and `A`, and the same quotient computations apply to relative tensoring. Relative
tensoring with an `A`-`B`-bimodule is additive on right-module morphisms
(`Bimod.rightModTensor_additive`), and the functor `Bimod.rightModTensorFunctor A B` from
bimodules to ordinary functors between right-module categories is additive
(`TauCeti.rightModTensorFunctor_additive`). If `C` is moreover monoidal `R`-linear, both are
`R`-linear (`Bimod.rightModTensor_linear`, `TauCeti.rightModTensorFunctor_linear`). Monoidal
preadditivity (resp. linearity) is what the additive (resp. linear) structures on the categories
of right modules require.

`Bimod.rightModTensorModule R V` is the relative tensor functor `- ⊗_A V` with its module
lineators `Bimod.rightModTensorLineatorIso` (`Bimod.rightModTensorModule_μₗ`,
`Bimod.rightModTensorModule_δₗ`), as a scalar-linear module functor. The functor
`TauCeti.rightModTensorModuleFunctor R A B` sends bimodule morphisms to the equivariant natural
transformations `Bimod.rightModTensorMap`; forgetting the module structure recovers
`Bimod.rightModTensorFunctor A B` (`TauCeti.rightModTensorModuleFunctor_comp_forget`).

This supplies the scalar-linear realization of the functor from bimodules to module functors of
EGNO, Proposition 7.11.1. It does not claim the full right-exact Eilenberg–Watts equivalence or
finite tensor-category hypotheses.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, AMS, 2015, Section 7.11, Proposition 7.11.1.

Author: jcguu95@gmail.com; aided by Muse Spark and Codex.
-/

public section
noncomputable section

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace Bimod

section Whiskering

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] {X Y Z : Mon C} [(tensorLeft X.X).Additive] [(tensorRight Z.X).Additive]

/-- Right whiskering of mixed bimodules preserves sums of morphisms. -/
theorem whiskerRight_add [(tensorRight Y.X).Additive] {P P' : Bimod X Y} (f g : P ⟶ P')
    (Q : Bimod Y Z) [(tensorRight Q.X).Additive] :
    whiskerRight (f + g) Q = whiskerRight f Q + whiskerRight g Q := by
  ext1
  apply tensor_hom_ext
  have h : (f.hom + g.hom) ▷ Q.X = f.hom ▷ Q.X + g.hom ▷ Q.X := (tensorRight Q.X).map_add
  simp only [tensorπ_whiskerRight_hom, add_hom, Preadditive.comp_add, h, Preadditive.add_comp]

/-- Left whiskering of mixed bimodules preserves sums of morphisms. -/
theorem whiskerLeft_add [(tensorLeft Y.X).Additive] (P : Bimod X Y) [(tensorLeft P.X).Additive]
    {Q Q' : Bimod Y Z} (f g : Q ⟶ Q') :
    whiskerLeft P (f + g) = whiskerLeft P f + whiskerLeft P g := by
  ext1
  apply tensor_hom_ext
  have h : P.X ◁ (f.hom + g.hom) = P.X ◁ f.hom + P.X ◁ g.hom := (tensorLeft P.X).map_add
  simp only [tensorπ_whiskerLeft_hom, add_hom, Preadditive.comp_add, h, Preadditive.add_comp]

variable {R : Type*} [Semiring R] [Linear R C] [(tensorLeft X.X).Linear R]
  [(tensorRight Z.X).Linear R]

/-- Right whiskering of mixed bimodules preserves scalar multiples of morphisms. -/
theorem whiskerRight_smul [(tensorRight Y.X).Additive] [(tensorRight Y.X).Linear R]
    {P P' : Bimod X Y} (r : R) (f : P ⟶ P') (Q : Bimod Y Z) [(tensorRight Q.X).Linear R] :
    whiskerRight (r • f) Q = r • whiskerRight f Q := by
  ext1
  apply tensor_hom_ext
  have h : (r • f.hom) ▷ Q.X = r • f.hom ▷ Q.X := (tensorRight Q.X).map_smul r f.hom
  simp only [tensorπ_whiskerRight_hom, smul_hom, Linear.comp_smul, h, Linear.smul_comp]

/-- Left whiskering of mixed bimodules preserves scalar multiples of morphisms. -/
theorem whiskerLeft_smul [(tensorLeft Y.X).Additive] [(tensorLeft Y.X).Linear R]
    (P : Bimod X Y) [(tensorLeft P.X).Linear R]
    {Q Q' : Bimod Y Z} (r : R) (f : Q ⟶ Q') :
    whiskerLeft P (r • f) = r • whiskerLeft P f := by
  ext1
  apply tensor_hom_ext
  have h : P.X ◁ (r • f.hom) = r • P.X ◁ f.hom := (tensorLeft P.X).map_smul r f.hom
  simp only [tensorπ_whiskerLeft_hom, smul_hom, Linear.comp_smul, h, Linear.smul_comp]

end Whiskering

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B : Mon C}

variable [Preadditive C] [MonoidalPreadditive C]

/-- Relative tensoring with a fixed bimodule preserves sums of right-module morphisms. -/
instance rightModTensor_additive (V : Bimod A B) : (rightModTensor V).Additive where
  map_add {M N} f g := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext V
    simp only [rightModTensorπ_map_hom, Mod.add_hom, unmop_add, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Relative tensoring with a fixed bimodule preserves scalar multiples of module morphisms. -/
instance rightModTensor_linear (V : Bimod A B) : (rightModTensor V).Linear R where
  map_smul {M N} f r := by
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply rightModTensor_hom_ext V
    simp only [rightModTensorπ_map_hom, Mod.smul_hom, unmop_smul, Linear.comp_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

attribute [local instance] Mod.rightModLeftAction

/-- Relative tensoring `- ⊗_A V` with an `A`-`B`-bimodule, with its module lineators
`Bimod.rightModTensorLineatorIso`, as a scalar-linear module functor. -/
@[expose] def rightModTensorModule (V : Bimod A B) :
    TauCeti.ModuleFunctor R C (Mod Cᴹᵒᵖ (mop A.X)) (Mod Cᴹᵒᵖ (mop B.X)) where
  toFunctor := rightModTensor V
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := rightModTensorLeftLinear V

/-- The underlying functor of `rightModTensorModule R V` is `rightModTensor V`. -/
@[simp] theorem rightModTensorModule_toFunctor (V : Bimod A B) :
    (rightModTensorModule R V).toFunctor = rightModTensor V := (rfl)

/-- The lax lineator of `rightModTensorModule R V` is `Bimod.rightModTensorLineatorIso`. -/
@[simp] theorem rightModTensorModule_μₗ (V : Bimod A B) (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    Functor.LaxLeftLinear.μₗ (rightModTensorModule R V).toFunctor X M =
      (rightModTensorLineatorIso V X M).hom :=
  rightModTensorLeftLinear_μₗ V X M

/-- The oplax lineator of `rightModTensorModule R V` is the inverse of
`Bimod.rightModTensorLineatorIso`. -/
@[simp] theorem rightModTensorModule_δₗ (V : Bimod A B) (X : C) (M : Mod Cᴹᵒᵖ (mop A.X)) :
    Functor.OplaxLeftLinear.δₗ (rightModTensorModule R V).toFunctor X M =
      (rightModTensorLineatorIso V X M).inv :=
  rightModTensorLeftLinear_δₗ V X M

/-- A morphism of bimodules induces a natural transformation that is equivariant for the module
lineators of `rightModTensorModule`. -/
theorem isLeftLinear_rightModTensorModule_map {V W : Bimod A B} (f : V ⟶ W) :
    NatTrans.IsLeftLinear (F₁ := (rightModTensorModule R V).toFunctor)
      (F₂ := (rightModTensorModule R W).toFunctor) (rightModTensorMap f) C := by
  refine ⟨fun X M ↦ ?_⟩
  -- The equivariance of `rightModTensorMap f` for the lax lineators, stated with them.
  have h := by
    letI := rightModTensorLaxLeftLinear V
    letI := rightModTensorLaxLeftLinear W
    have := isLeftLinear_rightModTensorMap f
    exact NatTrans.IsLeftLinear.μₗ_comp_app (rightModTensorMap f) X M
  rw [rightModTensorLaxLeftLinear_μₗ, rightModTensorLaxLeftLinear_μₗ] at h
  rw [rightModTensorModule_μₗ, rightModTensorModule_μₗ]
  exact h

end Bimod

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C] {A B : Mon C}

/-- Relative tensoring is additive in bimodule morphisms, as a functor to ordinary functors. -/
instance rightModTensorFunctor_additive : (Bimod.rightModTensorFunctor A B).Additive where
  map_add {V W} f g := by
    ext M : 2
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply Bimod.rightModTensor_hom_ext V
    simp only [NatTrans.app_add, Mod.add_hom, unmop_add, Preadditive.comp_add,
      Bimod.rightModTensorπ_rightModTensorMap_app_hom, Bimod.add_hom,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Relative tensoring is `R`-linear in bimodule morphisms, as a functor to ordinary functors. -/
instance rightModTensorFunctor_linear : (Bimod.rightModTensorFunctor A B).Linear R where
  map_smul {V W} f r := by
    ext M : 2
    apply Mod.hom_ext
    apply Quiver.Hom.unmop_inj
    apply Bimod.rightModTensor_hom_ext V
    simp only [NatTrans.app_smul, Mod.smul_hom, unmop_smul, Linear.comp_smul,
      Bimod.rightModTensorπ_rightModTensorMap_app_hom, Bimod.smul_hom,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

attribute [local instance] Mod.rightModLeftAction

/-- The functor from `A`-`B`-bimodules to scalar-linear module functors between right `A`-modules
and right `B`-modules, sending `V` to `Bimod.rightModTensorModule R V` and a bimodule morphism `f`
to the equivariant natural transformation `Bimod.rightModTensorMap f`. -/
@[expose] def rightModTensorModuleFunctor (A B : Mon C) :
    Bimod A B ⥤ ModuleFunctor R C (Mod Cᴹᵒᵖ (mop A.X)) (Mod Cᴹᵒᵖ (mop B.X)) :=
  Functor.Faithful.div (Bimod.rightModTensorFunctor A B) ModuleFunctor.forget
    (Bimod.rightModTensorModule R) (fun _ ↦ rfl)
    (fun f ↦ ⟨Bimod.rightModTensorMap f, Bimod.isLeftLinear_rightModTensorModule_map R f⟩)
    HEq.rfl

/-- `rightModTensorModuleFunctor R A B` sends `V` to `Bimod.rightModTensorModule R V`. -/
@[simp] theorem rightModTensorModuleFunctor_obj (V : Bimod A B) :
    (rightModTensorModuleFunctor R A B).obj V = Bimod.rightModTensorModule R V := (rfl)

/-- The underlying natural transformation of the image of `f` under
`rightModTensorModuleFunctor R A B` is `Bimod.rightModTensorMap f`. -/
@[simp] theorem rightModTensorModuleFunctor_map_val {V W : Bimod A B} (f : V ⟶ W) :
    ((rightModTensorModuleFunctor R A B).map f).val = Bimod.rightModTensorMap f := (rfl)

/-- Forgetting the module structure of `rightModTensorModuleFunctor R A B` recovers
`Bimod.rightModTensorFunctor A B`. -/
@[simp] theorem rightModTensorModuleFunctor_comp_forget :
    rightModTensorModuleFunctor R A B ⋙ ModuleFunctor.forget =
      Bimod.rightModTensorFunctor A B :=
  Functor.Faithful.div_comp _ _ _ _ _ _

end TauCeti
