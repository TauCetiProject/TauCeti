/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Composition of coherent internal-algebra Morita witnesses

A witness is an existing `Bicategory.Equivalence` in `Bimod.monBicategory`. Given isomorphisms
from the two relative products to regular bimodules, use
`Bicategory.Equivalence.mkOfAdjointifyCounit` with the inverse of the first comparison to
obtain a coherent witness. Its counit is adjointified; the original second comparison need
not already satisfy the triangle laws.

`Bimod.MoritaWitness.comp` composes the existing adjunctions. Its forward bimodule is the
relative product of the forward factors; its inverse uses the inverse factors in reverse
order. The unit and counit retain the whiskered formulas of `Bicategory.Adjunction.comp`.
The right-module comparisons use the landed tensor-composition and regular-unit maps.

This is the fixed-base internal-algebra construction, not categorical Morita transitivity
for finite tensor categories. The latter requires the exactness hypotheses of EGNO,
Definition 7.12.17 and Proposition 7.12.18. The relative-product and right-module conventions
are those of EGNO, Definitions 7.8.21 and 7.8.25, Exercise 7.8.28 and Proposition 7.11.1.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalOpposite Limits
open CategoryTheory.Bicategory

namespace Bimod.MoritaWitness

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
  {A B D : Mon C}

noncomputable local instance : Bicategory (Mon C) := Bimod.monBicategory

variable (e : Bicategory.Equivalence A B) (f : Bicategory.Equivalence B D)

instance : IsIso (e.adj.comp f.adj).unit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    Bicategory.Equivalence.adj, bicategoricalComp]
  infer_instance

instance : IsIso (e.adj.comp f.adj).counit := by
  dsimp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
    Bicategory.Equivalence.adj, bicategoricalComp]
  infer_instance

/-- Compose coherent witnesses, with inverse factors in reverse order. -/
@[simps! hom inv]
noncomputable def comp : Bicategory.Equivalence A D where
  hom := e.hom ≫ f.hom
  inv := f.inv ≫ e.inv
  unit := asIso (e.adj.comp f.adj).unit
  counit := asIso (e.adj.comp f.adj).counit
  left_triangle := by
    apply Iso.ext
    exact (e.adj.comp f.adj).left_triangle

/-- The composite unit retains the unit of the existing composed adjunction. -/
@[simp]
theorem comp_unit_hom :
    (comp e f).unit.hom = e.unit.hom ⊗≫ e.hom ◁ f.unit.hom ▷ e.inv ⊗≫
      𝟙 ((e.hom ≫ f.hom) ≫ (f.inv ≫ e.inv)) := rfl

/-- The composite counit retains the counit of the existing composed adjunction. -/
@[simp]
theorem comp_counit_hom :
    (comp e f).counit.hom = 𝟙 ((f.inv ≫ e.inv) ≫ (e.hom ≫ f.hom)) ⊗≫ f.inv ◁ e.counit.hom ▷ f.hom ⊗≫ f.counit.hom := rfl

/-- The inverse unit reverses the whiskered unit comparison. -/
@[simp]
theorem comp_unit_inv :
    (comp e f).unit.inv = 𝟙 ((e.hom ≫ f.hom) ≫ (f.inv ≫ e.inv)) ⊗≫ e.hom ◁ f.unit.inv ▷ e.inv ⊗≫ e.unit.inv := by
  apply (cancel_mono (comp e f).unit.hom).1
  rw [Iso.inv_hom_id, comp_unit_hom]
  simp [bicategoricalComp] <;> bicategory

/-- The inverse counit reverses the whiskered counit comparison. -/
@[simp]
theorem comp_counit_inv :
    (comp e f).counit.inv = f.counit.inv ⊗≫ f.inv ◁ e.counit.inv ▷ f.hom ⊗≫
      𝟙 ((f.inv ≫ e.inv) ≫ (e.hom ≫ f.hom)) := by
  apply (cancel_mono (comp e f).counit.hom).1
  rw [Iso.inv_hom_id, comp_counit_hom]
  simp [bicategoricalComp] <;> bicategory

/-- The chosen unit comparison on right modules, using the regular and composition maps. -/
noncomputable def rightModUnit :
    𝟭 (Mod Cᴹᵒᵖ (mop A.X)) ≅ rightModTensor e.hom ⋙ rightModTensor e.inv :=
  (rightModTensorRegularIso A).symm ≪≫ (rightModTensorFunctor A A).mapIso e.unit ≪≫
    (rightModTensorCompIso e.hom e.inv).symm

/-- The chosen counit comparison on right modules. -/
noncomputable def rightModCounit :
    rightModTensor e.inv ⋙ rightModTensor e.hom ≅ 𝟭 (Mod Cᴹᵒᵖ (mop B.X)) :=
  rightModTensorCompIso e.inv e.hom ≪≫ (rightModTensorFunctor B B).mapIso e.counit ≪≫
    rightModTensorRegularIso B

/-- The forward unit map retains the chosen bimodule unit, in its original direction. -/
@[simp]
theorem rightModUnit_hom :
    (rightModUnit e).hom = (rightModTensorRegularIso A).inv ≫
      rightModTensorMap e.unit.hom ≫ (rightModTensorCompIso e.hom e.inv).inv := rfl

/-- The reverse unit map retains the inverse of the chosen bimodule unit. -/
@[simp]
theorem rightModUnit_inv :
    (rightModUnit e).inv = (rightModTensorCompIso e.hom e.inv).hom ≫
      rightModTensorMap e.unit.inv ≫ (rightModTensorRegularIso A).hom := by
  simp only [rightModUnit, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]

/-- The forward counit map retains the chosen bimodule counit. -/
@[simp]
theorem rightModCounit_hom :
    (rightModCounit e).hom = (rightModTensorCompIso e.inv e.hom).hom ≫
      rightModTensorMap e.counit.hom ≫ (rightModTensorRegularIso B).hom := rfl

/-- The reverse counit map retains the inverse of the chosen bimodule counit. -/
@[simp]
theorem rightModCounit_inv :
    (rightModCounit e).inv = (rightModTensorRegularIso B).inv ≫
      rightModTensorMap e.counit.inv ≫ (rightModTensorCompIso e.inv e.hom).inv := by
  simp only [rightModCounit, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]

end Bimod.MoritaWitness
