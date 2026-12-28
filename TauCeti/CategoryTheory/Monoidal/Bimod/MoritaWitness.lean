/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.RelativeTensor
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Right-module images of internal-algebra Morita witnesses

A witness is an existing `Bicategory.Equivalence` in `Bimod.monBicategory`. Equivalences compose
using the generic `Bicategory.Equivalence.trans`; its `trans_hom`, `trans_inv`, `trans_unit` and
`trans_counit` lemmas expose the factors and comparison isomorphisms without a second
bimodule-specific composition API.

This module supplies the genuinely bimodule-specific part: the chosen unit comparison between
the identity right-module functor and tensoring successively with the two sides of a witness.
The counit comparison is its image under the generic symmetry `Bicategory.Equivalence.symm`.
Their component formulas use the landed tensor-composition and regular-unit maps.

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
  {A B : Mon C}

/-- Use the landed bicategory of monoids and mixed bimodules. -/
noncomputable local instance bimoduleBicategory : Bicategory (Mon C) := Bimod.monBicategory

/-- The chosen unit comparison on right modules, using the regular and composition maps. -/
noncomputable def rightModUnit (e : Bicategory.Equivalence A B) :
    𝟭 (Mod Cᴹᵒᵖ (mop A.X)) ≅ rightModTensor e.hom ⋙ rightModTensor e.inv :=
  (rightModTensorRegularIso A).symm ≪≫ (rightModTensorFunctor A A).mapIso e.unit ≪≫
    (rightModTensorCompIso e.hom e.inv).symm

/-- The chosen counit comparison is the symmetric witness's unit comparison, reversed. -/
noncomputable def rightModCounit (e : Bicategory.Equivalence A B) :
    rightModTensor e.inv ⋙ rightModTensor e.hom ≅ 𝟭 (Mod Cᴹᵒᵖ (mop B.X)) :=
  (rightModUnit e.symm).symm

/-- The forward unit map retains the chosen bimodule unit, in its original direction. -/
@[simp]
theorem rightModUnit_hom (e : Bicategory.Equivalence A B) :
    (rightModUnit e).hom = (rightModTensorRegularIso A).inv ≫
      rightModTensorMap e.unit.hom ≫ (rightModTensorCompIso e.hom e.inv).inv := rfl

/-- The reverse unit map retains the inverse of the chosen bimodule unit. -/
@[simp]
theorem rightModUnit_inv (e : Bicategory.Equivalence A B) :
    (rightModUnit e).inv = (rightModTensorCompIso e.hom e.inv).hom ≫
      rightModTensorMap e.unit.inv ≫ (rightModTensorRegularIso A).hom := by
  simp only [rightModUnit, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]

/-- The forward counit map is the reverse unit map for the symmetric witness. -/
@[simp]
theorem rightModCounit_hom (e : Bicategory.Equivalence A B) :
    (rightModCounit e).hom = (rightModTensorCompIso e.inv e.hom).hom ≫
      rightModTensorMap e.counit.hom ≫ (rightModTensorRegularIso B).hom := by
  change (rightModUnit e.symm).inv = _
  rw [rightModUnit_inv]
  rfl

/-- The reverse counit map is the forward unit map for the symmetric witness. -/
@[simp]
theorem rightModCounit_inv (e : Bicategory.Equivalence A B) :
    (rightModCounit e).inv = (rightModTensorRegularIso B).inv ≫
      rightModTensorMap e.counit.inv ≫ (rightModTensorCompIso e.inv e.hom).inv := by
  change (rightModUnit e.symm).hom = _
  rw [rightModUnit_hom]
  rfl

end Bimod.MoritaWitness
