/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Quotient

/-!
# Ideal action and tensoring with quotient representables

The subgroup killed when tensoring with a quotient representable is the value of the ideal action.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace TauCeti.MorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (I : MorphismIdeal C) (X : C)

/-- At `X`, the ideal action is the subgroup used by tensoring with the quotient right
representable on `X`. -/
theorem yonedaTensorSubgroup_eq_smul_carrier (F : ModCat.{w} C) :
    ModCat.yonedaTensorSubgroup (I.op.yonedaSubmodule (Opposite.op X)) F =
      (I.toLeftMorphismIdeal.smul F).carrier (Opposite.op X) := by
  rw [ModCat.yonedaTensorSubgroup, I.toLeftMorphismIdeal.carrier_smul]
  congr 1
  funext Y
  ext f
  simpa only [Set.mem_ofPred_eq, toLeftMorphismIdeal_hom] using
    (I.op.mem_yonedaSubmodule (Opposite.op X) f).trans (I.mem_op_hom f)

end TauCeti.MorphismIdeal
