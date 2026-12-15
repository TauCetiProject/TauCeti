/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
import TauCeti.Algebra.Homology.Ext.Opposite

/-!
# Ext orthogonals in the opposite category

Opposition exchanges the two arguments of Ext. It therefore identifies left orthogonality
in the opposite category with right orthogonality in the original category, both in a fixed
degree and in all positive degrees.
-/

public section

namespace CategoryTheory.ObjectProperty

open Abelian Opposite

universe w w' v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasExt.{w'} Cᵒᵖ]
  {P : ObjectProperty C} {Y : C}

/-- Left Ext orthogonality in the opposite category is right Ext orthogonality in the
original category in the same degree. -/
@[simp]
theorem extLeftOrthogonal_op_iff {n : ℕ} :
    P.op.extLeftOrthogonal.{w'} n (op Y) ↔ P.extRightOrthogonal.{w} n Y := by
  simp only [extLeftOrthogonal_iff, extRightOrthogonal_iff]
  constructor
  · intro h X hX x
    exact (Ext.opAddEquiv X Y n).map_eq_zero_iff.1 (h (Y := op X) hX _)
  · intro h X hX x
    exact (Ext.opAddEquiv X.unop Y n).symm.map_eq_zero_iff.1 (h hX _)

/-- Passing to the opposite category exchanges positive right and left Ext orthogonality. -/
@[simp]
theorem positiveExtLeftOrthogonal_op_iff :
    P.op.positiveExtLeftOrthogonal.{w'} (op Y) ↔ P.positiveExtRightOrthogonal.{w} Y := by
  simp only [positiveExtLeftOrthogonal_iff, positiveExtRightOrthogonal_iff,
    extLeftOrthogonal_op_iff.{w, w'}]

end CategoryTheory.ObjectProperty
