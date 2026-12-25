/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# Cofibrant and fibrant objects of the opposite model category

For a model category `C`, an object of `Cᵒᵖ` is cofibrant exactly when the underlying object of
`C` is fibrant, and conversely. Hence bifibrant objects of `Cᵒᵖ` are the opposites of bifibrant
objects of `C`.
-/

public section

open CategoryTheory Limits

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An object of the opposite model category is cofibrant exactly when the underlying object is
fibrant. -/
lemma isCofibrant_op_iff (X : Cᵒᵖ) : IsCofibrant X ↔ IsFibrant X.unop := by
  rw [isCofibrant_iff_of_isInitial (terminal.from X.unop).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]

/-- An object of the opposite model category is fibrant exactly when the underlying object is
cofibrant. -/
lemma isFibrant_op_iff (X : Cᵒᵖ) : IsFibrant X ↔ IsCofibrant X.unop := by
  rw [isFibrant_iff_of_isTerminal (initial.to X.unop).op
    (terminalOpOfInitial initialIsInitial), fibration_op_iff]

variable (C)

/-- The cofibrant objects of `Cᵒᵖ` are the opposites of the fibrant objects of `C`. -/
lemma cofibrantObjects_op : cofibrantObjects Cᵒᵖ = (fibrantObjects C).op := by
  ext X
  exact isCofibrant_op_iff X

/-- The fibrant objects of `Cᵒᵖ` are the opposites of the cofibrant objects of `C`. -/
lemma fibrantObjects_op : fibrantObjects Cᵒᵖ = (cofibrantObjects C).op := by
  ext X
  exact isFibrant_op_iff X

/-- The bifibrant objects of `Cᵒᵖ` are the opposites of the bifibrant objects of `C`. -/
lemma bifibrantObjects_op : bifibrantObjects Cᵒᵖ = (bifibrantObjects C).op := by
  rw [bifibrantObjects, bifibrantObjects, cofibrantObjects_op, fibrantObjects_op,
    ObjectProperty.op_inf, inf_comm]

end HomotopicalAlgebra
