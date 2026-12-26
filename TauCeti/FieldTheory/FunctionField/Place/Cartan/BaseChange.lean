/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Cartan.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

/-!
# Smith type under extension of places

The order of the image of a uniformizer scales the entire ordered tuple of Smith
exponents, including negative entries. In particular completion preserves the tuple.
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti.Place

variable {k k' F E : Type*} [Field k] [Field k'] [Field F] [Field E]
  [Algebra k F] [Algebra k' E] {n : ℕ} (P : Place k F) (Q : Place k' E)

/-- Completion preserves the ordered Smith type of every invertible matrix over `F`. -/
@[simp] theorem cartanExponents_completionEmbedding (g : GL (Fin n) F) :
    (GeneralLinearGroup.map (P.completionEmbedding : F →+* P.Completion) g).cartanExponents
      P.completionPlace.integers = g.cartanExponents P.integers := by
  exact P.cartanExponents_map_of_ord_eq P.completionPlace
    (P.completionEmbedding : F →+* P.Completion) P.ord_completionEmbedding g

variable [Algebra k k'] [Algebra F E] [Algebra k E] [IsScalarTower k k' E]
  [IsScalarTower k F E] [Algebra.IsIntegral F E] (k)

/-- For an algebraic extension of function fields the scaling factor is the ramification
index of the place upstairs. -/
theorem cartanExponents_algebraMap_restrict (g : GL (Fin n) F) :
    (GeneralLinearGroup.map (algebraMap F E) g).cartanExponents Q.integers =
      fun i ↦ (Q.ramificationIdx F : ℤ) * g.cartanExponents (Q.restrict k F).integers i :=
  cartanExponents_map_of_ord _ _ _ (Q.ord_algebraMap_restrict k F) g

end TauCeti.Place
