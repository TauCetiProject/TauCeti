/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Exact pairings of tensor powers

An exact pairing of `X` and `Y` induces an exact pairing of the tensor powers `X^⊗n` and `Y^⊗n`, by
nesting `n` copies of the pairing. Since the dual of a tensor product is the tensor product of the
duals in the opposite order, the last factor of `Y^⊗n` is paired with the first factor of `X^⊗n`.

## Main declarations

* `TauCeti.tensorPowExactPairing`: the exact pairing of `X^⊗n` and `Y^⊗n`;
* `TauCeti.tensorPowExactPairing_succ_evaluation` and
  `TauCeti.tensorPowExactPairing_succ_coevaluation`: the recursive formulas.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The exact pairing of the tensor powers `X^⊗n` and `Y^⊗n` induced by an exact pairing of `X`
and `Y`. In the recursive step, `Y^⊗(n+1)` is split as `Y^⊗n ⊗ Y`, which is paired with
`X^⊗(n+1) = X ⊗ X^⊗n`. -/
@[instance_reducible]
def tensorPowExactPairing {X Y : C} (p : ExactPairing X Y) :
    (n : ℕ) → ExactPairing (tensorPow X n) (tensorPow Y n)
  | 0 => exactPairingUnit
  | n + 1 =>
    @exactPairingCongrRight C _ _ _ _ _
      (@ExactPairing.tensor C _ _ _ _ _ _ p (tensorPowExactPairing p n)) (tensorPowSuccIso Y n).symm

/-- The pairing of the zeroth tensor powers is the pairing of the unit with itself. -/
@[simp]
theorem tensorPowExactPairing_zero {X Y : C} (p : ExactPairing X Y) :
    tensorPowExactPairing p 0 = exactPairingUnit := (rfl)

/-- The recursive formula for the evaluation of the pairing of tensor powers. -/
theorem tensorPowExactPairing_succ_evaluation {X Y : C} (p : ExactPairing X Y) (n : ℕ) :
    @evaluation C _ _ _ _ (tensorPowExactPairing p (n + 1)) =
      (tensorPowSuccIso Y n).inv ▷ tensorPow X (n + 1) ≫
        @evaluation C _ _ _ _
          (@ExactPairing.tensor C _ _ _ _ _ _ p (tensorPowExactPairing p n)) :=
  @exactPairingCongrRight_evaluation C _ _ _ _ _
    (@ExactPairing.tensor C _ _ _ _ _ _ p (tensorPowExactPairing p n)) _

/-- The recursive formula for the coevaluation of the pairing of tensor powers. -/
theorem tensorPowExactPairing_succ_coevaluation {X Y : C} (p : ExactPairing X Y) (n : ℕ) :
    @coevaluation C _ _ _ _ (tensorPowExactPairing p (n + 1)) =
      @coevaluation C _ _ _ _
          (@ExactPairing.tensor C _ _ _ _ _ _ p (tensorPowExactPairing p n)) ≫
        tensorPow X (n + 1) ◁ (tensorPowSuccIso Y n).hom :=
  @exactPairingCongrRight_coevaluation C _ _ _ _ _
    (@ExactPairing.tensor C _ _ _ _ _ _ p (tensorPowExactPairing p n)) _

end TauCeti
