/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs

/-!
# Commuting actions in a scalar tower

For a bimodule the left action commutes with the right action, hence also with scalars
acting through the right action. The intervening monoid is an explicit argument since
it cannot be inferred from the two actions in the conclusion.
-/

public section

/-- An action commuting with the action of `T` also commutes with scalars acting via `T`. -/
theorem TauCeti.smulCommClass_of_isScalarTower {R S : Type*} (T : Type*) {M : Type*}
    [SMul R M] [SMul S T] [SMul S M] [Monoid T] [MulAction T M]
    [IsScalarTower S T M] [SMulCommClass R T M] : SMulCommClass R S M where
  smul_comm r s m := by
    rw [← smul_one_smul T s m, smul_comm r, smul_one_smul]
