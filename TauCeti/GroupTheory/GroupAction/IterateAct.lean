/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Logic.Embedding.Basic

/-!
# Cancellation and finite sets of iterates

Composition in the monoid of iterates adds the iteration counts, so the monoid is cancellative.
The embedding from the natural numbers lets finite sets of times index the corresponding iterates.
-/

public section

namespace IterateMulAct

variable {α : Type*} {f : α → α}

/-- Multiplication adds the iteration counts. -/
@[to_additive (attr := simp) /-- Addition adds the iteration counts. -/]
theorem val_mul (a b : IterateMulAct f) : (a * b).val = a.val + b.val := (rfl)

/-- The unit has iteration count zero. -/
@[to_additive (attr := simp) /-- The additive unit has iteration count zero. -/]
theorem val_one : (1 : IterateMulAct f).val = 0 := (rfl)

/-- Left and right cancellation follow from cancellation of iteration counts. -/
@[to_additive /-- Left and right cancellation follow from cancellation of iteration counts. -/]
instance instIsCancelMul : IsCancelMul (IterateMulAct f) where
  mul_left_cancel _ _ _ h := by
    have hval := congrArg IterateMulAct.val h
    simp only [val_mul] at hval
    exact IterateMulAct.ext (Nat.add_left_cancel hval)
  mul_right_cancel _ _ _ h := by
    have hval := congrArg IterateMulAct.val h
    simp only [val_mul] at hval
    exact IterateMulAct.ext (Nat.add_right_cancel hval)

/-- The embedding sending each natural number to the corresponding iterate index. -/
@[to_additive /-- The embedding sending each natural number to the corresponding iterate index. -/]
def ofNatEmbedding (f : α → α) : ℕ ↪ IterateMulAct f where
  toFun := IterateMulAct.mk
  inj' _ _ h := congrArg IterateMulAct.val h

/-- The embedding sends a natural number to the iterate index with that count. -/
@[to_additive (attr := simp)
/-- The embedding sends a natural number to the iterate index with that count. -/]
theorem ofNatEmbedding_apply (f : α → α) (n : ℕ) : ofNatEmbedding f n = .mk n := (rfl)

end IterateMulAct
