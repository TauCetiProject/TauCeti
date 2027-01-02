/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sigma
public import Mathlib.Order.SuccPred.Basic

/-!
# Predecessors in disjoint sums

In a disjoint sum of preorders, elements of distinct summands are incomparable.
The predecessor of `⟨i, x⟩` is therefore `⟨i, Order.pred x⟩`.
-/

public section

variable {ι : Type*} {α : ι → Type*}

namespace Sigma

open Order

variable [∀ i, Preorder (α i)] [∀ i, PredOrder (α i)]

/-- The predecessor order on a disjoint sum is computed in each summand. -/
instance predOrder : PredOrder (Σ i, α i) where
  pred x := ⟨x.1, pred x.2⟩
  pred_le x := Sigma.mk_le_mk_iff.mpr (pred_le _)
  min_of_le_pred := by
    rintro _ h _ ⟨i, a, b, hab⟩
    exact Sigma.mk_le_mk_iff.mpr (min_of_le_pred ((Sigma.mk_le_mk_iff (α := α) (i := i)).mp h) hab)
  le_pred_of_lt := by
    rintro _ _ ⟨i, a, b, h⟩
    exact Sigma.mk_le_mk_iff.mpr (le_pred_of_lt h)

@[simp] theorem pred_mk (i : ι) (x : α i) :
    pred (Sigma.mk i x) = Sigma.mk i (pred x) := (rfl)

end Sigma
