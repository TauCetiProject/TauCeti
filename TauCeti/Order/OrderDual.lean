/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.OrderDual

/-!
# Strict comparisons on the order dual

Irreflexivity and asymmetry of a strict comparison pass to the order dual without requiring a
preorder.
-/

public section

namespace OrderDual

/-- The order dual of an irreflexive strict comparison is irreflexive. -/
instance instIrreflLT {α : Type*} [LT α] [Std.Irrefl ((· < ·) : α → α → Prop)] :
    Std.Irrefl ((· < ·) : αᵒᵈ → αᵒᵈ → Prop) :=
  inferInstanceAs (Std.Irrefl (Function.swap ((· < ·) : α → α → Prop)))

/-- The order dual of an asymmetric strict comparison is asymmetric. -/
instance instAsymmLT {α : Type*} [LT α] [Std.Asymm ((· < ·) : α → α → Prop)] :
    Std.Asymm ((· < ·) : αᵒᵈ → αᵒᵈ → Prop) :=
  inferInstanceAs (Std.Asymm (Function.swap ((· < ·) : α → α → Prop)))

end OrderDual
