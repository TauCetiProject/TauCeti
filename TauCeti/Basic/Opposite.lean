/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Opposite

/-!
# Heterogeneous equality of opposite objects

Opposite objects retain heterogeneous equality when their carrier types are identified.
This transports object-valued operations between opposite hom-categories.
-/

public section

universe u

namespace Opposite

/-- Taking the opposite of objects preserves heterogeneous equality of their carrier types. -/
theorem op_heq {α β : Sort u} {x : α} {y : β} (h : x ≍ y) : op x ≍ op y := by
  cases h
  rfl

end Opposite
