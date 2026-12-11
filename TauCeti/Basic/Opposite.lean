/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Opposite

/-!
# Heterogeneous equality through taking opposites

`Opposite.op` sends any heterogeneous equality `x ≍ y` to `op x ≍ op y`.
This applies to opposite objects and opposite arrows (`Quiver.Hom.op`).
-/

public section

universe u

namespace Opposite

/-- Taking opposites preserves heterogeneous equality of elements:
if `x ≍ y`, then `op x ≍ op y`. -/
theorem op_heq {α β : Sort u} {x : α} {y : β} (h : x ≍ y) : op x ≍ op y := by
  cases h
  rfl

end Opposite
