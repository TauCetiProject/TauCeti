/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Transport of multiplicative equivalences along equal indices

`MulEquiv.cast h : M i ≃* M j` transports an element along an equality `h : i = j` of indices.
Like `cast`, it leaves the element unchanged up to heterogeneous equality
(`MulEquiv.cast_heq`, with additive version `AddEquiv.cast_heq`).
-/

public section

namespace MulEquiv

/-- Transporting an element along an equality of indices leaves it unchanged up to heterogeneous
equality. -/
@[to_additive /-- Transporting an element along an equality of indices leaves it unchanged up to
heterogeneous equality. -/]
theorem cast_heq {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)] {i j : ι} (h : i = j) (a : M i) :
    HEq (MulEquiv.cast (M := M) h a) a := by
  subst h
  rfl

end MulEquiv
