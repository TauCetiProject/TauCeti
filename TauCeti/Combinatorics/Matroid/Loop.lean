/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Loop

/-!
# Loopless matroids

This file supplements Mathlib's `Mathlib.Combinatorics.Matroid.Loop`. The free matroid
`Matroid.freeOn E`, in which every subset of `E` is independent, has no loops
(`Matroid.freeOn_loopless`), so results about loopless matroids apply to it.
-/

public section

namespace Matroid

variable {α : Type*}

/-- The free matroid on any set is loopless. -/
instance freeOn_loopless (E : Set α) : (freeOn E).Loopless :=
  loopless_iff_forall_not_isLoop.2 fun e _ ↦ freeOn_not_isLoop E e

end Matroid
