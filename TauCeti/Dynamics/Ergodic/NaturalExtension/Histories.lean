/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Operations

/-!
# Backward histories of a map

A backward history, or backward orbit, of a map `T` is a sequence `x` with `T (x (n + 1)) = x n`
for every `n`: a point `x 0` with a choice of its past. The histories are the points of the natural
extension of `T`, and the unstable sets of a map that is not invertible depend on them.
-/

public section

namespace TauCeti

/-- The compatible backward histories of an endomorphism. -/
def naturalExtensionHistories {X : Type*} (T : X → X) : Set (ℕ → X) :=
  {x | ∀ n, T (x (n + 1)) = x n}

@[simp]
theorem mem_naturalExtensionHistories {X : Type*} {T : X → X} {x : ℕ → X} :
    x ∈ naturalExtensionHistories T ↔ ∀ n, T (x (n + 1)) = x n :=
  (Iff.rfl)

end TauCeti
