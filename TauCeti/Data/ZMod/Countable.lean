/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Countability of `ZMod n`

Every `ZMod n` is countable, uniformly in `n` (including `ZMod 0 = ℤ`), since the cast from `ℤ`
is surjective (`ZMod.intCast_surjective`).
-/

public section

namespace ZMod

/-- Every `ZMod n` is countable, as a quotient of `ℤ`. -/
instance (n : ℕ) : Countable (ZMod n) :=
  ZMod.intCast_surjective.countable

end ZMod
