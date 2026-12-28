/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Clamp

import Batteries.Data.Fin.Lemmas

/-!
# Clamping the value of an index of a finite ordinal

`Fin.clamp_val_self`: clamping the value of `i : Fin (n + 1)` to `n` returns `i`, so a family
`fun i ↦ w (Fin.clamp i n)` indexed by `ℕ` restricts on `Fin (n + 1)` to `w` itself.
-/

public section

namespace Fin

/-- Clamping the value of `i : Fin (n + 1)` to `n` returns `i`. -/
@[simp]
theorem clamp_val_self {n : ℕ} (i : Fin (n + 1)) : clamp i n = i :=
  Fin.ext (by simp [i.is_le])

end Fin
