/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev

/-!
# Reversal and the antidiagonal of `Fin (n + 1)`

The indices `j k : Fin (n + 1)` with `j + k = n` as natural numbers are those with `k = rev j`. This
is the condition that occurs for bilinear forms which pair the `j`-th basis vector with the
`(n - j)`-th.

## Main results

* `Fin.rev_eq_iff_val_add_val_eq`: `rev j = k` if and only if `j + k = n`.
-/

public section

namespace Fin

/-- In `Fin (n + 1)`, the reversal of `j` is `k` if and only if `j + k = n`. -/
theorem rev_eq_iff_val_add_val_eq {n : ℕ} {j k : Fin (n + 1)} :
    j.rev = k ↔ (j : ℕ) + k = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  omega

end Fin
