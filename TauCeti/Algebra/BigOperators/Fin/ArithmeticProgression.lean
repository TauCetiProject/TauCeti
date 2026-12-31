/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Counting entries of arithmetic progressions over `Fin n`

For an integer arithmetic progression of length `n` and positive step `d`, the number of entries
strictly above an integer threshold `x` is a clamped floor quotient:

* `Fin.sum_ite_lt_sub_mul`: for the falling progression `A, A - d, …, A - d (n - 1)`, the count
  is `max 0 (min n ⌊(A + d - 1 - x) / d⌋)`.
* `Fin.sum_ite_lt_add_mul`: for the rising progression `A, A + d, …, A + d (n - 1)`, the count
  is `max 0 (min n ⌊(A + d n - 1 - x) / d⌋)`.

## Attribution

Adapted and generalized from `New.Data.sum_ite_lt_sub_two_mul` and `New.Data.sum_ite_lt_add_two_mul`
in `src/New/UpperBound/Objects/Parameters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), from step `2`
to arbitrary positive integer step `d`.
-/

public section

namespace Fin

/-- The number of entries strictly above `x` of the falling arithmetic progression
`A, A - d, …, A - d * (n - 1)` of positive step `d` is `⌊(A + d - 1 - x) / d⌋` clamped to
`[0, n]`. -/
theorem sum_ite_lt_sub_mul {d : ℤ} (hd : 0 < d) (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - d * (b : ℤ) then (1 : ℤ) else 0) =
      max 0 (min (n : ℤ) ((A + d - 1 - x) / d)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hlt : x < A - d * (n : ℤ) ↔ (n : ℤ) + 1 ≤ (A + d - 1 - x) / d := by
      rw [Int.le_ediv_iff_mul_le hd]
      have : ((n : ℤ) + 1) * d = d * (n : ℤ) + d := by ring
      omega
    split_ifs with h
    · have := hlt.mp h
      omega
    · have := mt hlt.mpr h
      omega

/-- The number of entries strictly above `x` of the rising arithmetic progression
`A, A + d, …, A + d * (n - 1)` of positive step `d` is `⌊(A + d * n - 1 - x) / d⌋` clamped to
`[0, n]`. -/
theorem sum_ite_lt_add_mul {d : ℤ} (hd : 0 < d) (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + d * (b : ℤ) then (1 : ℤ) else 0) =
      max 0 (min (n : ℤ) ((A + d * (n : ℤ) - 1 - x) / d)) := by
  have h (b : Fin n) :
      A + d * (b : ℤ) = (A + d * ((n : ℤ) - 1)) - d * ((Fin.revPerm b : Fin n) : ℤ) := by
    have hb : ((Fin.revPerm b : Fin n) : ℤ) = (n : ℤ) - 1 - b := by
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hb]
    ring
  simp_rw [h]
  rw [Equiv.sum_comp Fin.revPerm
      (fun b : Fin n ↦ if x < (A + d * ((n : ℤ) - 1)) - d * (b : ℤ) then (1 : ℤ) else 0),
    sum_ite_lt_sub_mul hd]
  have hnum : A + d * ((n : ℤ) - 1) + d - 1 - x = A + d * (n : ℤ) - 1 - x := by ring
  rw [hnum]

end Fin
