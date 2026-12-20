/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Monotonicity of binomial and multichoose coefficients

Mathlib's `Nat.choose_le_choose` says that `C(n, k)` grows with `n`. This file records that
`C(a + b, a)` grows with both `a` and `b`, that `n.multichoose k` grows with both `n` and `k`
when `k ≠ 0`, and that it grows strictly with `k` when `2 ≤ n`.

## Main results

* `Nat.choose_add_le_choose_add`: `C(a + b, a) ≤ C(c + d, c)` for `a ≤ c` and `b ≤ d`.
* `Nat.multichoose_le_multichoose`: `m.multichoose j ≤ n.multichoose k` for `m ≤ n` and
  `0 ≠ j ≤ k`.
* `Nat.multichoose_lt_multichoose_succ`: `n.multichoose k < n.multichoose (k + 1)` for `2 ≤ n`.
-/

public section

namespace Nat

/-- `C(a + b, a)` is monotone in both `a` and `b`. -/
theorem choose_add_le_choose_add {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    (a + b).choose a ≤ (c + d).choose c :=
  calc (a + b).choose a ≤ (a + d).choose a := choose_le_choose a (Nat.add_le_add_left hbd a)
    _ = (a + d).choose d := choose_symm_add
    _ ≤ (c + d).choose d := choose_le_choose d (Nat.add_le_add_right hac d)
    _ = (c + d).choose c := choose_symm_add.symm

/-- `n.multichoose k` is monotone in `n`, and in `k` for `k ≠ 0`. The value `k = 0` is excluded
because `0.multichoose 0 = 1`, while `0.multichoose k = 0` for `k ≠ 0`. -/
theorem multichoose_le_multichoose {m n j k : ℕ} (hmn : m ≤ n) (hj : j ≠ 0) (hjk : j ≤ k) :
    m.multichoose j ≤ n.multichoose k := by
  obtain ⟨j, rfl⟩ := exists_eq_succ_of_ne_zero hj
  cases m with
  | zero => simp
  | succ m =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hmn)
    have h (a b : ℕ) : (a + 1).multichoose b = (b + a).choose b := by
      rw [multichoose_eq, Nat.add_right_comm, Nat.add_sub_cancel, Nat.add_comm]
    rw [h, h]
    exact choose_add_le_choose_add hjk (Nat.le_of_add_le_add_right hmn)

/-- With at least two available elements, the number of multisets strictly increases with size. -/
theorem multichoose_lt_multichoose_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    n.multichoose k < n.multichoose (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [multichoose_succ_succ (m + 1) k, multichoose_eq (m + 1) (k + 1)]
  exact Nat.lt_add_of_pos_left (choose_pos (by omega))

end Nat
