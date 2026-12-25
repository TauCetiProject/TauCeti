/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Monotonicity of binomial and multichoose coefficients

Mathlib's `Nat.choose_le_choose` says that `C(n, k)` grows with `n`. This file records that
`C(a + b, a)` grows with both `a` and `b`, that `C(a + r, b + r)` grows strictly with `r` when
`b < a`, and that `n.multichoose k` grows strictly with `k` when `2 ≤ n`.

## Main results

* `Nat.choose_add_le_choose_add`: `C(a + b, a) ≤ C(c + d, c)` for `a ≤ c` and `b ≤ d`.
* `Nat.choose_lt_choose_add_add`: `C(a, b) < C(a + r, b + r)` for `b < a` and `0 < r`.
* `Nat.multichoose_le_multichoose`: multichoose grows with both arguments for positive sizes.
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

/-- Moving down a diagonal of Pascal's triangle strictly increases the binomial coefficients:
`C(a, b) < C(a + r, b + r)` for `b < a` and `0 < r`. -/
theorem choose_lt_choose_add_add {a b r : ℕ} (hba : b < a) (hr : 0 < r) :
    a.choose b < (a + r).choose (b + r) := by
  have hstep (s : ℕ) : (a + s).choose (b + s) < (a + (s + 1)).choose (b + (s + 1)) := by
    rw [← Nat.add_assoc, ← Nat.add_assoc, choose_succ_succ]
    exact Nat.lt_add_of_pos_right (choose_pos (by omega))
  exact strictMono_nat_of_lt_succ (f := fun s => (a + s).choose (b + s)) hstep hr

/-- The multiset count is monotone in the number of available elements and in the
positive size of the multiset. With no available elements, the count drops from one
to zero as the size increases from zero to one. -/
theorem multichoose_le_multichoose {m n k l : ℕ} (hmn : m ≤ n) (hk : 0 < k) (hkl : k ≤ l) :
    m.multichoose k ≤ n.multichoose l := by
  cases m with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [multichoose_zero_succ]
    exact Nat.zero_le _
  | succ m =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.lt_of_lt_of_le (Nat.succ_pos m) hmn).ne'
    simpa only [multichoose_eq, succ_add_sub_one, Nat.add_comm m k, Nat.add_comm n l] using
      choose_add_le_choose_add hkl (Nat.le_of_succ_le_succ hmn)

/-- With at least two available elements, the number of multisets strictly increases with size. -/
theorem multichoose_lt_multichoose_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    n.multichoose k < n.multichoose (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [multichoose_succ_succ (m + 1) k, multichoose_eq (m + 1) (k + 1)]
  exact Nat.lt_add_of_pos_left (choose_pos (by omega))

end Nat
