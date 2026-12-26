/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# The exit of an integer path from an interval

An integer path in discrete time which moves by at most one at each step cannot jump over an
integer. If it is in `[a, b]` at time `m`, then it stays in `[a, b]` up to and including its first
exit from the open interval `(a, b)` after time `m`, and it is at `a` or at `b` at that exit.

These are statements about single paths, without measurability or topology. They are the versions
for discrete time of `Continuous.mem_Icc_of_le_hittingAfter_compl_Ioo` and
`Continuous.eval_untopA_hittingAfter_compl_Ioo_eq_or_eq`, which need a densely ordered time set.

## Main statements

* `Function.mem_Icc_of_natCast_le_hittingAfter_compl_Ioo`: up to its first exit from `(a, b)` the
  path stays in `[a, b]`.
* `Function.eq_or_eq_of_hittingAfter_compl_Ioo_eq_natCast`: at a finite first exit time from
  `(a, b)` the path is at `a` or at `b`.
-/

public section

open Set

/-- Let an integer path be in `[a, b]` at time `m` and move by at most one at each later step. Up to
and including its first exit from `(a, b)` after time `m` it stays in `[a, b]`. -/
theorem Function.mem_Icc_of_natCast_le_hittingAfter_compl_Ioo {f : ℕ → ℤ} {a b : ℤ} {m n : ℕ}
    (hmn : m ≤ n) (hstart : f m ∈ Icc a b) (hstep : ∀ i ≥ m, |f (i + 1) - f i| ≤ 1)
    (hn : (n : WithTop ℕ) ≤ Function.hittingAfter f (Ioo a b)ᶜ m) : f n ∈ Icc a b := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact hstart
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
  have hk : m ≤ k := Nat.lt_succ_iff.1 hlt
  have h : f k ∈ Ioo a b := by
    have hk' : (k : WithTop ℕ) < (k + 1 : ℕ) := by exact_mod_cast k.lt_succ_self
    simpa using Function.notMem_of_lt_hittingAfter hk (hk'.trans_le hn)
  have := abs_le.1 (hstep k hk)
  simp only [mem_Ioo, mem_Icc] at h ⊢
  lia

/-- An integer path which is in `[a, b]` at time `m` and moves by at most one at each later step is
at `a` or `b` at a finite first exit time from `(a, b)` after time `m`. -/
theorem Function.eq_or_eq_of_hittingAfter_compl_Ioo_eq_natCast {f : ℕ → ℤ} {a b : ℤ} {m n : ℕ}
    (hstart : f m ∈ Icc a b) (hstep : ∀ i ≥ m, |f (i + 1) - f i| ≤ 1)
    (hn : Function.hittingAfter f (Ioo a b)ᶜ m = n) : f n = a ∨ f n = b := by
  obtain ⟨hmn, hexit, -⟩ := Function.hittingAfter_eq_natCast_iff.1 hn
  have hmem := Function.mem_Icc_of_natCast_le_hittingAfter_compl_Ioo hmn hstart hstep hn.ge
  simp only [mem_compl_iff, mem_Ioo, mem_Icc] at hexit hmem
  lia
