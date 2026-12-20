/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.Linarith

/-!
# Comparing the centralizer and period-image dimensions

For half-rank `d` and residue degree `m`, compare the upper bound `4d²`
on the dimension of the Frobenius centralizer with the lower bound
`md(d+1)/2` on the dimension of the projected period-image closure.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §6, proof of Lemma 6.2.
-/

public section

namespace TauCeti.LawrenceVenkatesh

/-- For positive `d`, the dimension bound `4d²` is strictly below
`md(d+1)/2` exactly when `8d < m(d+1)`. -/
theorem four_mul_sq_lt_mul_mul_succ_div_two_iff {d : ℕ} (hd : 0 < d) (m : ℕ) :
    4 * d ^ 2 < m * d * (d + 1) / 2 ↔ 8 * d < m * (d + 1) := by
  have he : 2 ∣ m * d * (d + 1) := by
    rw [Nat.mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.even_mul_succ_self d).two_dvd m
  obtain ⟨c, hc⟩ := he
  rw [hc, Nat.mul_div_cancel_left c (by decide : 0 < 2)]
  constructor
  · intro h
    by_contra! hle
    nlinarith [Nat.mul_le_mul_left d hle]
  · intro h
    nlinarith [Nat.mul_lt_mul_of_pos_left h hd]

/-- Residue degree at least eight suffices for every positive half-rank. -/
theorem four_mul_sq_lt_mul_mul_succ_div_two_of_eight_le {d m : ℕ} (hd : 0 < d) (hm : 8 ≤ m) :
    4 * d ^ 2 < m * d * (d + 1) / 2 := by
  rw [four_mul_sq_lt_mul_mul_succ_div_two_iff hd]
  nlinarith

end TauCeti.LawrenceVenkatesh
