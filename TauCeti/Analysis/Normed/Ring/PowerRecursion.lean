/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Sequences with a power recursion cannot decay at the negative end

Let `x : ℤ → R` be a sequence in a normed ring with `x i ^ Q = x (i + d)` for all `i`, where `d` is
positive. Going back by `d` steps takes a `Q`-th root, so the norms along a backward
progression stay bounded below by `min 1 ‖x i‖`. Hence such a sequence is zero if it tends to zero
at `-∞`. This is the mechanism that rules out nonzero sections of a negative twist on a ring of
power series in characteristic `p`, where `Q` is a power of `p`.

## Main results

* `TauCeti.eq_zero_of_pow_eq_of_tendsto_atBot`: a sequence with `x i ^ Q = x (i + d)` for all `i`
  that tends to zero at `-∞` is zero.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021).
-/

open Filter Topology

namespace TauCeti

public section

variable {R : Type*} [NormedRing R]

/-- Along the backward progression `i - d * k`, the norms stay above `min 1 ‖x i‖`. -/
private theorem min_one_norm_le_norm_of_pow_eq {Q d : ℕ} {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i + d)) (i : ℤ) (k : ℕ) :
    min 1 ‖x i‖ ≤ ‖x (i - ((d * k : ℕ) : ℤ))‖ := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · -- For `Q = 0` every term of the sequence is `1`.
    have h1 (j : ℤ) : x j = 1 := by
      rw [← sub_add_cancel j (d : ℤ), ← hx, pow_zero]
    simp [h1]
  induction k with
  | zero => simp
  | succ k ih =>
    have e : i - ((d * (k + 1) : ℕ) : ℤ) + (d : ℤ) = i - ((d * k : ℕ) : ℤ) := by
      push_cast
      ring
    have hp : ‖x (i - ((d * k : ℕ) : ℤ))‖ ≤ ‖x (i - ((d * (k + 1) : ℕ) : ℤ))‖ ^ Q := by
      rw [← e, ← hx]
      exact norm_pow_le' _ hQ
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ‖x (i - ((d * (k + 1) : ℕ) : ℤ))‖ < 1 := hlt.trans_le (min_le_left _ _)
    have h2 := pow_le_of_le_one (norm_nonneg (x (i - ((d * (k + 1) : ℕ) : ℤ)))) h1.le hQ.ne'
    linarith

/-- A sequence `x : ℤ → R` in a normed ring with `x i ^ Q = x (i + d)` for all `i` and some `d > 0`
is zero as soon as it tends to zero at `-∞`. -/
theorem eq_zero_of_pow_eq_of_tendsto_atBot {Q d : ℕ} (hd : 0 < d) {x : ℤ → R}
    (hx : ∀ i, x i ^ Q = x (i + d)) (hdecay : Tendsto x atBot (𝓝 0)) : x = 0 := by
  funext i
  by_contra hi
  have hm : 0 < min 1 ‖x i‖ := lt_min one_pos (norm_pos_iff.2 hi)
  obtain ⟨N, hN⟩ := eventually_atBot.1
    ((tendsto_zero_iff_norm_tendsto_zero.1 hdecay).eventually (gt_mem_nhds hm))
  -- Go back from `i` by enough steps of length `d` to reach an index below `N`.
  have hj : i - ((d * (i - N).toNat : ℕ) : ℤ) ≤ N := by
    have h1 : i - N ≤ ((i - N).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (((i - N).toNat : ℕ) : ℤ) ≤ ((d * (i - N).toNat : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ hd
    linarith
  exact (hN _ hj).not_ge (min_one_norm_le_norm_of_pow_eq hx i _)

end

end TauCeti
