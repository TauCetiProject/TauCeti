/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Sums of products of sequences with ladder relations

Let `p`, `q`, `g` and `h` be sequences in a commutative ring, and let `α` be a sequence with
`α 0 = 0`. The sequence `q` is given by the ladder relation
`q k = α k * p (k - 1) - α (k + 1) * p (k + 1)`, which holds for instance when `p` consists of the
values of the Hermite functions at a point and `q` of those of their derivatives, and `g` is given
in the same way by `h`. The sum of `p k * g k - q k * h k` over the `k < n` with the parity of `n`
then telescopes to the sum of `p k * g k` over all `k < n`, with one boundary term.

## Main results

* `TauCeti.sum_range_mul_sub_mul_of_ladder`: the telescoping identity.
-/

public section

open Finset

namespace TauCeti

/-- **Telescoping of ladder relations.** Let `α 0 = 0`. If
`q k = α k * p (k - 1) - α (k + 1) * p (k + 1)` for the `k < n` with the parity of `n`, and
`g k = α k * h (k - 1) - α (k + 1) * h (k + 1)` for the other `k < n`, then the sum of
`p k * g k - q k * h k` over the `k < n` with the parity of `n` is
`∑_{k < n} p k * g k + α n * p (n - 1) * h n`. The `k < n` with the parity of `n` are
`2 * j + n % 2` for `j < n / 2`. -/
theorem sum_range_mul_sub_mul_of_ladder {R : Type*} [CommRing R] {p q g h α : ℕ → R}
    (h0 : α 0 = 0) {n : ℕ}
    (hq : ∀ k < n, Even (n + k) → q k = α k * p (k - 1) - α (k + 1) * p (k + 1))
    (hg : ∀ k < n, Odd (n + k) → g k = α k * h (k - 1) - α (k + 1) * h (k + 1)) :
    ∑ j ∈ range (n / 2), (p (2 * j + n % 2) * g (2 * j + n % 2) -
        q (2 * j + n % 2) * h (2 * j + n % 2)) =
      ∑ k ∈ range n, p k * g k + α n * p (n - 1) * h n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one =>
    have h1 := hg 0 one_pos (by simp)
    simp only [h0, zero_mul, zero_sub, zero_add] at h1
    simp [h1]
    ring
  | more n ih _ =>
    have ih := ih (fun k hk hnk ↦ hq k (by omega) (by grind)) fun k hk hnk ↦
      hg k (by omega) (by grind)
    have hqn := hq n (by omega) (by grind)
    have hgn := hg (n + 1) (by omega) (by grind)
    rw [Nat.add_sub_cancel] at hgn
    rw [Nat.add_div_right _ two_pos, Nat.add_mod_right, Finset.sum_range_succ, ih,
      Nat.div_add_mod, Finset.sum_range_succ, Finset.sum_range_succ,
      show n + 2 - 1 = n + 1 by omega, hqn, hgn]
    ring

end TauCeti
