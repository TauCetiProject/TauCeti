/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Square summability from a recursion with a square root

Let `a` and `θ` be real sequences with `|θ k| ≤ a k` and

`a (k + 1) ≤ √(a k ^ 2 - θ k ^ 2) + c k`

for a summable sequence `c`. Then `∑ θ k ^ 2` converges
(`TauCeti.summable_sq_of_le_sqrt_sub_sq_add`). By Pythagoras, `√(a k ^ 2 - θ k ^ 2)` is the norm
left when a component of norm `|θ k|` is removed from a vector of norm `a k`; the lemma says that
if each such removal is followed by an error of norm at most `c k`, then the removed components
are square summable. In quasi-Newton methods this gives the Dennis–Moré condition from bounded
deterioration in the Frobenius norm.

## Main results

* `TauCeti.summable_sq_of_le_sqrt_sub_sq_add`: the square summability of `θ`.
-/

public section

open Finset

namespace TauCeti

/-- **Square summability from a recursion with a square root.** If `|θ k| ≤ a k` and
`a (k + 1) ≤ √(a k ^ 2 - θ k ^ 2) + c k` for every `k`, with `c` summable, then `∑ θ k ^ 2`
converges. Indeed the `a k` stay below `M = a 0 + ∑ |c k|`, and
`θ k ^ 2 ≤ 2 M (a k - a (k + 1) + |c k|)` telescopes. -/
theorem summable_sq_of_le_sqrt_sub_sq_add {a θ c : ℕ → ℝ} (hθa : ∀ k, |θ k| ≤ a k)
    (hc : Summable c) (hrec : ∀ k, a (k + 1) ≤ √(a k ^ 2 - θ k ^ 2) + c k) :
    Summable fun k ↦ θ k ^ 2 := by
  have ha (k : ℕ) : 0 ≤ a k := (abs_nonneg _).trans (hθa k)
  -- `r k = √(a k ^ 2 - θ k ^ 2)` lies in `[0, a k]` and `r k ^ 2 = a k ^ 2 - θ k ^ 2`.
  have hr (k : ℕ) : 0 ≤ √(a k ^ 2 - θ k ^ 2) ∧ √(a k ^ 2 - θ k ^ 2) ≤ a k ∧
      √(a k ^ 2 - θ k ^ 2) ^ 2 = a k ^ 2 - θ k ^ 2 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨ha k, by linarith [sq_nonneg (θ k)]⟩,
      Real.sq_sqrt (sub_nonneg.2 (sq_le_sq.2 ((hθa k).trans (le_abs_self _))))⟩
  have hrec' (k : ℕ) : a (k + 1) ≤ √(a k ^ 2 - θ k ^ 2) + |c k| :=
    (hrec k).trans (by gcongr; exact le_abs_self _)
  set M := a 0 + ∑' k, |c k|
  have hpart (n : ℕ) : ∑ k ∈ range n, |c k| ≤ ∑' k, |c k| :=
    hc.abs.sum_le_tsum _ fun k _ ↦ abs_nonneg _
  have hM (n : ℕ) : a n ≤ M := by
    have h : a n ≤ a 0 + ∑ k ∈ range n, |c k| := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        linarith [hrec' n, (hr n).2.1]
    linarith [hpart n]
  -- `θ k ^ 2 = (a k - r k) (a k + r k) ≤ 2 M (a k - r k) ≤ 2 M (a k - a (k + 1) + |c k|)`.
  have hkey (k : ℕ) : θ k ^ 2 ≤ 2 * M * (a k - a (k + 1) + |c k|) := by
    obtain ⟨h0, h1, h2⟩ := hr k
    have hMk := hM k
    nlinarith [mul_le_mul_of_nonneg_left (show a k + √(a k ^ 2 - θ k ^ 2) ≤ 2 * M by linarith)
      (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (show a k - √(a k ^ 2 - θ k ^ 2) ≤
        a k - a (k + 1) + |c k| by linarith [hrec' k]) (show 0 ≤ 2 * M by linarith [ha k])]
  have hsum (n : ℕ) : ∑ k ∈ range n, θ k ^ 2 ≤ 2 * M * (a 0 - a n + ∑ k ∈ range n, |c k|) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith [hkey n]
  refine summable_of_sum_range_le (c := 2 * M * M) (fun k ↦ sq_nonneg _) fun n ↦ (hsum n).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [ha n, hpart n]) (by linarith [ha 0, hM 0])

end TauCeti
