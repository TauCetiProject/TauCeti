/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounding partial sums by aligned block sums

`Finset.abs_sum_range_le_of_blocks` splits a prefix into blocks according to the base-`b`
digits of its length. Each digit contributes at most `b - 1` blocks of the corresponding size.
-/

public section

namespace Finset

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

/-- A sum over `q` consecutive blocks of length `B` and a remainder of length `r` is bounded by
`q` times a common bound for the blocks plus the modulus of the remainder. -/
theorem abs_sum_range_mul_add_le {f : ℕ → G} {β : G} {A B q : ℕ} (r : ℕ)
    (h : ∀ j < q, |∑ i ∈ range B, f (A + j * B + i)| ≤ β) :
    |∑ i ∈ range (q * B + r), f (A + i)| ≤ q • β + |∑ i ∈ range r, f (A + q * B + i)| := by
  rw [sum_range_add, mul_comm q B, sum_range_mul_eq_sum_sum]
  simp only [← add_assoc, mul_comm B]
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  simpa only [card_range] using abs_sum_le_card_nsmul (s := range q) (B := β)
    fun j hj ↦ h j (mem_range.1 hj)

/-- **Splitting along the digits.** If the sums of `f` over the blocks `ℓ b^m ≤ i < (ℓ + 1) b^m`
are bounded by `β m` for every `m < M`, then the sum over the first `n < b^M` indices of such a
block for `m = M` is bounded by `(b - 1) ∑_{m < M} β m`. -/
theorem abs_sum_range_le_of_blocks {b : ℕ} {f : ℕ → G} {β : ℕ → G} (M : ℕ)
    (h : ∀ m < M, ∀ ℓ, |∑ i ∈ range (b ^ m), f (ℓ * b ^ m + i)| ≤ β m) :
    ∀ ℓ n, n < b ^ M →
      |∑ i ∈ range n, f (ℓ * b ^ M + i)| ≤ (b - 1) • ∑ m ∈ range M, β m := by
  induction M with
  | zero =>
    intro ℓ n hn
    simp [show n = 0 by simpa using hn]
  | succ M ih =>
    intro ℓ n hn
    have hpos : 0 < b ^ M := Nat.pos_of_ne_zero fun h0 ↦ by simp [pow_succ, h0] at hn
    have hq : n / b ^ M ≤ b - 1 :=
      Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul hpos).2 (by rwa [pow_succ'] at hn))
    have hstart (j : ℕ) : ℓ * b ^ (M + 1) + j * b ^ M = (ℓ * b + j) * b ^ M := by ring
    have hsplit := abs_sum_range_mul_add_le (f := f) (β := β M) (A := ℓ * b ^ (M + 1))
      (B := b ^ M) (q := n / b ^ M) (n % b ^ M) fun j _ ↦ by rw [hstart]; exact h M M.lt_succ_self _
    rw [Nat.div_add_mod', hstart] at hsplit
    have hrest := ih (fun m hm ↦ h m (hm.trans M.lt_succ_self)) (ℓ * b + n / b ^ M) (n % b ^ M)
      (Nat.mod_lt _ hpos)
    rw [sum_range_succ, nsmul_add, add_comm _ ((b - 1) • β M)]
    exact hsplit.trans (add_le_add
      (nsmul_le_nsmul_left ((abs_nonneg _).trans (h M M.lt_succ_self 0)) hq) hrest)

end Finset
