/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Ring.GeomSum

/-!
# Summation by parts against a geometric sequence

In a division ring `𝕜` with a geometric ratio `z ≠ 1`, each power `z ^ j` is the forward difference
`z ^ (j + 1) / (z - 1) - z ^ j / (z - 1)`. Pairing this telescoping identity with a sequence of
scalars `f : ℕ → R` acting on `𝕜` rewrites `∑_{j=m}^{n-1} f(j) • z^j` into boundary terms at `n`
and `m` plus the sum weighted by the forward differences `f(j) - f(j + 1)`, providing the algebraic
step behind summation-by-parts bounds and asymptotic expansions for oscillatory and alternating
partial sums.

The file also telescopes the centred geometric sum `∑_{j=-n}^{n} z^j` over a symmetric integer
interval, the form in which a root string `∑_{j=-n}^{n} e^{j α}` is evaluated at a character.

It also gives the closed form of the geometric sum `∑ i < n, δ ^ (k + i)` that starts at an integer
level `k`, for `δ ≠ 0` and `δ ≠ 1` in a division ring.

For an element `p` of a division ring that is not a root of unity, it shows that the product of a
geometric sum in a power of `p` and a factor `1 - p ^ (2 b + a n)` is not zero.

## Main results

* `TauCeti.one_sub_mul_sum_Icc_zpow`: `(1 - z) ∑_{j=-n}^{n} z^j = z^{-n} - z^{n+1}` for `z ≠ 0`.
* `TauCeti.geom_sum_zpow_add_eq`: for `δ ≠ 0`, `δ ≠ 1` in a division ring
  and an integer starting level `k`,
  `∑ i < n, δ ^ (k + i)` has the closed form `(1 - δ ^ n) / (1 - δ) * δ ^ k`.
* `TauCeti.sum_Ico_smul_pow_eq`: for `z ≠ 1` and `m ≤ n`,
  `∑ j ∈ Ico m n, f j • z ^ j = f n • (z ^ n / (z - 1)) - f m • (z ^ m / (z - 1))
    + ∑ j ∈ Ico m n, (f j - f (j + 1)) • (z ^ (j + 1) / (z - 1))`.
* `TauCeti.geom_sum_zpow_mul_one_sub_ne_zero`:
  `(∑ k ≤ n, (p ^ a) ^ k) (1 - (p ^ b)² (p ^ a) ^ n)` is not zero if `p` is not a root of unity,
  `a ≠ 0` and `2 b + a n ≠ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §2.10(ii), formula 2.10.14.
* F. W. J. Olver, *Asymptotics and Special Functions*, Chapter 8, §4.
-/

public section

open Finset

namespace TauCeti

/-- **Exact summation by parts against a geometric sequence.** For a module action of a ring `R`
on a division ring `𝕜`, `z ≠ 1`, and `m ≤ n`,
`∑_{j=m}^{n-1} f(j) • z^j = f(n) • (z^n / (z - 1)) - f(m) • (z^m / (z - 1))
  + ∑_{j=m}^{n-1} (f(j) - f(j + 1)) • (z^{j+1} / (z - 1))`. -/
theorem sum_Ico_smul_pow_eq {R 𝕜 : Type*} [Ring R] [DivisionRing 𝕜] [Module R 𝕜]
    (f : ℕ → R) {z : 𝕜} (hz : z ≠ 1) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Ico m n, f j • z ^ j =
      f n • (z ^ n / (z - 1)) - f m • (z ^ m / (z - 1)) +
        ∑ j ∈ Ico m n, (f j - f (j + 1)) • (z ^ (j + 1) / (z - 1)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hz₁ : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    have hstep : z ^ k = z ^ (k + 1) / (z - 1) - z ^ k / (z - 1) := by
      rw [← sub_div, pow_succ, ← mul_sub_one, mul_div_cancel_right₀ _ hz₁]
    have hterm : f k • z ^ k =
        f (k + 1) • (z ^ (k + 1) / (z - 1)) - f k • (z ^ k / (z - 1)) +
          (f k - f (k + 1)) • (z ^ (k + 1) / (z - 1)) := by
      conv_lhs => rw [hstep]
      rw [smul_sub, sub_smul]
      abel
    rw [sum_Ico_succ_top hmk, sum_Ico_succ_top hmk, ih, hterm]
    abel

/-- **The centred geometric sum telescopes**: for `z ≠ 0` in a division ring,
`(1 - z) ∑_{j=-n}^{n} z^j = z^{-n} - z^{n+1}`. -/
theorem one_sub_mul_sum_Icc_zpow {𝕜 : Type*} [DivisionRing 𝕜] {z : 𝕜} (hz : z ≠ 0) (n : ℕ) :
    (1 - z) * ∑ j ∈ Icc (-(n : ℤ)) n, z ^ j = z ^ (-(n : ℤ)) - z ^ (n + 1) := by
  -- Reindex `j = -n + k` with `k = 0, …, 2 n`.
  have hsum : ∑ j ∈ Icc (-(n : ℤ)) n, z ^ j = z ^ (-(n : ℤ)) * ∑ k ∈ range (2 * n + 1), z ^ k := by
    rw [sum_Icc_neg_natCast_eq_sum_range, Finset.mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sub_eq_neg_add, zpow_add₀ hz, zpow_natCast]
  -- `1 - z` commutes with the powers of `z`.
  have hc : Commute (1 - z) (z ^ (-(n : ℤ))) :=
    (Commute.one_left _).sub_left ((Commute.refl z).zpow_right₀ _)
  calc (1 - z) * ∑ j ∈ Icc (-(n : ℤ)) n, z ^ j
      = z ^ (-(n : ℤ)) * ((1 - z) * ∑ k ∈ range (2 * n + 1), z ^ k) := by
        rw [hsum, ← mul_assoc, hc.eq, mul_assoc]
    _ = z ^ (-(n : ℤ)) - z ^ (-(n : ℤ) + (2 * n + 1 : ℕ)) := by
        rw [mul_neg_geom_sum, mul_sub, mul_one, zpow_add₀ hz, zpow_natCast]
    _ = z ^ (-(n : ℤ)) - z ^ (n + 1) := by
        rw [← zpow_natCast]
        congr 2
        push_cast
        ring

/-- The geometric sum `∑ i < n, δ ^ (k + i)` with an integer starting level `k`: for `δ ≠ 0` and
`δ ≠ 1` it equals `(1 - δ ^ n) / (1 - δ) * δ ^ k`.
For `δ = 0` the closed form fails when `-n < k < 0`, where the sum contains the term `0 ^ 0 = 1`. -/
theorem geom_sum_zpow_add_eq {K : Type*} [DivisionRing K] {δ : K}
    (hδ : δ ≠ 0) (hδ₁ : δ ≠ 1) {n : ℕ} (k : ℤ) :
    ∑ i ∈ Finset.range n, δ ^ (k + (i : ℤ)) = (1 - δ ^ n) / (1 - δ) * δ ^ k := by
  have hk : ∀ i : ℕ, δ ^ (k + (i : ℤ)) = δ ^ i * δ ^ k := fun i => by
    rw [add_comm, zpow_add₀ hδ, zpow_natCast]
  have hsum : ∑ i ∈ Finset.range n, δ ^ i = (1 - δ ^ n) / (1 - δ) := by
    rw [← Nat.Ico_zero_eq_range, geom_sum_Ico' hδ₁ n.zero_le, pow_zero]
  rw [Finset.sum_congr rfl fun i _ => hk i, ← Finset.sum_mul, hsum]

/-- Let `p` be an element of a division ring that is not a root of unity; it may be zero. If `a ≠ 0`
and `2 b + a n ≠ 0`, then `(∑ k ≤ n, (p ^ a) ^ k) (1 - (p ^ b)² (p ^ a) ^ n) ≠ 0`. This is the
factor in `TauCeti.lower_iterate_succ` for `χ = p ^ a` and `s = p ^ b`. -/
theorem geom_sum_zpow_mul_one_sub_ne_zero {K : Type*} [DivisionRing K] {p : K}
    (hp : ¬IsOfFinOrder p) {a b : ℤ} (ha : a ≠ 0) {n : ℕ} (hn : 2 * b + a * n ≠ 0) :
    (∑ k ∈ range (n + 1), (p ^ a) ^ k) * (1 - (p ^ b) ^ 2 * (p ^ a) ^ n) ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h1 := pow_eq_one_of_geom_sum_eq_zero h
    rw [← zpow_natCast, ← zpow_mul] at h1
    exact hp (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero ha (by omega), h1⟩)
  · have hne : b * (2 : ℕ) + a * n ≠ 0 := by push_cast; rwa [mul_comm b]
    rw [sub_eq_zero, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add' (Or.inr (Or.inl hne))] at h
    exact hp (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hne, h.symm⟩)

end TauCeti
