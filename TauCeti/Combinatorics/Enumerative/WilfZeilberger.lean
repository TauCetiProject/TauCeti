/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Wilf–Zeilberger pairs

A pair of functions `F G : ℕ → ℤ → E` with values in an additive commutative group is a
*Wilf–Zeilberger pair* (WZ pair) if `F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)` for all
`n ∈ ℕ` and `k ∈ ℤ`. Summing the WZ equation over `k` telescopes the right side, so a WZ pair
certifies that `∑ₖ F(n, k)` does not depend on `n`; summing it over `n` gives the companion
identity for `∑ₙ G(n, k)`.

## Main definitions

* `TauCeti.IsWZPair F G`: the WZ equation.

## Main results

* `TauCeti.IsWZPair.hasSum_symmetricIcc_eq`: if `G(n, k) → 0` as `k → ±∞` and the symmetric
  partial sums `∑_{|k| ≤ N} F(n, k)` converge to `S(n)`, then `S(n) = S(0)`.
* `TauCeti.IsWZPair.tsum_eq`: the same for unconditionally summable `F(n, ·)`.
* `TauCeti.tendsto_sum_range_sub_of_wz`: for sums over `k ∈ ℕ`, `S(n + 1) - S(n) = -G(n, 0)`.
* `TauCeti.IsWZPair.tendsto_sum_Ico_companion`: the companion identity
  `∑_{n ≥ 0} G(n, k) = ∑_{j ≤ k - 1} (f(j) - F(0, j))`, where `f(j) = lim_n F(n, j)`.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Section 7.1: the WZ
  equation (7.1.2), p. 124, and Theorem 7.1.1, (7.1.7) and (7.1.8), p. 127.

The definition and the symmetric and unconditional certification are adapted from B. Braams,
`lean-COMB` (<https://github.com/bjbraams/lean-COMB>), file
`COMB/Hypergeometric/WilfZeilberger.lean`.
-/

public section

open Filter Finset SummationFilter
open scoped Topology

namespace TauCeti

variable {E : Type*} [AddCommGroup E]

/-- Telescoping over an interval of integers: `∑_{m ≤ k < n} (G(k + 1) - G(k)) = G(n) - G(m)` for
`m ≤ n`. -/
private theorem sum_Ico_int_sub (G : ℤ → E) {m n : ℤ} (h : m ≤ n) :
    ∑ k ∈ Ico m n, (G (k + 1) - G k) = G n - G m := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = m + t := ⟨(n - m).toNat, by omega⟩
  have := sum_range_sub (fun j : ℕ ↦ G (m + j)) t
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at this
  rw [sum_Ico_int_add_eq_sum_range, this]

/-- `F G : ℕ → ℤ → E` form a *Wilf–Zeilberger pair* if
`F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)` for all `n ∈ ℕ` and `k ∈ ℤ`
(Petkovšek–Wilf–Zeilberger, (7.1.2)). -/
def IsWZPair (F G : ℕ → ℤ → E) : Prop :=
  ∀ (n : ℕ) (k : ℤ), F (n + 1) k - F n k = G n (k + 1) - G n k

/-- The defining property of a Wilf–Zeilberger pair. -/
theorem isWZPair_iff {F G : ℕ → ℤ → E} :
    IsWZPair F G ↔ ∀ (n : ℕ) (k : ℤ), F (n + 1) k - F n k = G n (k + 1) - G n k :=
  Iff.rfl

variable [TopologicalSpace E] [ContinuousSub E] [T2Space E]

namespace IsWZPair

variable {F G : ℕ → ℤ → E}

/-- **Wilf–Zeilberger certification** (Petkovšek–Wilf–Zeilberger, Theorem 7.1.1, (7.1.7)): for a
WZ pair with values in a Hausdorff additive group with continuous subtraction, if `G(n, k) → 0` as
`k → ±∞` for each `n` and the symmetric partial sums `∑_{|k| ≤ N} F(n, k)` converge to `S(n)` for
each `n`, then `S(n) = S(0)` for all `n`. -/
theorem hasSum_symmetricIcc_eq (h : IsWZPair F G)
    (hG_top : ∀ n, Tendsto (G n) atTop (𝓝 0)) (hG_bot : ∀ n, Tendsto (G n) atBot (𝓝 0))
    {S : ℕ → E} (hS : ∀ n, HasSum (F n) (S n) (symmetricIcc ℤ)) (n : ℕ) :
    S n = S 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hsum := (hasSum_symmetricIcc_iff.1 (hS (n + 1))).sub (hasSum_symmetricIcc_iff.1 (hS n))
    have hdiff : Tendsto (fun N : ℕ ↦ G n (N + 1) - G n (-N)) atTop (𝓝 0) := by
      simpa using ((hG_top n).comp (tendsto_atTop_add_const_right _ 1
        tendsto_natCast_atTop_atTop)).sub
        ((hG_bot n).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    refine sub_eq_zero.1 (tendsto_nhds_unique hsum (hdiff.congr fun N ↦ ?_))
    have hI : Icc (-(N : ℤ)) N = Ico (-(N : ℤ)) (N + 1) := by
      ext k
      simp only [mem_Icc, mem_Ico]
      omega
    rw [← sum_sub_distrib, hI, ← sum_Ico_int_sub (G n) (by omega)]
    exact sum_congr rfl fun k _ ↦ (h n k).symm

/-- **Wilf–Zeilberger certification**, unconditional form: for a WZ pair with values in a
Hausdorff additive group with continuous subtraction, if `G(n, k) → 0` as `k → ±∞` and `F(n, ·)`
is summable for each `n`, then `∑ₖ F(n, k) = ∑ₖ F(0, k)`. -/
theorem tsum_eq (h : IsWZPair F G)
    (hG_top : ∀ n, Tendsto (G n) atTop (𝓝 0)) (hG_bot : ∀ n, Tendsto (G n) atBot (𝓝 0))
    (hF : ∀ n, Summable (F n)) (n : ℕ) :
    ∑' k, F n k = ∑' k, F 0 k :=
  h.hasSum_symmetricIcc_eq hG_top hG_bot
    (fun m ↦ (hF m).hasSum.mono_left (symmetricIcc ℤ).le_atTop) n

/-- **The companion identity** (Petkovšek–Wilf–Zeilberger, Theorem 7.1.1, (7.1.8)): for a WZ pair
with values in a Hausdorff additive group with continuous subtraction, if `F(n, k) → f(k)` as
`n → ∞` for each `k`, the partial sums `∑_{n < N} G(n, k)` converge to `g(k)` for each `k`, and
`g(k) → 0` as `k → -∞`, then `∑_{-L ≤ j < k} (f(j) - F(0, j)) → g(k)` as `L → ∞`. -/
theorem tendsto_sum_Ico_companion (h : IsWZPair F G) {f g : ℤ → E}
    (hF₁ : ∀ k, Tendsto (fun n ↦ F n k) atTop (𝓝 (f k)))
    (hg : ∀ k, Tendsto (fun N ↦ ∑ n ∈ range N, G n k) atTop (𝓝 (g k)))
    (hG₂ : Tendsto g atBot (𝓝 0)) (k : ℤ) :
    Tendsto (fun L : ℕ ↦ ∑ j ∈ Ico (-(L : ℤ)) k, (f j - F 0 j)) atTop (𝓝 (g k)) := by
  have hstep (j : ℤ) : f j - F 0 j = g (j + 1) - g j := by
    refine tendsto_nhds_unique ((hF₁ j).comp (tendsto_add_atTop_nat 0) |>.sub_const (F 0 j))
      (((hg (j + 1)).sub (hg j)).congr fun N ↦ ?_)
    rw [Function.comp_apply, Nat.add_zero, ← sum_range_sub (fun n ↦ F n j), ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ (h n j).symm
  have hlim : Tendsto (fun L : ℕ ↦ g k - g (-(L : ℤ))) atTop (𝓝 (g k)) := by
    simpa using tendsto_const_nhds.sub
      (hG₂.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (-k).toNat] with L hL
  rw [sum_congr rfl fun j _ ↦ hstep j, sum_Ico_int_sub g (by omega)]

end IsWZPair

/-- **Wilf–Zeilberger certification, one-sided form**: let `F G : ℕ → ℕ → E` satisfy the WZ
equation `F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)` at all `n, k ∈ ℕ`, with values in a
Hausdorff additive group with continuous subtraction. If `G(n, k) → 0` as `k → ∞` and
`∑_{k < N} F(n, k) → S(n)` for each `n`, then `S(n + 1) - S(n) = -G(n, 0)`. -/
theorem tendsto_sum_range_sub_of_wz {F G : ℕ → ℕ → E}
    (h : ∀ n k : ℕ, F (n + 1) k - F n k = G n (k + 1) - G n k)
    (hG : ∀ n, Tendsto (G n) atTop (𝓝 0)) {S : ℕ → E}
    (hS : ∀ n, Tendsto (fun N ↦ ∑ k ∈ range N, F n k) atTop (𝓝 (S n))) (n : ℕ) :
    S (n + 1) - S n = -G n 0 := by
  refine tendsto_nhds_unique ((hS (n + 1)).sub (hS n)) ?_
  rw [← zero_sub]
  refine ((hG n).sub_const (G n 0)).congr fun N ↦ ?_
  rw [← sum_range_sub (G n), ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ (h n k).symm

end TauCeti
