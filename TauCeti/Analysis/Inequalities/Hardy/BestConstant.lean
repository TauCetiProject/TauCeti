/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.Hardy

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The best constant in Hardy's inequality for series

For `p > 1` the constant `(p / (p - 1)) ^ p` in Hardy's inequality
`∑ₙ ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p ∑ₙ aₙ ^ p` is best possible: for every
smaller constant `c` some finitely supported sequence violates the inequality with `c` in place
of `(p / (p - 1)) ^ p`. The statements also cover the degenerate exponents, where the
inequality fails for every constant: all real `p` for finite sections and all `p > 0` for series
(at `p = 0` no sequence has `∑ₙ aₙ ^ 0 < ∞` in `ℝ≥0∞`).

## Main results

* `Real.rpow_add_one_sub_one_le_mul_sum_range`: the comparison
  `(n + 1) ^ β - 1 ≤ β ∑_{k < n} (k + 1) ^ (β - 1)` for `0 ≤ β ≤ 1`, a discrete form of
  `∫₁^(n+1) t ^ (β - 1) dt = ((n + 1) ^ β - 1) / β`.
* `TauCeti.exists_mul_sum_range_lt_sum_range_hardy`: the constant of the finite-section form
  `TauCeti.sum_range_hardy_le` is best possible.
* `TauCeti.tsum_hardy_sharp`: the constant of Hardy's inequality for series in `ℝ≥0∞` is best
  possible.

## Proof route

Take `aₖ = (k + 1) ^ (-1 / p)` for `k < N`, so that `∑_{n < N} aₙ ^ p` is the harmonic sum
`H_N = ∑_{n < N} 1 / (n + 1)`. Comparing the sum `a₀ + ⋯ + aₙ` with an integral, via Bernoulli's
inequality, bounds the `n`-th average below by `(p / (p - 1)) (n + 1) ^ (-1 / p) uₙ` with
`uₙ = 1 - (n + 1) ^ (-(p - 1) / p) → 1`. Since `H_N → ∞`, the averages contribute at least
`(p / (p - 1)) ^ p (1 - ε) H_N` for large `N` (`Asymptotics.IsLittleO.sum_range`). This is the
argument of Hardy–Littlewood–Pólya, p. 241; the lean-CKMA counterpart is
`discrete_hardy_constant_le` in `CKMA/Analysis/Inequalities/Hardy.lean`
(https://github.com/bjbraams/lean-CKMA), with the same test sequence.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 326, p. 239, and its proof, p. 241.
-/

public section

open Finset Filter Topology Asymptotics
open scoped ENNReal

namespace Real

/-- For `x > 0` and `0 ≤ β ≤ 1`, `(x + 1) ^ β - x ^ β ≤ β x ^ (β - 1)`: the increment of the
concave function `t ↦ t ^ β` over `[x, x + 1]` is at most its slope at `x`. -/
theorem rpow_add_one_sub_rpow_le {x : ℝ} (hx : 0 < x) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (x + 1) ^ β - x ^ β ≤ β * x ^ (β - 1) := by
  have hb := rpow_one_add_le_one_add_mul_self (s := x⁻¹)
    (by linarith [inv_pos.2 hx]) hβ0 hβ1
  have hsplit : x + 1 = x * (1 + x⁻¹) := by field_simp
  rw [hsplit, mul_rpow hx.le (by positivity), rpow_sub_one hx.ne', div_eq_mul_inv]
  have h := mul_le_mul_of_nonneg_left hb (rpow_nonneg hx.le β)
  linarith [show x ^ β * (1 + β * x⁻¹) = x ^ β + β * (x ^ β * x⁻¹) by ring]

/-- For `0 ≤ β ≤ 1`, `(n + 1) ^ β - 1 ≤ β ∑_{k < n} (k + 1) ^ (β - 1)`, a discrete form of
`∫₁^(n+1) t ^ (β - 1) dt = ((n + 1) ^ β - 1) / β`. -/
theorem rpow_add_one_sub_one_le_mul_sum_range {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) ^ β - 1 ≤ β * ∑ k ∈ range n, ((k : ℝ) + 1) ^ (β - 1) := by
  have htel := sum_range_sub (fun k : ℕ ↦ ((k : ℝ) + 1) ^ β) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_rpow] at htel
  rw [← htel, mul_sum]
  exact sum_le_sum fun k _ ↦ rpow_add_one_sub_rpow_le (by positivity) hβ0 hβ1

end Real

namespace TauCeti

/-- For `p > 1` and `m = n + 1`, the average of `aₖ = (k + 1) ^ (-1 / p)`, `k ≤ n`, satisfies
`((a₀ + ⋯ + aₙ) / m) ^ p ≥ (p / (p - 1)) ^ p (1 - m ^ (-(1 - 1 / p))) ^ p / m`. -/
private theorem le_hardy_average_rpow_neg_inv {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (p / (p - 1)) ^ p * ((1 - ((n : ℝ) + 1) ^ (-(1 - p⁻¹))) ^ p * ((n : ℝ) + 1)⁻¹) ≤
      ((∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ (-p⁻¹)) / ((n : ℝ) + 1)) ^ p := by
  set m : ℝ := (n : ℝ) + 1
  set β : ℝ := 1 - p⁻¹
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ0 : 0 < β := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hβ1 : β ≤ 1 := sub_le_self _ (inv_nonneg.2 hp0.le)
  have hC : p / (p - 1) = β⁻¹ := by
    have hpβ : p * β = p - 1 := by simp only [β, mul_sub, mul_one, mul_inv_cancel₀ hp0.ne']
    rw [← hpβ, div_mul_cancel_left₀ hp0.ne']
  have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  -- `m ^ β - 1 ≤ β (a₀ + ⋯ + aₙ)`, by comparison with `∫₁^(m+1) t ^ (β - 1) dt`.
  have hsum : m ^ β - 1 ≤ β * ∑ k ∈ range (n + 1), ((k : ℝ) + 1) ^ (-p⁻¹) := by
    have h := Real.rpow_add_one_sub_one_le_mul_sum_range hβ0.le hβ1 (n + 1)
    rw [show β - 1 = -p⁻¹ by ring, Nat.cast_add, Nat.cast_one] at h
    exact (sub_le_sub_right (Real.rpow_le_rpow hm0.le (le_add_of_nonneg_right zero_le_one)
      hβ0.le) 1).trans h
  have hbase : 0 ≤ 1 - m ^ (-β) := sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos hm
    (neg_nonpos.2 hβ0.le))
  -- `(1 - m ^ (-β)) m ^ (-1 / p) = (m ^ β - 1) / m`.
  have hkey : (1 - m ^ (-β)) * m ^ (-p⁻¹) = (m ^ β - 1) / m := by
    rw [sub_mul, one_mul, ← Real.rpow_add hm0, sub_div, ← Real.rpow_sub_one hm0.ne',
      show -β + -p⁻¹ = -1 by ring, show β - 1 = -p⁻¹ by ring, Real.rpow_neg_one, one_div]
  have hpow : (m ^ (-p⁻¹)) ^ p = m⁻¹ := by
    rw [← Real.rpow_mul hm0.le, neg_mul, inv_mul_cancel₀ hp0.ne', Real.rpow_neg_one]
  rw [← hpow, ← Real.mul_rpow hbase (Real.rpow_nonneg hm0.le _),
    ← Real.mul_rpow (div_pos hp0 (sub_pos.2 hp)).le (mul_nonneg hbase (Real.rpow_nonneg hm0.le _)),
    hkey, hC]
  refine Real.rpow_le_rpow (mul_nonneg (inv_nonneg.2 hβ0.le) (div_nonneg (sub_nonneg.2
    (Real.one_le_rpow hm hβ0.le)) hm0.le)) ?_ hp0.le
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hm0.le
  rw [inv_mul_le_iff₀ hβ0]
  exact hsum

/-- For `p > 1` and `ε > 0` there is `N` with `H_N = ∑_{n < N} 1 / (n + 1) > 0` and
`(1 - ε) H_N ≤ ∑_{n < N} (1 - (n + 1) ^ (-(1 - 1 / p))) ^ p / (n + 1)`: the factors tend to `1`
and the harmonic sums diverge. -/
private theorem exists_one_sub_mul_harmonic_le {p : ℝ} (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ ∧ (1 - ε) * ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ ≤
      ∑ n ∈ range N, (1 - ((n : ℝ) + 1) ^ (-(1 - p⁻¹))) ^ p * ((n : ℝ) + 1)⁻¹ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set g : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  set u : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 1) ^ (-(1 - p⁻¹))) ^ p
  -- `uₙ → 1`.
  have hu : Tendsto (fun n ↦ 1 - u n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 - p⁻¹))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.2 (inv_lt_one_of_one_lt₀ hp))).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h1 : Tendsto u atTop (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).rpow_const (p := p) (Or.inr hp0.le)
      rwa [sub_zero, Real.one_rpow] at h
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_self] at h
  -- The harmonic sums `H_N` tend to `∞` and `∑_{n < N} (1 - uₙ) gₙ = o(H_N)`.
  have hS : Tendsto (fun N ↦ ∑ n ∈ range N, g n) atTop atTop := by
    simpa [g, one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  have ho : (fun N ↦ ∑ n ∈ range N, (1 - u n) * g n) =o[atTop] fun N ↦ ∑ n ∈ range N, g n :=
    (by simpa using ((isLittleO_one_iff ℝ).2 hu).mul_isBigO (isBigO_refl g atTop) :
      (fun n ↦ (1 - u n) * g n) =o[atTop] g).sum_range (fun n ↦ by positivity) hS
  obtain ⟨N, hN, hSN⟩ := ((ho.def hε).and (hS.eventually_gt_atTop 0)).exists
  refine ⟨N, hSN, ?_⟩
  have h := (le_abs_self _).trans hN
  rw [Real.norm_of_nonneg hSN.le] at h
  have hsplit : ∑ n ∈ range N, (1 - u n) * g n =
      ∑ n ∈ range N, g n - ∑ n ∈ range N, u n * g n := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [hsplit] at h
  linarith

/-- **The constant in Hardy's inequality for finite sections is best possible.** For every real
`p` and every `c < (p / (p - 1)) ^ p` there are a nonnegative sequence `a` and an `N` with
`c ∑_{n < N} aₙ ^ p < ∑_{n < N} ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p`. For `p > 1` this is the
sharpness of `TauCeti.sum_range_hardy_le`; for `p ≤ 1` the unit spike at `0` violates the
inequality for every constant. -/
theorem exists_mul_sum_range_lt_sum_range_hardy {p : ℝ} {c : ℝ}
    (hc : c < (p / (p - 1)) ^ p) :
    ∃ (a : ℕ → ℝ) (N : ℕ), (∀ n, 0 ≤ a n) ∧ c * ∑ n ∈ range N, a n ^ p <
      ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1)) ^ p := by
  rcases le_or_gt p 1 with hp | hp
  · -- The unit spike at `0`: its averages are `(n + 1)⁻¹ ≤ (n + 1)⁻¹ ^ p`, of divergent sum.
    set a : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    have ha (n : ℕ) : 0 ≤ a n := ite_nonneg zero_le_one le_rfl
    have havg (n : ℕ) : (∑ k ∈ range (n + 1), a k) / ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
      simp [a]
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨a, 1, ha, by simpa [a] using hc⟩
    obtain ⟨N, hN, hN1⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      c).and (eventually_ge_atTop 1)).exists
    refine ⟨a, N, ha, ?_⟩
    have hsum : ∑ n ∈ range N, a n ^ p = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.2 hN1) fun n _ hn ↦ by
        simp [a, hn, Real.zero_rpow hp0]]
      simp [a]
    rw [hsum, mul_one]
    refine hN.trans_le (sum_le_sum fun n _ ↦ ?_)
    rw [havg, one_div]
    calc ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity)
          (inv_le_one_of_one_le₀ (by simp)) hp
  · set K := (p / (p - 1)) ^ p
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hp0 (sub_pos.2 hp)) p
    set ε := (K - c) / (2 * K)
    obtain ⟨N, hSN, hlow⟩ := exists_one_sub_mul_harmonic_le hp (ε := ε)
      (div_pos (sub_pos.2 hc) (by positivity))
    refine ⟨fun k ↦ ((k : ℝ) + 1) ^ (-p⁻¹), N, fun k ↦ by positivity, ?_⟩
    have hpow (n : ℕ) : (((n : ℝ) + 1) ^ (-p⁻¹)) ^ p = ((n : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_mul (by positivity), neg_mul, inv_mul_cancel₀ hp0.ne', Real.rpow_neg_one]
    simp_rw [hpow]
    calc c * ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ < K * (1 - ε) * ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ := by
          refine mul_lt_mul_of_pos_right ?_ hSN
          have : K * (1 - ε) = (K + c) / 2 := by
            simp only [ε]
            field_simp
            ring
          linarith
      _ ≤ K * ∑ n ∈ range N, (1 - ((n : ℝ) + 1) ^ (-(1 - p⁻¹))) ^ p * ((n : ℝ) + 1)⁻¹ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hlow hK.le
      _ ≤ _ := by
          rw [mul_sum]
          exact sum_le_sum fun n _ ↦ le_hardy_average_rpow_neg_inv hp n

/-- **The constant in Hardy's inequality for series is best possible.** For `p > 0` and every
`c < (p / (p - 1)) ^ p` in `ℝ≥0∞` there is a sequence `a`, which can be taken finitely
supported, with `∑ₙ aₙ ^ p < ∞` and
`c ∑ₙ aₙ ^ p < ∑ₙ ((a₀ + ⋯ + aₙ) / (n + 1)) ^ p`. See Hardy–Littlewood–Pólya, *Inequalities*,
Theorem 326. For `0 < p ≤ 1` the unit spike at `0` violates the inequality for every finite
constant; at `p = 0` every sequence has `∑ₙ aₙ ^ 0 = ∞`. -/
theorem tsum_hardy_sharp {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal ((p / (p - 1)) ^ p)) :
    ∃ a : ℕ → ℝ≥0∞, ∑' n, a n ^ p ≠ ⊤ ∧
      c * ∑' n, a n ^ p < ∑' n : ℕ, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p := by
  obtain ⟨b, N, hb, hlt⟩ :=
    exists_mul_sum_range_lt_sum_range_hardy (ENNReal.toReal_lt_of_lt_ofReal hc)
  set a : ℕ → ℝ≥0∞ := fun n ↦ if n < N then ENNReal.ofReal (b n) else 0
  have hsum : ∑' n, a n ^ p = ENNReal.ofReal (∑ n ∈ range N, b n ^ p) := by
    rw [tsum_eq_sum (s := range N) fun n hn ↦ by
        have hn' : ¬n < N := fun h ↦ hn (mem_range.2 h)
        simp [a, hn', ENNReal.zero_rpow_of_pos hp],
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (hb n) _]
    exact sum_congr rfl fun n hn ↦ by
      simp [a, mem_range.1 hn, ENNReal.ofReal_rpow_of_nonneg (hb n) hp.le]
  -- For `n < N` the averages of `a` are those of `b`.
  have havg (n : ℕ) (hn : n ∈ range N) :
      ENNReal.ofReal (((∑ k ∈ range (n + 1), b k) / ((n : ℝ) + 1)) ^ p) =
        ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p := by
    have hs : ∑ k ∈ range (n + 1), ENNReal.ofReal (b k) = ∑ k ∈ range (n + 1), a k :=
      sum_congr rfl fun k hk ↦ by simp [a, (mem_range.1 hk).trans_le (mem_range.1 hn)]
    rw [ofReal_sum_range_div_rpow hp.le fun k _ ↦ hb k, hs]
  refine ⟨a, hsum ▸ ENNReal.ofReal_ne_top, ?_⟩
  calc c * ∑' n, a n ^ p = ENNReal.ofReal (c.toReal * ∑ n ∈ range N, b n ^ p) := by
        rw [hsum, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne_top]
    _ < ENNReal.ofReal (∑ n ∈ range N,
          ((∑ k ∈ range (n + 1), b k) / ((n : ℝ) + 1)) ^ p) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
          (sum_nonneg fun n _ ↦ Real.rpow_nonneg (hb n) _))).2 hlt
    _ = ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / ((n : ℝ≥0∞) + 1)) ^ p := by
        rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (div_nonneg
          (sum_nonneg fun k _ ↦ hb k) (by positivity)) _]
        exact sum_congr rfl havg
    _ ≤ _ := sum_le_tsum _

end TauCeti
