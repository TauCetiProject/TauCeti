/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Inequalities.Hardy.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Summable
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Copson's inequality for tails of series

For `p > 1` and a sequence `a` in `ℝ≥0∞`, the tails `Tₙ = ∑_{k ≥ n} a k` satisfy Copson's
inequality

`∑ₙ Tₙ ^ p ≤ p ^ p ∑ₙ ((n + 1) aₙ) ^ p`,

with strict inequality when `a ≠ 0` and the right side is finite. The indices start at `0`, so
`n + 1` is the index from `1` of the source.

## Main results

* `TauCeti.tsum_copson_le`: Copson's inequality for every sequence in `ℝ≥0∞`, for `p ≥ 1`.
* `TauCeti.tsum_copson_lt`: the strict inequality for nonzero `a` with finite right side.

## Proof route

Duality with Hardy's inequality (Hardy–Littlewood–Pólya, pp. 246–247). Summation by parts
(`ENNReal.tsum_mul_tsum_add`) turns `∑ₙ uₙ Tₙ` into `∑ₘ (∑_{n ≤ m} uₙ) aₘ`, which Hölder's
inequality bounds by `(∑ ((m + 1) aₘ) ^ p) ^ (1 / p)` times the `ℓ^q` norm of the Hardy averages of
`u`, `q = p / (p - 1)`. With `u = T ^ (p - 1)` on a set where the tails are finite, the strict
Hardy inequality `TauCeti.tsum_hardy_lt` for the exponent `q` gives
`S ^ (1 / p) < p C ^ (1 / p)` for `S = ∑ Tₙ ^ p` and `C = ∑ ((n + 1) aₙ) ^ p`. The finite sections
give the non-strict inequality, and the full sum the strict one.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 331, p. 246, and its proof, pp. 246–247.
-/

public section

open Finset
open scoped ENNReal

namespace TauCeti

/-- Pairing `u` with the tails of `a` is at most the `ℓᵖ` norm of `((n + 1) aₙ)` times the
`ℓ^q` norm of the Hardy averages of `u`, for conjugate exponents `p` and `q`. -/
private theorem tsum_mul_tail_le {p q : ℝ} (hpq : p.HolderConjugate q) (u a : ℕ → ℝ≥0∞) :
    ∑' n, u n * ∑' k, a (n + k) ≤ (∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p) ^ (1 / p) *
      (∑' n : ℕ, ((∑ k ∈ range (n + 1), u k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) := by
  rw [ENNReal.tsum_mul_tsum_add]
  refine le_trans (le_of_eq (tsum_congr fun m ↦ ?_)) (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hpq)
  rw [mul_comm (_ + 1) (a m), mul_assoc, ENNReal.mul_div_cancel (by positivity) (by simp),
    mul_comm]

/-- Strict Hardy inequality in norm form for the conjugate exponent `q` of `p`: for `u ≠ 0` with
`∑ₙ uₙ ^ q < ∞`, the Hardy averages satisfy `‖H u‖_q < p ‖u‖_q`. -/
private theorem rpow_tsum_hardy_lt {p q : ℝ} (hpq : p.HolderConjugate q) {u : ℕ → ℝ≥0∞}
    (hu0 : u ≠ 0) (hu : ∑' n, u n ^ q ≠ ⊤) :
    (∑' n : ℕ, ((∑ k ∈ range (n + 1), u k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) <
      ENNReal.ofReal p * (∑' n, u n ^ q) ^ (1 / q) := by
  have hq0 : 0 < 1 / q := hpq.symm.one_div_pos
  have h := tsum_hardy_lt hpq.symm.lt hu0 hu
  rw [← hpq.symm.conjugate_eq] at h
  calc _ < (ENNReal.ofReal (p ^ q) * ∑' n, u n ^ q) ^ (1 / q) := ENNReal.rpow_lt_rpow h hq0
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg
          (Real.rpow_nonneg hpq.nonneg q) hq0.le, one_div,
          Real.rpow_rpow_inv hpq.nonneg hpq.symm.ne_zero]

/-- Absorption: for conjugate exponents `p`, `q`, `S < C ^ (1 / p) (p S ^ (1 / q))` gives
`S < p ^ p C`. -/
private theorem absorb_lt {p q : ℝ} (hpq : p.HolderConjugate q) {S C : ℝ≥0∞}
    (h : S < C ^ (1 / p) * (ENNReal.ofReal p * S ^ (1 / q))) :
    S < ENNReal.ofReal (p ^ p) * C := by
  have hp0 : 0 < p := hpq.pos
  have hS : S ≠ ⊤ := h.ne_top
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [ENNReal.zero_rpow_of_pos hpq.symm.one_div_pos, mul_zero, mul_zero] at h
    exact lt_irrefl 0 h
  -- Cancel `S ^ (1 / q)` from `S = S ^ (1 / p) S ^ (1 / q)`, then raise to the power `p`.
  have hsplit : S ^ (1 / p) * S ^ (1 / q) = S := by
    rw [← ENNReal.rpow_add _ _ hS0 hS, hpq.one_div_add_one_div, one_div_one, ENNReal.rpow_one]
  have h6 : S ^ (1 / p) < C ^ (1 / p) * ENNReal.ofReal p := by
    refine lt_of_mul_lt_mul_right (a := S ^ (1 / q)) ?_ zero_le
    rwa [hsplit, mul_assoc]
  calc S = (S ^ (1 / p)) ^ p := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']
    _ < (C ^ (1 / p) * ENNReal.ofReal p) ^ p := ENNReal.rpow_lt_rpow h6 hp0
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne',
          ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le, mul_comm]

/-- The core of Copson's inequality: the tails `Tₙ = ∑_{k ≥ n} a k` satisfy
`∑_{n ∈ s} Tₙ ^ p < p ^ p ∑ₙ ((n + 1) aₙ) ^ p` when the left side is finite and some `Tₙ` with
`n ∈ s` is nonzero. -/
private theorem copson_core {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞} (s : Set ℕ)
    (hS : ∑' n, s.indicator (fun n ↦ (∑' k, a (n + k)) ^ p) n ≠ ⊤)
    (hT : ∃ n ∈ s, ∑' k, a (n + k) ≠ 0) :
    ∑' n, s.indicator (fun n ↦ (∑' k, a (n + k)) ^ p) n <
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  set q := p / (p - 1)
  set S := ∑' n, s.indicator (fun n ↦ (∑' k, a (n + k)) ^ p) n
  set C := ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p
  -- An infinite right side exceeds the finite left side.
  rcases eq_or_ne C ⊤ with hc | hc
  · rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hp0 p)).ne']
    exact hS.lt_top
  let u := s.indicator (fun n ↦ (∑' k, a (n + k)) ^ (p - 1))
  have hu : ∑' n, u n ^ q = S := tsum_congr fun n ↦ by
    by_cases hn : n ∈ s
    · simp only [u, Set.indicator_of_mem hn, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
    · simp only [u, Set.indicator_of_notMem hn, ENNReal.zero_rpow_of_pos hq0]
  obtain ⟨n, hn, hTn⟩ := hT
  have hSn : (∑' k, a (n + k)) ^ p ≤ S := by
    simpa only [Set.indicator_of_mem hn] using
      le_tsum (s.indicator (fun n ↦ (∑' k, a (n + k)) ^ p)) n
  have hTn' : ∑' k, a (n + k) ≠ ⊤ := fun h ↦ hS (top_le_iff.1
    (by simpa only [h, ENNReal.top_rpow_of_pos hp0] using hSn))
  have hu0 : u ≠ 0 := Function.ne_iff.2 ⟨n, by
    simp [u, Set.indicator_of_mem hn, ENNReal.rpow_eq_zero_iff, hTn, hTn', hpq.sub_one_pos]⟩
  have hC0 : C ≠ 0 := by
    obtain ⟨k, hk⟩ : ∃ k, a (n + k) ≠ 0 := not_forall.1 (mt tsum_eq_zero_iff.2 hTn)
    refine fun h ↦ ?_
    have := tsum_eq_zero_iff.1 h (n + k)
    simp [ENNReal.rpow_eq_zero_iff, hk, hp0, hp0.not_gt] at this
  -- `S ≤ ∑ₙ uₙ Tₙ ≤ C ^ (1 / p) ‖H u‖_q < C ^ (1 / p) p S ^ (1 / q)` by Hölder and strict Hardy.
  have h1 : S ≤ ∑' n, u n * ∑' k, a (n + k) := tsum_le_tsum fun n ↦ by
    by_cases hn : n ∈ s
    · simp only [u, Set.indicator_of_mem hn]
      exact ENNReal.rpow_le_rpow_sub_one_mul le_rfl hp.le
    · simp [u, Set.indicator_of_notMem hn]
  have h4 := rpow_tsum_hardy_lt hpq hu0 (by rw [hu]; exact hS)
  rw [hu] at h4
  have hCp0 : C ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hC0, hp0, hp0.le]
  have hCpt : C ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le hc
  exact absorb_lt hpq ((h1.trans (tsum_mul_tail_le hpq u a)).trans_lt
    (ENNReal.mul_lt_mul_right hCp0 hCpt h4))

/-- **Copson's inequality.** For `p ≥ 1` and every sequence `a` in `ℝ≥0∞`, the tails satisfy
`∑ₙ (∑_{k ≥ n} a k) ^ p ≤ p ^ p ∑ₙ ((n + 1) aₙ) ^ p`, with equality for `p = 1`. -/
theorem tsum_copson_le {p : ℝ} (hp : 1 ≤ p) (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p ≤
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  -- For `p = 1` both sides are equal, by summation by parts with `u = 1`.
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [ENNReal.rpow_one, Real.rpow_one, ENNReal.ofReal_one, one_mul, sum_const,
      card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
      (ENNReal.tsum_mul_tsum_add (fun _ ↦ 1) a).le
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  rcases eq_or_ne (∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p) ⊤ with hc | hc
  · rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hp0 p)).ne']
    exact le_top
  -- The tails are finite: `∑ₖ aₖ ≤ (∑ ((k + 1) aₖ) ^ p) ^ (1 / p) (∑ (k + 1) ^ (-q)) ^ (1 / q)`.
  have hT : ∀ n, ∑' k, a (n + k) ≠ ⊤ := by
    have hz : ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ ^ (p / (p - 1)) ≠ ⊤ := by
      refine ne_of_eq_of_ne (tsum_congr fun k ↦ ?_)
        (tsum_ofReal_mul_natCast_add_one_rpow_lt_top 1 (e := -(p / (p - 1)))
          (by linarith [hpq.symm.lt])).ne
      rw [one_mul, ← ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.rpow_neg,
        ← ENNReal.inv_rpow, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have h0 : ∑' k, a k ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le hc)
        (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hpq.symm.pos).le hz)) ?_
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) (ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hpq)
      rw [mul_comm (_ + 1), mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
    exact fun n ↦ ne_top_of_le_ne_top h0
      (tsum_comp_le_tsum_of_injective (add_right_injective n) a)
  refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
  have hM := sum_eq_tsum_indicator (fun n ↦ (∑' k, a (n + k)) ^ p) (range M)
  by_cases h : ∃ n ∈ (range M : Set ℕ), ∑' k, a (n + k) ≠ 0
  · rw [hM]
    refine (copson_core hp _ ?_ h).le
    rw [← hM]
    exact ENNReal.sum_ne_top.2 fun n _ ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le (hT n)
  · push Not at h
    rw [sum_eq_zero fun n hn ↦ by rw [h n (by simpa using hn), ENNReal.zero_rpow_of_pos hp0]]
    exact zero_le

/-- **Copson's inequality, strict form.** For `p > 1` and a nonzero sequence `a` in `ℝ≥0∞` with
`∑ₙ ((n + 1) aₙ) ^ p < ∞`, `∑ₙ (∑_{k ≥ n} a k) ^ p < p ^ p ∑ₙ ((n + 1) aₙ) ^ p`. -/
theorem tsum_copson_lt {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞}
    (ha : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p ≠ ⊤) (ha0 : a ≠ 0) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p <
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha0
  have hS := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
    (tsum_copson_le hp.le a)
  have hTn : ∑' k, a (n + k) ≠ 0 := fun h ↦ hn (by simpa using tsum_eq_zero_iff.1 h 0)
  simpa only [Set.indicator_univ] using
    copson_core hp Set.univ (by simpa only [Set.indicator_univ] using hS) ⟨n, trivial, hTn⟩

end TauCeti
