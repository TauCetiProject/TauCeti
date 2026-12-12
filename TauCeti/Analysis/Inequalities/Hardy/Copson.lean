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
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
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
(`ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul`) turns `∑ₙ uₙ Tₙ` into
`∑ₘ (∑_{n ≤ m} uₙ) aₘ`, which Hölder's inequality bounds by `(∑ ((m + 1) aₘ) ^ p) ^ (1 / p)` times
the `ℓ^q` norm of the Hardy averages of `u`, `q = p / (p - 1)`; Hardy's inequality
`TauCeti.tsum_hardy_lt` for the exponent `q` bounds that norm by `p ‖u‖_q`. The `ℓ^p` duality
`ENNReal.rpow_tsum_le_of_forall_tsum_mul_le` then gives the non-strict inequality. For the strict
one, take `u = T ^ (p - 1)`: with `S = ∑ Tₙ ^ p` and `C = ∑ ((n + 1) aₙ) ^ p`, the strict Hardy
inequality gives `S < p C ^ (1 / p) S ^ (1 - 1 / p)`, and the factor `S ^ (1 - 1 / p)` is absorbed
(`ENNReal.lt_rpow_mul_of_lt_mul_rpow_mul_rpow`).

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
  rw [ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul]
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

/-- **Copson's inequality.** For `p ≥ 1` and every sequence `a` in `ℝ≥0∞`, the tails satisfy
`∑ₙ (∑_{k ≥ n} a k) ^ p ≤ p ^ p ∑ₙ ((n + 1) aₙ) ^ p`, with equality for `p = 1`. -/
theorem tsum_copson_le {p : ℝ} (hp : 1 ≤ p) (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p ≤
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  -- For `p = 1` both sides are equal, by summation by parts with `u = 1`.
  rcases hp.eq_or_lt with rfl | hp
  · simpa only [ENNReal.rpow_one, Real.rpow_one, ENNReal.ofReal_one, one_mul, sum_const,
      card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] using
      (ENNReal.tsum_mul_tsum_add_eq_tsum_sum_range_mul (fun _ ↦ 1) a).le
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  set q := p / (p - 1)
  set C := ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p
  -- By duality, it suffices to pair the tails with every `g` in `ℓ^q`.
  have h : (∑' n, (∑' k, a (n + k)) ^ p) ^ p⁻¹ ≤ ENNReal.ofReal p * C ^ p⁻¹ := by
    refine ENNReal.rpow_tsum_le_of_forall_tsum_mul_le hpq fun g hg ↦ ?_
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    calc ∑' n, (∑' k, a (n + k)) * g n = ∑' n, g n * ∑' k, a (n + k) :=
          tsum_congr fun n ↦ mul_comm _ _
      _ ≤ C ^ (1 / p) *
            (∑' n : ℕ, ((∑ k ∈ range (n + 1), g k) / ((n : ℝ≥0∞) + 1)) ^ q) ^ (1 / q) :=
          tsum_mul_tail_le hpq g a
      _ ≤ C ^ (1 / p) * (ENNReal.ofReal p * (∑' n, g n ^ q) ^ (1 / q)) := by
          gcongr
          exact (rpow_tsum_hardy_lt hpq hg0 hg).le
      _ = _ := by rw [one_div, one_div, ← mul_assoc, mul_comm (C ^ p⁻¹)]
  rwa [ENNReal.rpow_inv_le_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le] at h

/-- **Copson's inequality, strict form.** For `p > 1` and a nonzero sequence `a` in `ℝ≥0∞` with
`∑ₙ ((n + 1) aₙ) ^ p < ∞`, `∑ₙ (∑_{k ≥ n} a k) ^ p < p ^ p ∑ₙ ((n + 1) aₙ) ^ p`. -/
theorem tsum_copson_lt {p : ℝ} (hp : 1 < p) {a : ℕ → ℝ≥0∞}
    (ha : ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p ≠ ⊤) (ha0 : a ≠ 0) :
    ∑' n : ℕ, (∑' k, a (n + k)) ^ p <
      ENNReal.ofReal (p ^ p) * ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < p / (p - 1) := hpq.symm.pos
  set q := p / (p - 1)
  set S := ∑' n : ℕ, (∑' k, a (n + k)) ^ p
  set C := ∑' n : ℕ, (((n : ℝ≥0∞) + 1) * a n) ^ p
  have hS : S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha) (tsum_copson_le hp.le a)
  obtain ⟨n, hn⟩ := Function.ne_iff.1 ha0
  have hTn : ∑' k, a (n + k) ≠ 0 := fun h ↦ hn (by simpa using tsum_eq_zero_iff.1 h 0)
  let u := fun n ↦ (∑' k, a (n + k)) ^ (p - 1)
  have hu : ∑' n, u n ^ q = S := tsum_congr fun n ↦ by
    simp only [u, ← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  have hTn' : ∑' k, a (n + k) ≠ ⊤ := fun h ↦ hS (top_le_iff.1
    (by simpa only [h, ENNReal.top_rpow_of_pos hp0] using
      le_tsum (fun n ↦ (∑' k, a (n + k)) ^ p) n))
  have hu0 : u ≠ 0 := Function.ne_iff.2 ⟨n, by
    simp [u, ENNReal.rpow_eq_zero_iff, hTn, hTn', hpq.sub_one_pos]⟩
  have hC0 : C ≠ 0 := by
    refine fun h ↦ ?_
    have := tsum_eq_zero_iff.1 h n
    exact hn (by simpa [ENNReal.rpow_eq_zero_iff, hp0, hp0.not_gt] using this)
  -- `S ≤ ∑ₙ uₙ Tₙ ≤ C ^ (1 / p) ‖H u‖_q < C ^ (1 / p) p S ^ (1 / q)` by Hölder and strict Hardy.
  have h1 : S ≤ ∑' n, u n * ∑' k, a (n + k) := tsum_le_tsum fun n ↦
    ENNReal.rpow_le_rpow_sub_one_mul le_rfl hp.le
  have h4 := rpow_tsum_hardy_lt hpq hu0 (by rw [hu]; exact hS)
  rw [hu] at h4
  have hCp0 : C ^ (1 / p) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hC0, hp0, hp0.le]
  have hCpt : C ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le ha
  have h5 := (h1.trans (tsum_mul_tail_le hpq u a)).trans_lt (ENNReal.mul_lt_mul_right hCp0 hCpt h4)
  -- Absorb the factor `S ^ (1 / q) = S ^ (1 - 1 / p)`.
  rw [one_div, one_div, ← hpq.one_sub_inv, mul_left_comm] at h5
  simpa only [ENNReal.ofReal_rpow_of_nonneg hp0.le hp0.le] using
    ENNReal.lt_rpow_mul_of_lt_mul_rpow_mul_rpow hp0 h5

end TauCeti
