/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Inequalities.Hardy.Basic
import TauCeti.Analysis.MeanInequalities

/-!
# Hilbert's inequality with two exponents

For `p, q > 1` with `1 / p + 1 / q ≥ 1` and `λ = 2 - 1 / p - 1 / q ∈ (0, 1]`, there is a finite
constant `K` with
`∑ₘ ∑ₙ aₘ bₙ / (m + n + 2) ^ λ ≤ K (∑ₘ aₘ ^ p) ^ (1 / p) (∑ₙ bₙ ^ q) ^ (1 / q)`
for all sequences `a`, `b` in `ℝ≥0∞`. The indices start at `0`, so `m + n + 2` is the sum
`(m + 1) + (n + 1)` of the indices from `1` of the source.

## Main results

* `TauCeti.hilbert_two_exponents`: Hilbert's inequality with two exponents.

## Proof route

Hardy–Littlewood–Pólya, pp. 253–254. Split the double sum at the diagonal; the part with
`m ≤ n` is the part with `n ≤ m` for `(b, a, q, p)`. On the part with `n ≤ m`,
`(m + n + 2) ^ (-λ) ≤ (m + 1) ^ (-λ)`, so the inner sum is at most `aₘ cₘ` with
`cₘ = Bₘ / (m + 1) ^ λ` and `Bₘ = b₀ + ⋯ + bₘ`. Hölder's inequality with `p` and its conjugate
`p' = p / (p - 1)` reduces the bound to `∑ₘ cₘ ^ p' ≤ C B ^ (p' / q)`, `B = ∑ₙ bₙ ^ q`. The
hypothesis `1 / p + 1 / q ≥ 1` is `p' ≥ q`, so the power mean inequality
`Bₘ ^ q ≤ (m + 1) ^ (q - 1) B` gives `cₘ ^ p' ≤ (Bₘ / (m + 1)) ^ q B ^ ((p' - q) / q)`, the powers
of `m + 1` cancelling, and Hardy's inequality `TauCeti.tsum_hardy_le` for the exponent `q`
bounds `∑ₘ (Bₘ / (m + 1)) ^ q` by `(q / (q - 1)) ^ q B`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 339, pp. 253–254.
-/

public section

open Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- The bound on the `p'`-th power of `cₘ = Bₘ / (m + 1) ^ λ`, `Bₘ = b₀ + ⋯ + bₘ`: the power mean
inequality `Bₘ ^ q ≤ (m + 1) ^ (q - 1) ∑ₙ bₙ ^ q` and `p' ≥ q` cancel the powers of `m + 1`. -/
private theorem sum_range_mul_inv_rpow_rpow_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 ≤ p⁻¹ + q⁻¹) (b : ℕ → ℝ≥0∞) (m : ℕ) :
    ((∑ n ∈ range (m + 1), b n) * (((m : ℝ≥0∞) + 1) ^ (2 - p⁻¹ - q⁻¹))⁻¹) ^ (p / (p - 1)) ≤
      ((∑ n ∈ range (m + 1), b n) / ((m : ℝ≥0∞) + 1)) ^ q *
        (∑' n, b n ^ q) ^ ((p / (p - 1) - q) / q) := by
  set P := p / (p - 1)
  set l := 2 - p⁻¹ - q⁻¹
  set S := ∑' n, b n ^ q
  set B := ∑ n ∈ range (m + 1), b n
  set t : ℝ≥0∞ := (m : ℝ≥0∞) + 1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hP : p.HolderConjugate P := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hPq : q ≤ P :=
    (inv_le_inv₀ hP.symm.pos hq0).1 (by linarith [hP.inv_add_inv_eq_one])
  have hr : 0 ≤ (P - q) / q := div_nonneg (sub_nonneg.2 hPq) hq0.le
  have ht0 : t ≠ 0 := by simp [t]
  have htt : t ≠ ⊤ := by simp [t]
  have hBq : B ^ q ≤ t ^ (q - 1) * S := by
    have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (range (m + 1)) b hq.le
    rw [card_range, Nat.cast_add_one] at h
    exact h.trans (mul_le_mul_right (sum_le_tsum _) _)
  have hexp : (q - 1) * ((P - q) / q) + -(l * P) = -q := by
    simp only [P, l]
    field_simp
    ring
  calc (B * (t ^ l)⁻¹) ^ P = B ^ q * (B ^ q) ^ ((P - q) / q) * t ^ (-(l * P)) := by
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne', ← ENNReal.rpow_add_of_nonneg _ _
          hq0.le (sub_nonneg.2 hPq), add_sub_cancel, ENNReal.mul_rpow_of_nonneg _ _
          hP.symm.pos.le, ENNReal.inv_rpow, ← ENNReal.rpow_mul, ← ENNReal.rpow_neg]
    _ ≤ B ^ q * (t ^ (q - 1) * S) ^ ((P - q) / q) * t ^ (-(l * P)) := by gcongr
    _ = B ^ q * (t ^ ((q - 1) * ((P - q) / q)) * t ^ (-(l * P))) * S ^ ((P - q) / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul]
        ring
    _ = (B / t) ^ q * S ^ ((P - q) / q) := by
        rw [← ENNReal.rpow_add _ _ ht0 htt, hexp, ENNReal.rpow_neg, ← div_eq_mul_inv,
          ENNReal.div_rpow_of_nonneg _ _ hq0.le]

/-- The part `n ≤ m` of Hilbert's double sum with two exponents. -/
private theorem tsum_sum_range_div_rpow_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 ≤ p⁻¹ + q⁻¹) (a b : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑ n ∈ range (m + 1), a m * b n / ((m : ℝ≥0∞) + n + 2) ^ (2 - p⁻¹ - q⁻¹) ≤
      ENNReal.ofReal ((q / (q - 1)) ^ q) ^ (p / (p - 1))⁻¹ * (∑' m, a m ^ p) ^ p⁻¹ *
        (∑' n, b n ^ q) ^ q⁻¹ := by
  set P := p / (p - 1)
  set l := 2 - p⁻¹ - q⁻¹
  set S := ∑' n, b n ^ q
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hP : p.HolderConjugate P := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hPq : q ≤ P :=
    (inv_le_inv₀ hP.symm.pos hq0).1 (by linarith [hP.inv_add_inv_eq_one])
  have hl : 0 ≤ l := by linarith [inv_lt_one_of_one_lt₀ hp, inv_lt_one_of_one_lt₀ hq]
  -- `cₘ = Bₘ / (m + 1) ^ λ` with `Bₘ = b₀ + ⋯ + bₘ`.
  set c : ℕ → ℝ≥0∞ := fun m ↦ (∑ n ∈ range (m + 1), b n) * (((m : ℝ≥0∞) + 1) ^ l)⁻¹
  have h1 (m : ℕ) : ∑ n ∈ range (m + 1), a m * b n / ((m : ℝ≥0∞) + n + 2) ^ l ≤ a m * c m := by
    simp only [c, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun n _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_right (mul_le_mul_right ?_ _) _
    refine ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow ?_ hl)
    rw [add_assoc]
    gcongr
    exact le_add_left one_le_two
  -- Hardy's inequality for the exponent `q`.
  have hS : S * S ^ ((P - q) / q) = S ^ (P / q) := by
    calc S * S ^ ((P - q) / q) = S ^ (1 : ℝ) * S ^ ((P - q) / q) := by rw [ENNReal.rpow_one]
      _ = S ^ (P / q) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (div_nonneg (sub_nonneg.2 hPq) hq0.le)]
          congr 1
          field_simp
          ring
  have h4 : (∑' m, c m ^ P) ^ (1 / P) ≤ ENNReal.ofReal ((q / (q - 1)) ^ q) ^ P⁻¹ * S ^ q⁻¹ := by
    have h := (tsum_le_tsum (sum_range_mul_inv_rpow_rpow_le hp hq hpq b)).trans_eq
      ENNReal.tsum_mul_right
    refine (ENNReal.rpow_le_rpow (h.trans (mul_le_mul_left (tsum_hardy_le hq b) _))
      (one_div_nonneg.2 hP.symm.pos.le)).trans_eq ?_
    rw [mul_assoc, hS, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hP.symm.pos.le),
      ← ENNReal.rpow_mul, one_div]
    congr 2
    field_simp [hP.symm.pos.ne']
  calc _ ≤ ∑' m, a m * c m := tsum_le_tsum h1
    _ ≤ (∑' m, a m ^ p) ^ (1 / p) * (∑' m, c m ^ P) ^ (1 / P) :=
        ENNReal.inner_le_Lp_mul_Lq_tsum a c hP
    _ ≤ (∑' m, a m ^ p) ^ (1 / p) * (ENNReal.ofReal ((q / (q - 1)) ^ q) ^ P⁻¹ * S ^ q⁻¹) := by
        gcongr
    _ = _ := by
        rw [one_div]
        ring

/-- **Hilbert's inequality with two exponents.** For `p, q > 1` with `1 / p + 1 / q ≥ 1` there
is a finite constant `K` with
`∑ₘ ∑ₙ aₘ bₙ / (m + n + 2) ^ (2 - 1 / p - 1 / q) ≤ K (∑ₘ aₘ ^ p) ^ (1 / p) (∑ₙ bₙ ^ q) ^ (1 / q)`
for all sequences `a`, `b` in `ℝ≥0∞`. -/
theorem hilbert_two_exponents {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 ≤ p⁻¹ + q⁻¹) :
    ∃ K : ℝ≥0, ∀ a b : ℕ → ℝ≥0∞,
      ∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ≥0∞) + n + 2) ^ (2 - p⁻¹ - q⁻¹) ≤
        K * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  set C₁ := ENNReal.ofReal ((q / (q - 1)) ^ q) ^ (p / (p - 1))⁻¹
  set C₂ := ENNReal.ofReal ((p / (p - 1)) ^ p) ^ (q / (q - 1))⁻¹
  have hC : C₁ + C₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 (div_nonneg (by linarith) (by linarith))) ENNReal.ofReal_ne_top,
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 (div_nonneg (by linarith) (by linarith)))
      ENNReal.ofReal_ne_top⟩
  refine ⟨(C₁ + C₂).toNNReal, fun a b ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  set f : ℕ → ℕ → ℝ≥0∞ := fun m n ↦ a m * b n / ((m : ℝ≥0∞) + n + 2) ^ (2 - p⁻¹ - q⁻¹)
  -- Split the double sum at the diagonal.
  have hite (g : ℕ → ℝ≥0∞) (m : ℕ) :
      ∑' n, (if n ≤ m then g n else 0) = ∑ n ∈ range (m + 1), g n := by
    rw [tsum_eq_sum (s := range (m + 1)) fun n hn ↦ by
      rw [mem_range] at hn
      have hnm : ¬n ≤ m := by omega
      simp [hnm]]
    exact sum_congr rfl fun n hn ↦ by
      rw [mem_range] at hn
      have hnm : n ≤ m := by omega
      simp [hnm]
  have hsplit (m n : ℕ) : f m n ≤ (if n ≤ m then f m n else 0) + (if m ≤ n then f m n else 0) := by
    split_ifs <;> first | omega | simp
  have h₁ := tsum_sum_range_div_rpow_le hp hq hpq a b
  have h₂ := tsum_sum_range_div_rpow_le hq hp (by linarith) b a
  have hf (m n : ℕ) : b n * a m / ((n : ℝ≥0∞) + m + 2) ^ (2 - q⁻¹ - p⁻¹) = f m n := by
    rw [mul_comm, add_comm (n : ℝ≥0∞), sub_right_comm]
  simp only [hf] at h₂
  calc ∑' m, ∑' n, f m n
      ≤ ∑' m, ∑' n, ((if n ≤ m then f m n else 0) + (if m ≤ n then f m n else 0)) :=
        tsum_le_tsum fun m ↦ tsum_le_tsum fun n ↦ hsplit m n
    _ = ∑' m, ∑ n ∈ range (m + 1), f m n + ∑' n, ∑ m ∈ range (n + 1), f m n := by
        simp only [tsum_add, hite]
        rw [tsum_comm (f := fun m n ↦ if m ≤ n then f m n else 0)]
        simp only [hite]
    _ ≤ C₁ * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ +
          C₂ * (∑' n, b n ^ q) ^ q⁻¹ * (∑' m, a m ^ p) ^ p⁻¹ := add_le_add h₁ h₂
    _ = (C₁ + C₂) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by ring

end TauCeti
