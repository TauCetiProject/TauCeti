/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LogSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Cosine sums weighted by the cosecant

On `(0, π)` the cosecant differs from the sum `1 / x + 1 / (π - x)` of its polar parts by at most
`2 / π` (`Real.abs_inv_sin_sub_inv_add_inv_le`). Hence the finite Fourier series
`∑_{b=1}^{q-1} cos (2π b n / q) / sin (π b / q)`, whose value at `n = 0` has order `q log q`, is
bounded below by a constant multiple of `-q`, uniformly in `n`
(`Real.neg_le_sum_cos_mul_inv_sin`): the polar parts reduce it to the harmonic cosine sum
`∑ cos (b x) / b`, which is bounded below by `-log 2` up to a small error.

In Fourier proofs of Pólya–Vinogradov inequalities this one-sided bound controls the squares
`sin² (π b n / q) = (1 - cos (2π b n / q)) / 2`: their sum over `1 ≤ b < q` with the weights
`1 / sin (π b / q)` is at most half the total weight plus `(q / π) (log 2 + 3 / 2)`.
-/

public section

open Finset

namespace Real

/-- On `(0, π)` the cosecant is within `2 / π` of the sum `1 / x + 1 / (π - x)` of its polar
parts at `0` and `π`. -/
theorem abs_inv_sin_sub_inv_add_inv_le {x : ℝ} (hx₀ : 0 < x) (hx : x < π) :
    |(sin x)⁻¹ - (x⁻¹ + (π - x)⁻¹)| ≤ 2 / π := by
  -- By the symmetry `x ↦ π - x` it suffices to treat `x ≤ π / 2`.
  have key {y : ℝ} (hy₀ : 0 < y) (hy : y ≤ π / 2) :
      |(sin y)⁻¹ - (y⁻¹ + (π - y)⁻¹)| ≤ 2 / π := by
    have hsin : 0 < sin y := sin_pos_of_pos_of_lt_pi hy₀ (by linarith [pi_pos])
    have hlow : y⁻¹ ≤ (sin y)⁻¹ := inv_anti₀ hsin (sin_le hy₀.le)
    have hup := inv_sin_le_inv_add hy₀ hy
    have hpole : (π - y)⁻¹ ≤ 2 / π := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hpole₀ : π⁻¹ ≤ (π - y)⁻¹ := inv_anti₀ (by linarith [pi_pos]) (by linarith)
    have hconst : π ^ 2 / 24 ≤ 3 / π := by
      rw [div_le_div_iff₀ (by norm_num) pi_pos]
      have := pi_lt_d2
      calc π ^ 2 * π = π ^ 3 := by ring
        _ ≤ 3.15 ^ 3 := by gcongr
        _ ≤ 3 * 24 := by norm_num
    have h3 : 3 / π = 2 / π + π⁻¹ := by ring
    rw [abs_le]
    constructor <;> linarith
  rcases le_total x (π / 2) with h | h
  · exact key hx₀ h
  · have := key (y := π - x) (by linarith) (by linarith)
    rwa [sin_pi_sub, sub_sub_cancel, add_comm (π - x)⁻¹] at this

/-- Up to `2 / π`, a cosecant with a coefficient in `[-1, 1]` may be replaced by its polar
parts. -/
private theorem mul_polar_sub_le_mul_inv_sin {q b : ℕ} (hb : b ∈ Ico 1 q) {c : ℝ} (hc : |c| ≤ 1) :
    q / π * (c / b + c / (q - b : ℕ)) - 2 / π ≤ c * (sin (π * b / q))⁻¹ := by
  obtain ⟨hb₁, hbq⟩ := mem_Ico.mp hb
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hb₁.trans hbq.le
  have _ : (0 : ℝ) < b := by exact_mod_cast hb₁
  have hbq' : (b : ℝ) < q := by exact_mod_cast hbq
  have _ : (0 : ℝ) < q - b := sub_pos.mpr hbq'
  have hx : π * b / q < π := by
    rw [div_lt_iff₀ hq₀]
    exact mul_lt_mul_of_pos_left hbq' pi_pos
  have h := abs_inv_sin_sub_inv_add_inv_le (x := π * b / q) (by positivity) hx
  have hpole : (π * b / q)⁻¹ + (π - π * b / q)⁻¹ = q / π * (1 / b + 1 / (q - b)) := by
    have : π - π * b / q = π * (q - b) / q := by field_simp
    rw [this]
    field_simp
  have hmul : |c * ((sin (π * b / q))⁻¹ - q / π * (1 / b + 1 / (q - b)))| ≤ 2 / π := by
    rw [abs_mul, ← hpole]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans h
  have hlow := (abs_le.mp hmul).1
  rw [Nat.cast_sub hbq.le]
  calc _ = c * (q / π * (1 / b + 1 / (q - b))) - 2 / π := by ring
    _ ≤ _ := by linarith

/-- The two polar parts have the same cosine sum, by the symmetry `b ↦ q - b`. -/
private theorem sum_cos_div_sub_eq {q : ℕ} (hq₀ : (q : ℝ) ≠ 0) (n : ℤ) :
    ∑ b ∈ Ico 1 q, cos (2 * π * b * n / q) / (q - b : ℕ) =
      ∑ b ∈ Ico 1 q, cos (2 * π * b * n / q) / b := by
  have hmem (b : ℕ) (hb : b ∈ Ico 1 q) : q - b ∈ Ico 1 q := by
    simp only [mem_Ico] at hb ⊢
    omega
  have hinv (b : ℕ) (hb : b ∈ Ico 1 q) : q - (q - b) = b :=
    Nat.sub_sub_self (mem_Ico.mp hb).2.le
  refine sum_nbij' (q - ·) (q - ·) hmem hmem hinv hinv ?_
  intro b hb
  have hbq := (mem_Ico.mp hb).2.le
  congr 1
  have : 2 * π * (q - b : ℕ) * n / q = n * (2 * π) - 2 * π * b * n / q := by
    rw [Nat.cast_sub hbq]
    field_simp
  rw [this, cos_int_mul_two_pi_sub]

/-- For every `q` and every integer `n`, the cosine sum `∑_{b=1}^{q-1} cos (2π b n / q)`
weighted by `1 / sin (π b / q)` is at least `-(2q / π) (log 2 + 3 / 2)`. -/
theorem neg_le_sum_cos_mul_inv_sin {q : ℕ} (n : ℤ) :
    -(2 * q / π * (log 2 + 3 / 2)) ≤
      ∑ b ∈ Ico 1 q, cos (2 * π * b * n / q) * (sin (π * b / q))⁻¹ := by
  rcases le_or_gt q 1 with hq | hq
  · rw [Ico_eq_empty_of_le hq, sum_empty, neg_nonpos]
    have := log_pos one_lt_two
    positivity
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq₁ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  let c (b : ℕ) : ℝ := cos (2 * π * b * n / q)
  have hharm : -log 2 - 1 / 2 ≤ ∑ b ∈ Ico 1 q, c b / b := by
    have h := neg_log_two_sub_one_div_two_mul_lt_sum_Icc_cos_mul_div (2 * π * n / q) (q - 1)
    have hIcc : Icc 1 (q - 1) = Ico 1 q := by
      ext b
      simp only [mem_Icc, mem_Ico]
      omega
    have hsmall : 1 / (2 * ((q - 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [Nat.cast_sub hq.le, Nat.cast_one]
      exact one_div_le_one_div_of_le two_pos (by linarith)
    rw [hIcc] at h
    have hc : ∑ b ∈ Ico 1 q, cos (b * (2 * π * n / q)) / b = ∑ b ∈ Ico 1 q, c b / b :=
      sum_congr rfl fun b _ ↦ by simp only [c]; ring_nf
    linarith
  calc -(2 * q / π * (log 2 + 3 / 2))
      ≤ 2 * q / π * (-log 2 - 1 / 2) - (q - 1 : ℕ) * (2 / π) := by
        rw [Nat.cast_sub hq.le, Nat.cast_one]
        have : 0 < 2 / π := by positivity
        linear_combination this
    _ ≤ 2 * q / π * ∑ b ∈ Ico 1 q, c b / b - (q - 1 : ℕ) * (2 / π) := by gcongr
    _ = ∑ b ∈ Ico 1 q, (q / π * (c b / b + c b / (q - b : ℕ)) - 2 / π) := by
        rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_cos_div_sub_eq hq₀.ne',
          sum_const, Nat.card_Ico,
          nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum fun b hb ↦ mul_polar_sub_le_mul_inv_sin hb (abs_cos_le_one _)

end Real
