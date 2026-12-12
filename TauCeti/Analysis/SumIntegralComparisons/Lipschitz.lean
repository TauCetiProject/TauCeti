/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Riemann sums of Lipschitz functions

For a function `f` that is `K`-Lipschitz on `[a, b]`, the left Riemann sum over the uniform
partition of `[a, b]` into `n` cells differs from `∫_a^b f` by at most `K (b - a)² / n`
(`LipschitzOnWith.norm_smul_sum_sub_integral_le`): on each cell of length `h = (b - a) / n` the
integrand moves by at most `K h` from its value at the left endpoint. The bound is uniform in every
family of functions sharing a Lipschitz constant, which is what turns pointwise Riemann-sum limits
into locally uniform ones, for instance for the normalized Dirichlet kernels
`n⁻¹ ∑_{k<n} e^{2πiku/n} → ∫₀¹ e^{2πitu} dt`.
-/

public section

open MeasureTheory Set Finset
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Riemann sums of a Lipschitz function.** If `f` is `K`-Lipschitz on `[a, b]` and `n ≠ 0`,
the left Riemann sum `h ∑_{k<n} f(a + k h)` with mesh `h = (b - a) / n` is within
`K (b - a)² / n` of `∫_a^b f`. -/
theorem LipschitzOnWith.norm_smul_sum_sub_integral_le {f : ℝ → E} {K : ℝ≥0} {a b : ℝ}
    (hf : LipschitzOnWith K f (Icc a b)) (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    ‖((b - a) / n) • ∑ k ∈ range n, f (a + k * ((b - a) / n)) - ∫ t in a..b, f t‖ ≤
      K * (b - a) ^ 2 / n := by
  set h := (b - a) / n with hh
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hab) hn'.le
  set τ : ℕ → ℝ := fun k ↦ a + k * h with hτ
  have hτn : τ n = b := by
    simp only [hτ, hh]
    field_simp
    ring
  have hτ0 : τ 0 = a := by simp [hτ]
  have hτs (k : ℕ) : τ (k + 1) = τ k + h := by
    simp only [hτ]
    push_cast
    ring
  -- every cell `[τ k, τ (k + 1)]`, `k < n`, lies in `[a, b]`
  have hsub (k : ℕ) (hk : k < n) : Icc (τ k) (τ (k + 1)) ⊆ Icc a b := by
    have h1 : a ≤ τ k := le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hh0)
    have h2 : τ (k + 1) ≤ b := by
      rw [← hτn]
      simp only [hτ]
      gcongr
      exact_mod_cast hk
    exact Icc_subset_Icc h1 h2
  have hle (k : ℕ) : τ k ≤ τ (k + 1) := by rw [hτs]; linarith
  have hint (k : ℕ) (hk : k < n) : IntervalIntegrable f volume (τ k) (τ (k + 1)) :=
    (hf.continuousOn.mono (hsub k hk)).intervalIntegrable_of_Icc (hle k)
  have hI : ∫ t in a..b, f t = ∑ k ∈ range n, ∫ t in τ k..τ (k + 1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hτ0, hτn]
  rw [hI, smul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _k ∈ range n, K * h * h := by
      refine norm_sum_le_of_le _ fun k hk ↦ ?_
      have hk := mem_range.1 hk
      have hconst : h • f (a + k * h) = ∫ _t in τ k..τ (k + 1), f (τ k) := by
        rw [intervalIntegral.integral_const, hτs, add_sub_cancel_left]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := K * h)
        (f := fun t ↦ f (τ k) - f t) (a := τ k) (b := τ (k + 1)) fun t ht ↦ by
          rw [uIoc_of_le (hle k)] at ht
          refine hf.norm_sub_le_of_le (hsub k hk ⟨le_rfl, hle k⟩)
            (hsub k hk (Ioc_subset_Icc_self ht)) ?_
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2, hτs k]
      refine hb.trans_eq ?_
      rw [hτs, add_sub_cancel_left, abs_of_nonneg hh0]
    _ = K * (b - a) ^ 2 / n := by
      rw [sum_const, card_range, nsmul_eq_mul, hh]
      field_simp
