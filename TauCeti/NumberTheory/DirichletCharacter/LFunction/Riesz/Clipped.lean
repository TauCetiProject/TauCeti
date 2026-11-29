/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.Remainder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Clipped

/-!
# Passing from clipped prime sums to Dirichlet Riesz remainders

A bound for a clipped von Mangoldt sum on `[Y, Y^K]` transfers to the Riesz
remainder on the same window. Use just one truncation of `−L′/L` at `1`, evaluated
at a cutoff at least `Y^K`, so that the correction at every point of the window
is controlled by the error at the long end. The cutoff comparison follows the
twist-selection argument in L. Alpöge's [formalization of Dirichlet GRH][alpo].

[alpo]: https://github.com/leanprover-community/riemann-hypothesis
-/

public section

open Filter Finset Real TauCeti
open scoped ArithmeticFunction.vonMangoldt

namespace DirichletCharacter

/-- Uniform passage from the clipped prime-sum estimate to the Riesz estimate on
`[Y, Y^K]`. The truncation error at height `Q` is at most
`C (Y^K)^(-1+d) (log Q)^2`, where `|log Q| ≤ Y^b`. The exponent gap `2b + Kd < 1/2 + τ`
lets this error use the other half of the budget, with a threshold independent of the
character, the truncation index, and `Q`. For a nonprincipal character the conclusion
bounds its first Riesz remainder. -/
theorem eventually_norm_rieszSum_add_mul_logDeriv_le_of_sum_min {C K b d τ : ℝ}
    (hgap : 2 * b + K * d < 1 / 2 + τ) (hτ : 0 ≤ 1 / 2 + τ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {N : ℕ} {y Q : ℝ}, Y ≤ y → y ≤ Y ^ K → ⌊y⌋₊ ≤ N → |log Q| ≤ Y ^ b →
      ‖logDeriv χ.LFunction 1 + ∑ n ∈ Icc 1 N, χ n * Λ n / (n : ℂ)‖ ≤
        C * (Y ^ K) ^ (-1 + d) * log Q ^ 2 →
      ‖∑ n ∈ Icc 1 N, χ n * Λ n * (min 1 (y / n) : ℝ)‖ ≤ y ^ (1 / 2 + τ) / 2 →
      ‖rieszSum (fun n ↦ χ n * Λ n) y + (y : ℂ) * logDeriv χ.LFunction 1‖ ≤
        y ^ (1 / 2 + τ) := by
  have ht : Tendsto (fun Y : ℝ ↦ Y ^ (1 / 2 + τ - (K * d + 2 * b))) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_atTop.1 ht) (2 * max C 0)]
    with Y hY₀ hlarge
  intro q _ χ N y Q hy hX hN hQ htail hsum
  have hy₀ : 0 ≤ y := hY₀.le.trans hy
  have hX₀ : 0 < Y ^ K := rpow_pos_of_pos hY₀ _
  have hC : C * (Y ^ K) ^ (-1 + d) * log Q ^ 2 ≤
      max C 0 * (Y ^ K) ^ (-1 + d) * log Q ^ 2 := by
    gcongr
    exact le_max_left ..
  have hxpower : Y ^ K * (Y ^ K) ^ (-1 + d) = Y ^ (K * d) := by
    rw [mul_comm, ← rpow_add_one hX₀.ne', neg_add_cancel_comm, ← rpow_mul hY₀.le]
  have hpower : (Y ^ b) ^ 2 = Y ^ (2 * b) := by
    rw [← rpow_natCast, ← rpow_mul hY₀.le]
    congr 1
    push_cast
    ring
  have hbound : max C 0 * Y ^ (K * d + 2 * b) ≤ Y ^ (1 / 2 + τ) / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm _ (2 : ℝ), ← mul_assoc]
    calc
      _ ≤ Y ^ (1 / 2 + τ - (K * d + 2 * b)) * Y ^ (K * d + 2 * b) := by gcongr
      _ = _ := by rw [← rpow_add hY₀]; congr 1; ring
  rw [rieszSum_add_mul_eq_sub_sum_min _ _ hN]
  have hadd : y ^ (1 / 2 + τ) / 2 + y ^ (1 / 2 + τ) / 2 = y ^ (1 / 2 + τ) := by ring
  refine (norm_sub_le _ _).trans ((add_le_add ?_ hsum).trans hadd.le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy₀]
  calc
    _ ≤ Y ^ K * (max C 0 * (Y ^ K) ^ (-1 + d) * log Q ^ 2) :=
      mul_le_mul hX (htail.trans hC) (norm_nonneg _) hX₀.le
    _ = max C 0 * (Y ^ K * (Y ^ K) ^ (-1 + d)) * log Q ^ 2 := by ring
    _ = max C 0 * Y ^ (K * d) * log Q ^ 2 := by rw [hxpower]
    _ ≤ max C 0 * Y ^ (K * d) * (Y ^ b) ^ 2 := by
      rw [← sq_abs (log Q)]
      gcongr
    _ = max C 0 * Y ^ (K * d + 2 * b) := by rw [hpower, mul_assoc, ← rpow_add hY₀]
    _ ≤ Y ^ (1 / 2 + τ) / 2 := hbound
    _ ≤ y ^ (1 / 2 + τ) / 2 := by gcongr

end DirichletCharacter
