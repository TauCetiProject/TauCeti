/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Corrected first Riesz sums and clipped weights

A first Riesz sum with ramp `max (y / n - 1) 0` is the difference of a truncated
linear sum and the sum with clipped weights `min 1 (y / n)`. A correction linear
in `y` goes into the coefficient of the truncated linear sum. The truncation can
be fixed even while the scale `y` varies
(`TauCeti.rieszSum_add_mul_eq_sub_sum_min`).

Consequently, on a window `[Y, Y^K]` a bound `y^(1/2+τ)/2` for the clipped sum transfers to a
bound `y^(1/2+τ)` for the corrected Riesz sum, for any truncation index `N ≥ ⌊y⌋₊` whose
truncation error is at most `C (Y^K)^(-1+d) ℓ^2` with `|ℓ| ≤ Y^b`, provided
`2b + Kd < 1/2 + τ`. The threshold on `Y` depends only on the exponents and `C`
(`TauCeti.eventually_norm_rieszSum_add_mul_le_of_sum_min`).

The decomposition into a clipped sum and a truncated linear sum, and its use with a single
truncation across the window, follow the twist-selection argument in L. Alpöge's
formalization of Dirichlet GRH (<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open Filter Finset Real

namespace TauCeti

/-- The first Riesz sum with linear correction `y * c` is the negative of the
clipped sum plus `y` times the discrepancy between `-c` and the truncated sum of `a(n)/n`. -/
theorem rieszSum_add_mul_eq_sub_sum_min (a : ℕ → ℂ) (c : ℂ) {y : ℝ} {N : ℕ} (hyN : ⌊y⌋₊ ≤ N) :
    rieszSum a y + (y : ℂ) * c = (y : ℂ) * (c + ∑ n ∈ Icc 1 N, a n / n) -
      ∑ n ∈ Icc 1 N, a n * (min 1 (y / n) : ℝ) := by
  have hsum : rieszSum a y = (y : ℂ) * (∑ n ∈ Icc 1 N, a n / n) -
      ∑ n ∈ Icc 1 N, a n * (min 1 (y / n) : ℝ) := by
    rw [rieszSum_eq_sum_max_of_floor_le a hyN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h : max (y / (n : ℝ) - 1) 0 = y / (n : ℝ) - min 1 (y / (n : ℝ)) := by
      rw [← max_sub_sub_left, sub_self]
    rw [h, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [hsum, mul_add]
  abel

/-- Let `2b + Kd < 1/2 + τ` with `0 ≤ 1/2 + τ`. For all large `Y`, uniformly in the coefficients
`a`, the correction `c`, the truncation index `N`, the scale `y ∈ [Y, Y^K]` with `⌊y⌋₊ ≤ N` and
the parameter `ℓ` with `|ℓ| ≤ Y^b`: if `‖c + ∑_{n ≤ N} a(n)/n‖ ≤ C (Y^K)^(-1+d) ℓ^2` and the
clipped sum `∑_{n ≤ N} a(n) min(1, y/n)` has norm at most `y^(1/2+τ)/2`, then the corrected
Riesz sum `rieszSum a y + y c` has norm at most `y^(1/2+τ)`. -/
theorem eventually_norm_rieszSum_add_mul_le_of_sum_min {C K b d τ : ℝ}
    (hgap : 2 * b + K * d < 1 / 2 + τ) (hτ : 0 ≤ 1 / 2 + τ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (a : ℕ → ℂ) (c : ℂ) {N : ℕ} {y ℓ : ℝ}, Y ≤ y → y ≤ Y ^ K →
      ⌊y⌋₊ ≤ N → |ℓ| ≤ Y ^ b →
      ‖c + ∑ n ∈ Icc 1 N, a n / n‖ ≤ C * (Y ^ K) ^ (-1 + d) * ℓ ^ 2 →
      ‖∑ n ∈ Icc 1 N, a n * (min 1 (y / n) : ℝ)‖ ≤ y ^ (1 / 2 + τ) / 2 →
      ‖rieszSum a y + (y : ℂ) * c‖ ≤ y ^ (1 / 2 + τ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_const_mul_rpow_le_rpow (a := K * d + 2 * b) (b := 1 / 2 + τ) (by linarith)
      (2 * max C 0)] with Y hY₀ hlarge
  intro a c N y ℓ hy hX hN hℓ htail hsum
  have hy₀ : 0 ≤ y := hY₀.le.trans hy
  have hX₀ : 0 < Y ^ K := rpow_pos_of_pos hY₀ _
  have hC : C * (Y ^ K) ^ (-1 + d) * ℓ ^ 2 ≤ max C 0 * (Y ^ K) ^ (-1 + d) * ℓ ^ 2 := by
    gcongr
    exact le_max_left ..
  have hxpower : Y ^ K * (Y ^ K) ^ (-1 + d) = Y ^ (K * d) := by
    rw [mul_comm, ← rpow_add_one hX₀.ne', neg_add_cancel_comm, ← rpow_mul hY₀.le]
  have hpower : (Y ^ b) ^ 2 = Y ^ (2 * b) := by
    rw [← rpow_mul_natCast hY₀.le, Nat.cast_ofNat, mul_comm]
  have hbound : max C 0 * Y ^ (K * d + 2 * b) ≤ Y ^ (1 / 2 + τ) / 2 := by
    linarith
  rw [rieszSum_add_mul_eq_sub_sum_min _ _ hN]
  have hadd : y ^ (1 / 2 + τ) / 2 + y ^ (1 / 2 + τ) / 2 = y ^ (1 / 2 + τ) := by ring
  refine (norm_sub_le _ _).trans ((add_le_add ?_ hsum).trans hadd.le)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy₀]
  calc
    _ ≤ Y ^ K * (max C 0 * (Y ^ K) ^ (-1 + d) * ℓ ^ 2) :=
      mul_le_mul hX (htail.trans hC) (norm_nonneg _) hX₀.le
    _ = max C 0 * (Y ^ K * (Y ^ K) ^ (-1 + d)) * ℓ ^ 2 := by ring
    _ = max C 0 * Y ^ (K * d) * ℓ ^ 2 := by rw [hxpower]
    _ ≤ max C 0 * Y ^ (K * d) * (Y ^ b) ^ 2 := by
      rw [← sq_abs ℓ]
      gcongr
    _ = max C 0 * Y ^ (K * d + 2 * b) := by rw [hpower, mul_assoc, ← rpow_add hY₀]
    _ ≤ Y ^ (1 / 2 + τ) / 2 := hbound
    _ ≤ y ^ (1 / 2 + τ) / 2 := by gcongr

end TauCeti
