/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Matrix.CharPowerSeries.QPochhammer
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Diagonal

/-!
# The Fredholm coefficients of `diag (p ^ i)` on `C₀(ℕ, ℚ_p)`

For a prime `p`, let `u = diag (1, p, p ^ 2, …)` act on `C₀(ℕ, ℚ_p)`. Its Fredholm series
`det (1 - T u) = ∏ i, (1 - p ^ i T)` has coefficients

`cₙ = (-1) ^ n p ^ (n (n - 1) / 2) / ∏ j ∈ [1, n], (1 - p ^ j)`,

by the q-binomial identity for the sums `∑_{i₁ < ⋯ < iₙ} p ^ (i₁ + ⋯ + iₙ)` of its principal
minors. The factors `1 - p ^ j` are `p`-adic units, so `v_p (cₙ) = n (n - 1) / 2`, the valuation
of the dominant principal minor `p ^ (0 + 1 + ⋯ + (n - 1))`. Nevertheless `cₙ` is not
`(-1) ^ n p ^ (n (n - 1) / 2)` for `n ≥ 1`: a series keeping only the dominant minor of each size
would have the right Newton polygon but the wrong coefficients. These are instances of
`Matrix.charPowerSeries_diagonal_pow`, `Matrix.norm_charCoeff_diagonal_pow` and
`Matrix.charCoeff_diagonal_pow_ne_neg_one_pow_mul_pow`.

## Main results

* `TauCeti.DiagonalCoefficientsExample.charPowerSeries_diagonalCLM`: the Fredholm series of `u` is
  the q-Pochhammer series `TauCeti.qPochhammerSeries p`.
* `TauCeti.DiagonalCoefficientsExample.charCoeff_diagonalCLM`: the explicit coefficients.
* `TauCeti.DiagonalCoefficientsExample.valuation_charCoeff_diagonalCLM`: `v_p (cₙ) = n (n - 1) / 2`.
* `TauCeti.DiagonalCoefficientsExample.charCoeff_diagonalCLM_ne`: `cₙ` is not its numerator for
  `n ≥ 1`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §5.
-/

public section

open ContinuousLinearMap ZeroAtInftyContinuousMap
open scoped BoundedContinuousFunction

namespace TauCeti.DiagonalCoefficientsExample

variable {p : ℕ} [Fact p.Prime] {d : ℕ →ᵇ ℚ_[p]}

/-- The matrix of a diagonal operator with entries `p ^ i`. -/
private theorem matrixCoeff_eq (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) :
    (diagonalCLM d).matrixCoeff = Matrix.diagonal fun i ↦ (p : ℚ_[p]) ^ i := by
  rw [matrixCoeff_diagonalCLM]
  exact congrArg Matrix.diagonal (funext hd)

/-- **The Fredholm series of `diag (p ^ i)`.** On `C₀(ℕ, ℚ_p)`, the diagonal operator with entries
`p ^ i` has Fredholm series the q-Pochhammer series
`∑ n, (-1) ^ n p ^ (n (n - 1) / 2) T ^ n / (p; p)ₙ = ∏ i, (1 - p ^ i T)`. -/
theorem charPowerSeries_diagonalCLM (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) :
    (diagonalCLM d).matrixCoeff.charPowerSeries = qPochhammerSeries (p : ℚ_[p]) := by
  rw [matrixCoeff_eq hd]
  exact Matrix.charPowerSeries_diagonal_pow Padic.norm_p_lt_one

/-- **The Fredholm coefficients of `diag (p ^ i)`.** The `n`-th coefficient of the Fredholm series
of `diag (p ^ i)` on `C₀(ℕ, ℚ_p)` is `(-1) ^ n p ^ (n (n - 1) / 2) / ∏ j < n, (1 - p ^ (j + 1))`. -/
theorem charCoeff_diagonalCLM (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) (n : ℕ) :
    (diagonalCLM d).matrixCoeff.charCoeff n =
      (-1) ^ n * (p : ℚ_[p]) ^ (n * (n - 1) / 2) /
        ∏ j ∈ Finset.range n, (1 - (p : ℚ_[p]) ^ (j + 1)) := by
  rw [matrixCoeff_eq hd]
  exact Matrix.charCoeff_diagonal_pow_eq_div Padic.norm_p_lt_one n

/-- The first coefficient of the Fredholm series of `diag (p ^ i)` is `-1 / (1 - p)`, minus the
trace `∑ i, p ^ i`. -/
example (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) :
    (diagonalCLM d).matrixCoeff.charCoeff 1 = -1 / (1 - (p : ℚ_[p])) := by
  rw [charCoeff_diagonalCLM hd]
  norm_num

/-- The second coefficient of the Fredholm series of `diag (p ^ i)` is `p / ((1 - p) (1 - p ^ 2))`,
the sum `∑_{i < j} p ^ (i + j)` of the principal `2 × 2` minors. -/
example (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) :
    (diagonalCLM d).matrixCoeff.charCoeff 2 = p / ((1 - p) * (1 - p ^ 2)) := by
  rw [charCoeff_diagonalCLM hd]
  norm_num [Finset.prod_range_succ]

/-- **The valuations of the Fredholm coefficients of `diag (p ^ i)`.** The `n`-th coefficient of
the Fredholm series of `diag (p ^ i)` on `C₀(ℕ, ℚ_p)` has `p`-adic valuation `n (n - 1) / 2`. -/
theorem valuation_charCoeff_diagonalCLM (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) (n : ℕ) :
    ((diagonalCLM d).matrixCoeff.charCoeff n).valuation = (n * (n - 1) / 2 : ℕ) := by
  have hnorm :
      ‖(diagonalCLM d).matrixCoeff.charCoeff n‖ = (p : ℝ) ^ (-(n * (n - 1) / 2 : ℕ) : ℤ) := by
    rw [matrixCoeff_eq hd, Matrix.norm_charCoeff_diagonal_pow Padic.norm_p_lt_one, ← norm_pow,
      Padic.norm_p_pow]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne : (diagonalCLM d).matrixCoeff.charCoeff n ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hnorm
    exact (zpow_pos (zero_lt_one.trans hp) _).ne hnorm
  rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm
  exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans hp) hp.ne' hnorm)

/-- **The Fredholm coefficients of `diag (p ^ i)` are not their numerators.** For `n ≥ 1`, the
`n`-th coefficient of the Fredholm series of `diag (p ^ i)` on `C₀(ℕ, ℚ_p)` is not
`(-1) ^ n p ^ (n (n - 1) / 2)`, the value obtained by keeping only the dominant principal minor of
size `n`. -/
theorem charCoeff_diagonalCLM_ne (hd : ∀ i, d i = (p : ℚ_[p]) ^ i) {n : ℕ} (hn : n ≠ 0) :
    (diagonalCLM d).matrixCoeff.charCoeff n ≠ (-1) ^ n * (p : ℚ_[p]) ^ (n * (n - 1) / 2) := by
  rw [matrixCoeff_eq hd]
  exact Matrix.charCoeff_diagonal_pow_ne_neg_one_pow_mul_pow
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) Padic.norm_p_lt_one hn

end TauCeti.DiagonalCoefficientsExample
