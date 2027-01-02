/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.PositiveDefinite.FejerRiesz
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Cube
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Topology.Order.IntermediateValue

/-!
# Symbols of lattice autoregressions

A stationary autoregression on the lattice `ℤ^ι` (for a finite index type `ι`, usually
`Fin d`) is described by finitely supported real coefficients. A *conditional* autoregression
with coefficients `c` has the real symbol `P*(u) = 1 - ∑_s c_s cos ⟨s, u⟩`, a *simultaneous*
autoregression with coefficients `b` has the complex symbol `P(u) = 1 - ∑_s b_s e^{i ⟨s, u⟩}`;
the spectral densities of the two models are proportional to `1 / P*` and `1 / |P|²`.

This file compares the two symbols. For coefficients `b` with `b_0 = 0`, the conditional
coefficients `c_0 = 0` and
`c_h = (b_h + b_{-h} - ∑_s b_{s+h} b_s) / (1 + ∑_s b_s²)` for `h ≠ 0` satisfy
`|P(u)|² = (1 + ∑_s b_s²) P*(u)`, so every simultaneous autoregression has the spectral density
of a conditional one. In dimension one the converse holds: by the Fejér–Riesz theorem every
conditional autoregression with `c_0 < 1` (in particular with the usual normalisation `c_0 = 0`)
whose symbol has no zero has the spectral density of a simultaneous autoregression with
coefficients supported on positive lags only.

For finitely many sites, the corresponding statement on covariance matrices is
`TauCeti.exists_unique_car_of_sar`.

## Main definitions

* `TauCeti.Probability.latticePairing s u`: the pairing `⟨s, u⟩ = ∑_k s_k u_k` of a lattice point
  and a frequency.
* `TauCeti.Probability.carSymbol c u`: the symbol `1 - ∑_s c_s cos ⟨s, u⟩` of a conditional
  autoregression.
* `TauCeti.Probability.sarSymbol b u`: the symbol `1 - ∑_s b_s e^{i ⟨s, u⟩}` of a simultaneous
  autoregression.
* `TauCeti.Probability.latticeAutocorrelation b`: the autocorrelation `h ↦ ∑_s b_{s+h} b_s`.
* `TauCeti.Probability.sarToCar b`: the conditional coefficients of a simultaneous
  autoregression.

## Main results

* `TauCeti.Probability.latticeAutocorrelation_apply`: the value `∑_s b_{s+h} b_s` of the
  autocorrelation at `h`; it is symmetric and has value `∑_s b_s²` at `0`.
* `TauCeti.Probability.sarToCar_apply_of_ne_zero`, `TauCeti.Probability.sarToCar_apply_zero`,
  `TauCeti.Probability.sarToCar_apply_neg`: the conditional coefficients at nonzero lags are given
  by the formula above, and `sarToCar b` vanishes at `0` and is symmetric.
* `TauCeti.Probability.latticePairing_eq_dotProduct`: the pairing is a dot product. It is additive
  and odd in both arguments, and continuous in the frequency.
* `TauCeti.Probability.continuous_carSymbol`, `TauCeti.Probability.continuous_sarSymbol`:
  continuity of the symbols; `TauCeti.Probability.conj_sarSymbol`: the conjugate of `P(u)` is
  `P(-u)`.
* `TauCeti.Probability.re_sarSymbol`: the real part of `sarSymbol c` is `carSymbol c`.
* `TauCeti.Probability.carSymbol_add_two_pi_mul_intCast`,
  `TauCeti.Probability.sarSymbol_add_two_pi_mul_intCast`: both symbols have period `2π` in each
  coordinate.
* `TauCeti.Probability.sq_norm_sarSymbol`: `|P(u)|²` is `carSymbol` of the unnormalised
  coefficients `b_h + b_{-h} - ∑_s b_{s+h} b_s`, whose value at lag `0` need not vanish.
* `TauCeti.Probability.sarSymbol_normSq_eq`: the symbol identity
  `|P(u)|² = (1 + ∑_s b_s²) P*(u)` for `b_0 = 0`, with `P*` the symbol of `sarToCar b`.
* `TauCeti.Probability.integral_carSymbol`: over the frequency cube `[-π, π]^ι`, `P*` has mean
  `1 - c_0`; the same holds over every period cube `∏ k, [a k, a k + 2π]`
  (`TauCeti.Probability.integral_add_two_pi_carSymbol`).
* `TauCeti.Probability.carSymbol_pos`: a symbol `P*` with `c_0 < 1` and without zeros is positive.
* `TauCeti.Probability.exists_polynomial_carSymbol_eq`: in dimension one, every nonnegative
  symbol that is nonzero somewhere is `|r(e^{it})|²` for a real polynomial `r` with `r(0) ≠ 0`
  (Fejér–Riesz).
* `TauCeti.Probability.exists_sar_eq_car_of_dim_one`: in dimension one, every conditional
  autoregression with `c_0 < 1` whose symbol has no zero has the spectral density of a
  simultaneous autoregression with coefficients at positive lags only.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010: Proposition 1.8(1),
  p. 32 (whose proof cites the Fejér–Riesz theorem), and Example 1.9, p. 33.
* N. Cressie, *Statistics for Spatial Data*, revised edition, Wiley, 1993: (6.3.16)–(6.3.17),
  p. 409, on a torus.
-/

public section

open Finsupp Polynomial ComplexConjugate MeasureTheory
open scoped ComplexOrder

namespace TauCeti.Probability

variable {ι : Type*}

/-- The **autocorrelation** of lattice coefficients `b`: the finitely supported function whose
value at a lag `h` is `∑_s b_{s+h} b_s` (`latticeAutocorrelation_apply`). -/
noncomputable def latticeAutocorrelation (b : (ι → ℤ) →₀ ℝ) : (ι → ℤ) →₀ ℝ :=
  (AddMonoidAlgebra.ofCoeff b * AddMonoidAlgebra.ofCoeff (b.mapDomain Neg.neg)).coeff

/-- The autocorrelation is the convolution of the coefficients with their reflection. -/
theorem latticeAutocorrelation_def (b : (ι → ℤ) →₀ ℝ) :
    latticeAutocorrelation b =
      (AddMonoidAlgebra.ofCoeff b * AddMonoidAlgebra.ofCoeff (b.mapDomain Neg.neg)).coeff :=
  (rfl)

/-- Expand the convolution as a sum over pairs of lags. -/
theorem latticeAutocorrelation_eq_sum_single (b : (ι → ℤ) →₀ ℝ) :
    latticeAutocorrelation b =
      b.sum fun s bs ↦ b.sum fun s' bs' ↦ Finsupp.single (s - s') (bs * bs') := by
  simp only [latticeAutocorrelation_def, AddMonoidAlgebra.mul_def,
    Finsupp.sum_mapDomain_index_inj neg_injective]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, sub_eq_add_neg]

/-- The autocorrelation of the zero coefficients is zero. -/
@[simp]
theorem latticeAutocorrelation_zero : latticeAutocorrelation (0 : (ι → ℤ) →₀ ℝ) = 0 := by
  simp [latticeAutocorrelation_eq_sum_single]

/-- The autocorrelation of `b` at the lag `h` is `∑_s b_{s+h} b_s`. -/
theorem latticeAutocorrelation_apply (b : (ι → ℤ) →₀ ℝ) (h : ι → ℤ) :
    latticeAutocorrelation b h = b.sum fun s bs ↦ b (s + h) * bs := by
  rw [latticeAutocorrelation_def, AddMonoidAlgebra.coeff_mul_apply_right,
    AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sum_mapDomain_index_inj neg_injective]
  simp only [neg_neg, add_comm h]

/-- The autocorrelation at lag `0` is the sum of the squared coefficients. -/
@[simp]
theorem latticeAutocorrelation_apply_zero (b : (ι → ℤ) →₀ ℝ) :
    latticeAutocorrelation b 0 = b.sum fun _ bs ↦ bs ^ 2 := by
  rw [latticeAutocorrelation_apply]
  exact Finsupp.sum_congr fun s _ ↦ by rw [add_zero, sq]

/-- The autocorrelation is symmetric. -/
@[simp]
theorem latticeAutocorrelation_apply_neg (b : (ι → ℤ) →₀ ℝ) (h : ι → ℤ) :
    latticeAutocorrelation b (-h) = latticeAutocorrelation b h := by
  classical
  simp only [latticeAutocorrelation_eq_sum_single, Finsupp.sum_apply, single_apply]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun s _ ↦ Finsupp.sum_congr fun s' _ ↦ ?_
  rw [mul_comm, ← neg_sub, neg_inj]

/-- The **conditional coefficients of a simultaneous autoregression**,
`c_h = (b_h + b_{-h} - ∑_s b_{s+h} b_s) / (1 + ∑_s b_s²)` for `h ≠ 0`, and `c_0 = 0`. -/
noncomputable def sarToCar (b : (ι → ℤ) →₀ ℝ) : (ι → ℤ) →₀ ℝ :=
  (1 + b.sum fun _ bs ↦ bs ^ 2)⁻¹ •
    ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b).erase 0

/-- Unfolds `sarToCar`. -/
theorem sarToCar_def (b : (ι → ℤ) →₀ ℝ) :
    sarToCar b = (1 + b.sum fun _ bs ↦ bs ^ 2)⁻¹ •
      ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b).erase 0 := (rfl)

/-- The conditional coefficients of the zero coefficients are zero. -/
@[simp]
theorem sarToCar_zero : sarToCar (0 : (ι → ℤ) →₀ ℝ) = 0 := by
  simp [sarToCar_def]

/-- The conditional coefficients of a simultaneous autoregression vanish at lag `0`. -/
@[simp]
theorem sarToCar_apply_zero (b : (ι → ℤ) →₀ ℝ) : sarToCar b 0 = 0 := by
  simp [sarToCar_def]

/-- At nonzero lags, the conditional coefficient subtracts the autocorrelation of `b`
from the sum of the two reflected coefficients and normalizes by `1 + ∑_s b_s²`. -/
theorem sarToCar_apply_of_ne_zero (b : (ι → ℤ) →₀ ℝ) {h : ι → ℤ} (hh : h ≠ 0) :
    sarToCar b h = (b h + b (-h) - b.sum (fun s bs ↦ b (s + h) * bs)) /
      (1 + b.sum fun _ bs ↦ bs ^ 2) := by
  rw [sarToCar_def, smul_apply, Finsupp.erase_ne hh, sub_apply, add_apply, mapDomain_neg_apply,
    latticeAutocorrelation_apply, smul_eq_mul, div_eq_inv_mul]

/-- The conditional coefficients of a simultaneous autoregression are symmetric. -/
@[simp]
theorem sarToCar_apply_neg (b : (ι → ℤ) →₀ ℝ) (h : ι → ℤ) : sarToCar b (-h) = sarToCar b h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [neg_zero]
  rw [sarToCar_apply_of_ne_zero b (neg_ne_zero.2 hh), sarToCar_apply_of_ne_zero b hh, neg_neg,
    ← latticeAutocorrelation_apply, ← latticeAutocorrelation_apply,
    latticeAutocorrelation_apply_neg, add_comm (b (-h))]

variable [Fintype ι]

/-- The pairing `⟨s, u⟩ = ∑_k s_k u_k` of a lattice point `s : ι → ℤ` and a frequency
`u : ι → ℝ`. -/
def latticePairing (s : ι → ℤ) (u : ι → ℝ) : ℝ :=
  ∑ k, (s k : ℝ) * u k

/-- Unfolds `latticePairing`. -/
theorem latticePairing_def (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing s u = ∑ k, (s k : ℝ) * u k := (rfl)

/-- The pairing is the dot product of the lattice point, as a real vector, with the frequency. -/
theorem latticePairing_eq_dotProduct (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing s u = (fun k ↦ (s k : ℝ)) ⬝ᵥ u := by
  rw [latticePairing_def, dotProduct]

/-- The pairing vanishes at the lattice point `0`. -/
@[simp]
theorem latticePairing_zero_left (u : ι → ℝ) : latticePairing 0 u = 0 := by
  simp [latticePairing_def]

/-- The pairing vanishes at zero frequency. -/
@[simp]
theorem latticePairing_zero_right (s : ι → ℤ) : latticePairing s 0 = 0 := by
  rw [latticePairing_eq_dotProduct, dotProduct_zero]

/-- A lattice point supported at one coordinate pairs with that frequency component. -/
@[simp]
theorem latticePairing_single_left [DecidableEq ι] (i : ι) (n : ℤ) (u : ι → ℝ) :
    latticePairing (Pi.single i n) u = (n : ℝ) * u i := by
  simp [latticePairing_def, Pi.single_apply, ite_mul]

/-- A frequency supported at one coordinate pairs with that lattice component. -/
@[simp]
theorem latticePairing_single_right [DecidableEq ι] (s : ι → ℤ) (i : ι) (t : ℝ) :
    latticePairing s (Pi.single i t) = (s i : ℝ) * t := by
  rw [latticePairing_eq_dotProduct, dotProduct_single]

/-- The pairing is odd in the lattice point. -/
@[simp]
theorem latticePairing_neg_left (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing (-s) u = -latticePairing s u := by
  simp [latticePairing_def]

/-- The pairing is odd in the frequency. -/
@[simp]
theorem latticePairing_neg_right (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing s (-u) = -latticePairing s u := by
  simp only [latticePairing_eq_dotProduct, dotProduct_neg]

/-- The pairing is additive in the lattice point. -/
@[simp]
theorem latticePairing_add_left (s s' : ι → ℤ) (u : ι → ℝ) :
    latticePairing (s + s') u = latticePairing s u + latticePairing s' u := by
  simp [latticePairing_def, add_mul, Finset.sum_add_distrib]

/-- The pairing is additive in the frequency. -/
@[simp]
theorem latticePairing_add_right (s : ι → ℤ) (u v : ι → ℝ) :
    latticePairing s (u + v) = latticePairing s u + latticePairing s v := by
  simp only [latticePairing_eq_dotProduct, dotProduct_add]

/-- The pairing of a difference of lattice points is the difference of the pairings. -/
@[simp]
theorem latticePairing_sub_left (s s' : ι → ℤ) (u : ι → ℝ) :
    latticePairing (s - s') u = latticePairing s u - latticePairing s' u := by
  simp [latticePairing_def, sub_mul]

/-- The pairing with a difference of frequencies is the difference of the pairings. -/
@[simp]
theorem latticePairing_sub_right (s : ι → ℤ) (u v : ι → ℝ) :
    latticePairing s (u - v) = latticePairing s u - latticePairing s v := by
  simp only [latticePairing_eq_dotProduct, dotProduct_sub]

-- Match before zsmul_eq_mul rewrites the integer action on the function ring.
/-- Scaling the lattice point by an integer scales the pairing by the same integer. -/
@[simp↓]
theorem latticePairing_smul_left (n : ℤ) (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing (n • s) u = n * latticePairing s u := by
  simp [latticePairing_def, Finset.mul_sum, mul_assoc]

/-- Scaling the frequency by a real number scales the pairing by the same factor. -/
@[simp]
theorem latticePairing_smul_right (s : ι → ℤ) (t : ℝ) (u : ι → ℝ) :
    latticePairing s (t • u) = t * latticePairing s u := by
  rw [latticePairing_eq_dotProduct, dotProduct_smul, smul_eq_mul, latticePairing_eq_dotProduct]

/-- The pairing is continuous in the frequency. -/
@[fun_prop]
theorem continuous_latticePairing (s : ι → ℤ) : Continuous (latticePairing s) := by
  simpa only [← latticePairing_eq_dotProduct] using
    (continuous_const (y := fun k ↦ (s k : ℝ))).dotProduct continuous_id'

/-- In dimension one the pairing is a product. -/
theorem latticePairing_of_unique [Unique ι] (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing s u = s default * u default := by
  simp [latticePairing_def]

/-- The **symbol** `P*(u) = 1 - ∑_s c_s cos ⟨s, u⟩` of a conditional autoregression with
coefficients `c`. -/
noncomputable def carSymbol (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) : ℝ :=
  1 - c.sum fun s cs ↦ cs * Real.cos (latticePairing s u)

/-- Unfolds `carSymbol`. -/
theorem carSymbol_def (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol c u = 1 - c.sum fun s cs ↦ cs * Real.cos (latticePairing s u) := (rfl)

/-- The symbol of the zero coefficients is `1`. -/
@[simp]
theorem carSymbol_zero (u : ι → ℝ) : carSymbol 0 u = 1 := by
  simp [carSymbol_def]

/-- The symbol of a conditional autoregression is even in the frequency. -/
@[simp]
theorem carSymbol_neg_right (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol c (-u) = carSymbol c u := by
  simp [carSymbol_def]

/-- The symbol of a conditional autoregression is continuous. -/
@[fun_prop]
theorem continuous_carSymbol (c : (ι → ℤ) →₀ ℝ) : Continuous (carSymbol c) := by
  have h : carSymbol c = fun u ↦ 1 - ∑ s ∈ c.support, c s * Real.cos (latticePairing s u) :=
    funext fun u ↦ by simp only [carSymbol_def, Finsupp.sum]
  rw [h]
  fun_prop

/-- The **symbol** `P(u) = 1 - ∑_s b_s e^{i ⟨s, u⟩}` of a simultaneous autoregression with
coefficients `b`. -/
noncomputable def sarSymbol (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) : ℂ :=
  1 - b.sum fun s bs ↦ (bs : ℂ) * Complex.exp ((latticePairing s u : ℂ) * Complex.I)

/-- Unfolds `sarSymbol`. -/
theorem sarSymbol_def (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol b u =
      1 - b.sum fun s bs ↦ (bs : ℂ) * Complex.exp ((latticePairing s u : ℂ) * Complex.I) := (rfl)

/-- The symbol of the zero coefficients is `1`. -/
@[simp]
theorem sarSymbol_zero (u : ι → ℝ) : sarSymbol 0 u = 1 := by
  simp [sarSymbol_def]

/-- The symbol of a simultaneous autoregression is continuous. -/
@[fun_prop]
theorem continuous_sarSymbol (b : (ι → ℤ) →₀ ℝ) : Continuous (sarSymbol b) := by
  have h : sarSymbol b = fun u ↦
      1 - ∑ s ∈ b.support, (b s : ℂ) * Complex.exp ((latticePairing s u : ℂ) * Complex.I) :=
    funext fun u ↦ by simp only [sarSymbol_def, Finsupp.sum]
  rw [h]
  fun_prop

/-- The complex conjugate of the simultaneous symbol is the symbol at the opposite
frequency. -/
theorem conj_sarSymbol (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    conj (sarSymbol b u) = sarSymbol b (-u) := by
  simp only [sarSymbol_def, Finsupp.sum, map_sub, map_one, map_sum, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, latticePairing_neg_right, Complex.ofReal_neg, mul_neg,
    neg_mul]

/-- The symbol of a simultaneous autoregression as one minus a linear combination of the
characters `s ↦ e^{i ⟨s, u⟩}`. -/
theorem sarSymbol_eq_one_sub_linearCombination (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol b u = 1 - linearCombination ℝ
      (fun s ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I)) b := by
  simp [sarSymbol_def, linearCombination_apply, Complex.real_smul]

/-- The real part of the simultaneous symbol is the conditional symbol with the same
coefficients. -/
@[simp]
theorem re_sarSymbol (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) : (sarSymbol c u).re = carSymbol c u := by
  simp [sarSymbol_def, carSymbol_def, Finsupp.sum, Complex.re_sum, Complex.exp_ofReal_mul_I_re]

/-- A single lag contributes one complex exponential. -/
@[simp]
theorem sarSymbol_single (s : ι → ℤ) (a : ℝ) (u : ι → ℝ) :
    sarSymbol (Finsupp.single s a) u = 1 - a * Complex.exp (latticePairing s u * Complex.I) := by
  simp [sarSymbol_eq_one_sub_linearCombination, Complex.real_smul]

/-- A single lag contributes one cosine. -/
@[simp]
theorem carSymbol_single (s : ι → ℤ) (a : ℝ) (u : ι → ℝ) :
    carSymbol (Finsupp.single s a) u = 1 - a * Real.cos (latticePairing s u) := by
  simp [carSymbol_def]

/-- Adding coefficient families adds the symbols with one copy of the constant removed. -/
theorem sarSymbol_add (b b' : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol (b + b') u = sarSymbol b u + sarSymbol b' u - 1 := by
  simp only [sarSymbol_eq_one_sub_linearCombination, map_add]
  abel

/-- Adding conditional coefficient families counts the constant term only once. -/
theorem carSymbol_add (c c' : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol (c + c') u = carSymbol c u + carSymbol c' u - 1 := by
  rw [← re_sarSymbol, sarSymbol_add, Complex.sub_re, Complex.add_re, re_sarSymbol,
    re_sarSymbol, Complex.one_re]

/-- Subtracting coefficient families subtracts their simultaneous symbols and restores
the constant term. -/
theorem sarSymbol_sub (b b' : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol (b - b') u = sarSymbol b u - sarSymbol b' u + 1 := by
  simp only [sarSymbol_eq_one_sub_linearCombination, map_sub]
  abel

/-- Subtracting conditional coefficients restores one copy of the constant term. -/
theorem carSymbol_sub (c c' : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol (c - c') u = carSymbol c u - carSymbol c' u + 1 := by
  rw [← re_sarSymbol, sarSymbol_sub, Complex.add_re, Complex.sub_re, re_sarSymbol,
    re_sarSymbol, Complex.one_re]

/-- Scaling the coefficients scales the difference of the simultaneous symbol from one. -/
theorem sarSymbol_smul (a : ℝ) (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol (a • b) u = 1 - a * (1 - sarSymbol b u) := by
  rw [sarSymbol_eq_one_sub_linearCombination, map_smul, Complex.real_smul,
    sarSymbol_eq_one_sub_linearCombination, sub_sub_cancel]

/-- Scaling the coefficients scales the difference of the conditional symbol from one. -/
theorem carSymbol_smul (a : ℝ) (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol (a • c) u = 1 - a * (1 - carSymbol c u) := by
  rw [← re_sarSymbol, sarSymbol_smul, Complex.sub_re, ← Complex.real_smul,
    Complex.smul_re, smul_eq_mul,
    Complex.sub_re, re_sarSymbol, Complex.one_re]

/-- Reflecting the coefficients reflects the frequency in the simultaneous symbol. -/
@[simp]
theorem sarSymbol_mapDomain_neg (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    sarSymbol (b.mapDomain Neg.neg) u = sarSymbol b (-u) := by
  simp only [sarSymbol_eq_one_sub_linearCombination, linearCombination_mapDomain,
    Function.comp_def, latticePairing_neg_left, latticePairing_neg_right]

/-- The conditional symbol is invariant under reflection of the coefficients. -/
@[simp]
theorem carSymbol_mapDomain_neg (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol (c.mapDomain Neg.neg) u = carSymbol c u := by
  rw [← re_sarSymbol, sarSymbol_mapDomain_neg, re_sarSymbol, carSymbol_neg_right]

/-- At zero frequency the simultaneous symbol subtracts the sum of all coefficients. -/
@[simp]
theorem sarSymbol_apply_zero (b : (ι → ℤ) →₀ ℝ) :
    sarSymbol b 0 = 1 - ((b.sum fun _ bs ↦ bs : ℝ) : ℂ) := by
  simp [sarSymbol_def, Finsupp.sum]

/-- At zero frequency the conditional symbol subtracts the sum of all coefficients. -/
@[simp]
theorem carSymbol_apply_zero (c : (ι → ℤ) →₀ ℝ) :
    carSymbol c 0 = 1 - c.sum fun _ cs ↦ cs := by
  simp [carSymbol_def]

/-- The simultaneous symbol has period `2π` in each coordinate. -/
@[simp]
theorem sarSymbol_add_two_pi_mul_intCast (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) (n : ι → ℤ) :
    sarSymbol b (u + fun k ↦ 2 * Real.pi * n k) = sarSymbol b u := by
  rw [sarSymbol_def, sarSymbol_def]
  congr 1
  refine Finsupp.sum_congr fun s _ ↦ ?_
  have h : latticePairing s (fun k ↦ 2 * Real.pi * n k) =
      (s ⬝ᵥ n : ℤ) * (2 * Real.pi) := by
    have hn : (fun k ↦ 2 * Real.pi * (n k : ℝ)) = (2 * Real.pi) • fun k ↦ (n k : ℝ) := by
      ext k
      simp
    rw [hn, latticePairing_smul_right, latticePairing_eq_dotProduct, Matrix.intCast_dotProduct,
      mul_comm]
  rw [latticePairing_add_right, h, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The conditional symbol has period `2π` in each coordinate. -/
@[simp]
theorem carSymbol_add_two_pi_mul_intCast (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) (n : ι → ℤ) :
    carSymbol c (u + fun k ↦ 2 * Real.pi * n k) = carSymbol c u := by
  rw [← re_sarSymbol, sarSymbol_add_two_pi_mul_intCast, re_sarSymbol]

/-- The symbol of a conditional autoregression as one minus the real part of a linear
combination of the characters `s ↦ e^{i ⟨s, u⟩}`. -/
theorem carSymbol_eq_one_sub_re_linearCombination (c : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    carSymbol c u = 1 - (linearCombination ℝ
      (fun s ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I)) c).re := by
  rw [← re_sarSymbol, sarSymbol_eq_one_sub_linearCombination, Complex.sub_re, Complex.one_re]

/-- The squared modulus of the symbol of a simultaneous autoregression with coefficients `b` is
`carSymbol` of the unnormalised coefficients `b_h + b_{-h} - ∑_s b_{s+h} b_s`. Their value at lag
`0` is `2 b_0 - ∑_s b_s²`, which need not vanish; `sarSymbol_normSq_eq` is the normalised form. -/
theorem sq_norm_sarSymbol (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    ‖sarSymbol b u‖ ^ 2 = carSymbol ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b) u := by
  set e : (ι → ℤ) → ℂ := fun s ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I) with he
  set L := linearCombination ℝ e
  -- `e s * e (-s') = e (s - s')`, so the product of the two combinations is the autocorrelation
  have hprod : L b * L (b.mapDomain Neg.neg) = L (latticeAutocorrelation b) := by
    let χ : Multiplicative (ι → ℤ) →* ℂ :=
      { toFun := fun s ↦ e s.toAdd
        map_one' := by simp [he]
        map_mul' := by
          intro s t
          simp [he, add_mul, Complex.exp_add] }
    have hχ (s : ι → ℤ) : χ (Multiplicative.ofAdd s) = e s := rfl
    simpa only [hχ, AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_ofCoeff,
      L, linearCombination_apply, latticeAutocorrelation_def] using
      (map_mul (AddMonoidAlgebra.lift ℝ ℂ _ χ) (AddMonoidAlgebra.ofCoeff b)
        (AddMonoidAlgebra.ofCoeff (b.mapDomain Neg.neg))).symm
  have hnormsq : ‖sarSymbol b u‖ ^ 2 = (sarSymbol b u * sarSymbol b (-u)).re := by
    rw [← conj_sarSymbol, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hnormsq, ← sarSymbol_mapDomain_neg, ← re_sarSymbol, sarSymbol_sub, sarSymbol_add]
  simp only [sarSymbol_eq_one_sub_linearCombination]
  congr 1
  rw [← hprod]
  ring

/-- **The symbol identity.** For coefficients `b` with `b_0 = 0`, the symbol of the
simultaneous autoregression satisfies `|P(u)|² = (1 + ∑_s b_s²) P*(u)`, where `P*` is the symbol
of the conditional coefficients `sarToCar b`. -/
theorem sarSymbol_normSq_eq {b : (ι → ℤ) →₀ ℝ} (hb : b 0 = 0) (u : ι → ℝ) :
    ‖sarSymbol b u‖ ^ 2 = (1 + b.sum fun _ bs ↦ bs ^ 2) * carSymbol (sarToCar b) u := by
  classical
  set B := b.sum fun _ bs ↦ bs ^ 2
  set g := (b + b.mapDomain Neg.neg) - latticeAutocorrelation b with hg
  have hg0 : g 0 = -B := by
    rw [hg, sub_apply, add_apply, mapDomain_neg_apply, neg_zero, hb,
      latticeAutocorrelation_apply_zero]
    ring
  have hsplit : carSymbol g u = carSymbol (g.erase 0) u + B := by
    conv_lhs => rw [← erase_add_single 0 g]
    rw [carSymbol_add, carSymbol_single, latticePairing_zero_left, Real.cos_zero, hg0]
    ring
  have hB1 : 1 + B ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
    (Finsupp.sum_nonneg' fun _ ↦ sq_nonneg _)).ne'
  have hc : sarToCar b = (1 + B)⁻¹ • g.erase 0 := sarToCar_def b
  rw [sq_norm_sarSymbol, ← hg, hsplit, hc, carSymbol_smul, mul_sub, mul_one,
    ← mul_assoc, mul_inv_cancel₀ hB1, one_mul]
  abel

/-- Over the period cube `∏ k, [a k, a k + 2π]`, the symbol `P*` of coefficients `c` integrates to
`(2π)^|ι| (1 - c_0)`: its mean is `1 - c_0`. -/
theorem integral_add_two_pi_carSymbol (c : (ι → ℤ) →₀ ℝ) (a : ι → ℝ) :
    ∫ u in Set.univ.pi fun k ↦ Set.Icc (a k) (a k + 2 * Real.pi), carSymbol c u =
      (2 * Real.pi) ^ Fintype.card ι * (1 - c 0) := by
  classical
  rw [Set.pi_univ_Icc]
  set S := Set.Icc a fun k ↦ a k + 2 * Real.pi
  have hint (s : ι → ℤ) : IntegrableOn (fun u ↦ Real.cos (latticePairing s u)) S :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hcos (s : ι → ℤ) : ∫ u in S, Real.cos (latticePairing s u) =
      if s = 0 then (2 * Real.pi) ^ Fintype.card ι else 0 := by
    simpa only [S, latticePairing_def, mul_comm] using
      integral_Icc_add_two_pi_cos_sum_mul_intCast s a
  have hone : ∫ _ in S, (1 : ℝ) = (2 * Real.pi) ^ Fintype.card ι := by
    simpa using hcos 0
  have hterm (s : ι → ℤ) (_ : s ∈ c.support) :
      IntegrableOn (fun u ↦ c s * Real.cos (latticePairing s u)) S :=
    (hint s).const_mul _
  simp only [carSymbol_def, Finsupp.sum]
  rw [integral_sub (Continuous.integrableOn_Icc continuous_const) (integrable_finsetSum _ hterm),
    hone, integral_finsetSum _ hterm]
  simp_rw [integral_const_mul, hcos, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finsupp.mem_support_iff]
  split_ifs with h
  · ring
  · simp [of_not_not h]

/-- Over the frequency cube `[-π, π]^ι`, the symbol `P*` of coefficients `c` integrates to
`(2π)^|ι| (1 - c_0)`: its mean is `1 - c_0`. -/
theorem integral_carSymbol (c : (ι → ℤ) →₀ ℝ) :
    ∫ u in Set.univ.pi fun _ : ι ↦ Set.Icc (-Real.pi) Real.pi, carSymbol c u =
      (2 * Real.pi) ^ Fintype.card ι * (1 - c 0) := by
  have h : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [h] using integral_add_two_pi_carSymbol c fun _ ↦ -Real.pi

/-- The symbol `P*` of coefficients `c` with `c_0 < 1` and without zeros is positive. -/
theorem carSymbol_pos {c : (ι → ℤ) →₀ ℝ} (hc0 : c 0 < 1) (hP : ∀ u, carSymbol c u ≠ 0)
    (u : ι → ℝ) : 0 < carSymbol c u := by
  rcases isPreconnected_univ.forall_lt_or_forall_lt (g := fun _ ↦ (0 : ℝ))
      (continuous_carSymbol c).continuousOn continuousOn_const (fun v _ ↦ hP v) with hneg | hpos
  · have hle := integral_nonpos
      (μ := volume.restrict (Set.univ.pi fun _ : ι ↦ Set.Icc (-Real.pi) Real.pi))
      fun v ↦ (hneg v trivial).le
    rw [integral_carSymbol] at hle
    exact absurd hle (mul_pos (pow_pos Real.two_pi_pos _) (sub_pos.2 hc0)).not_ge
  · exact hpos u trivial

section DimOne

variable [Unique ι]

/-- In dimension one, on the circle, the symbol `P*` of coefficients `c` supported in `[-N, N]` is
the trigonometric polynomial whose coefficient at `k` is `1` at `0` minus the symmetrised
coefficient `(c_k + c_{-k}) / 2`. -/
private lemma sum_Icc_mul_zpow_eq_carSymbol (c : (ι → ℤ) →₀ ℝ) {N : ℕ}
    (hN : c.support ⊆ (Finset.Icc (-(N : ℤ)) N).image fun k _ ↦ k) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((if k = 0 then 1 else 0) - ((c fun _ ↦ k : ℂ) + c fun _ ↦ -k) / 2) *
          (Circle.exp t : ℂ) ^ k =
      carSymbol c fun _ ↦ t := by
  have hz : ∀ k : ℤ, (Circle.exp t : ℂ) ^ k = Complex.exp (↑(k * t) * Complex.I) := fun k ↦ by
    rw [← Circle.coe_zpow, ← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]
  have hrefl : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (c (fun _ ↦ -k) : ℂ) * (Circle.exp t : ℂ) ^ k =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (c (fun _ ↦ k) : ℂ) * (Circle.exp t : ℂ) ^ (-k) :=
    Finset.sum_nbij' Neg.neg Neg.neg (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k _ ↦ neg_neg k)
      (fun k _ ↦ neg_neg k) (fun k _ ↦ by simp)
  have hcar : carSymbol c (fun _ ↦ t) =
      1 - ∑ k ∈ Finset.Icc (-(N : ℤ)) N, c (fun _ ↦ k) * Real.cos (k * t) := by
    rw [carSymbol_def, Finsupp.sum_of_support_subset c hN
      (fun s cs ↦ cs * Real.cos (latticePairing s fun _ ↦ t)) (fun _ _ ↦ zero_mul _),
      Finset.sum_image (fun k _ k' _ h ↦ congrFun h default)]
    simp only [latticePairing_of_unique]
  rw [hcar, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_Icc, neg_nonpos, Nat.cast_nonneg, and_self, ↓reduceIte, zpow_zero]
  congr 1
  calc ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        ((c fun _ ↦ k : ℂ) + c fun _ ↦ -k) / 2 * (Circle.exp t : ℂ) ^ k
      = (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (c (fun _ ↦ k) : ℂ) * (Circle.exp t : ℂ) ^ k +
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (c (fun _ ↦ -k) : ℂ) * (Circle.exp t : ℂ) ^ k) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((c (fun _ ↦ k) : ℂ) * (Circle.exp t : ℂ) ^ k +
          (c (fun _ ↦ k) : ℂ) * (Circle.exp t : ℂ) ^ (-k)) / 2 := by
        rw [hrefl, ← Finset.sum_add_distrib, Finset.sum_div]
    _ = _ := Finset.sum_congr rfl fun k _ ↦ by
        rw [hz, hz, Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast
        simp only [neg_mul, Complex.cos_neg, Complex.sin_neg]
        ring

/-- **Fejér–Riesz factorization of the symbol.** In dimension one, a nonnegative symbol
`P*` that is nonzero somewhere is `P*(u) = |r(e^{iu})|²` for a real polynomial `r` with
`r(0) ≠ 0`. -/
theorem exists_polynomial_carSymbol_eq {c : (ι → ℤ) →₀ ℝ}
    (hnonneg : ∀ u, 0 ≤ carSymbol c u) (hne : ∃ u, carSymbol c u ≠ 0) :
    ∃ r : ℝ[X], r.coeff 0 ≠ 0 ∧ ∀ u : ι → ℝ,
      carSymbol c u = ‖(r.map (algebraMap ℝ ℂ)).eval (Circle.exp (u default) : ℂ)‖ ^ 2 := by
  classical
  set N := c.support.sup fun s ↦ (s default).natAbs
  have hN : c.support ⊆ (Finset.Icc (-(N : ℤ)) N).image fun k _ ↦ k := fun s hs ↦ by
    have h := Finset.le_sup (f := fun s : ι → ℤ ↦ (s default).natAbs) hs
    exact Finset.mem_image.2 ⟨s default, Finset.mem_Icc.2 (by omega),
      (eq_const_of_unique s).symm⟩
  obtain ⟨v, hv⟩ := hne
  rw [eq_const_of_unique v] at hv
  have hsum := sum_Icc_mul_zpow_eq_carSymbol c hN
  obtain ⟨r, _, _, hr0, hr⟩ := exists_real_polynomial_fejerRiesz N
    (fun k ↦ (if k = 0 then 1 else 0) - ((c fun _ ↦ k : ℂ) + c fun _ ↦ -k) / 2)
    (fun z ↦ by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hsum]
      exact Complex.zero_le_real.2 (hnonneg _))
    ⟨Circle.exp (v default), by rw [hsum]; exact Complex.ofReal_ne_zero.2 hv⟩
    (fun z ↦ by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [← Circle.exp_neg, hsum, hsum, ← Pi.neg_def, carSymbol_neg_right])
  refine ⟨r, hr0.ne', fun u ↦ ?_⟩
  rw [eq_const_of_unique u]
  exact_mod_cast (hsum _).symm.trans (hr _)

/-- **On `ℤ` every conditional autoregression is a simultaneous one.** In dimension one, for
coefficients `c` with `c_0 < 1` whose symbol `P*` has no zero and for `σ² > 0`, there are
coefficients `b`, supported on positive lags, and `τ² > 0` such that the symbol `P` of `b` has no
zero and `σ² / P* = τ² / |P|²`. -/
theorem exists_sar_eq_car_of_dim_one (c : (ι → ℤ) →₀ ℝ) (hc0 : c 0 < 1)
    (hP : ∀ u, carSymbol c u ≠ 0) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∃ (b : (ι → ℤ) →₀ ℝ) (τ2 : ℝ), b 0 = 0 ∧ 0 < τ2 ∧ (∀ s ∈ b.support, 0 < s default) ∧
      (∀ u, sarSymbol b u ≠ 0) ∧ ∀ u, σ2 / carSymbol c u = τ2 / ‖sarSymbol b u‖ ^ 2 := by
  classical
  have hpos := carSymbol_pos hc0 hP
  obtain ⟨r, hr0, hr⟩ := exists_polynomial_carSymbol_eq (fun u ↦ (hpos u).le) ⟨0, hP 0⟩
  set b : (ι → ℤ) →₀ ℝ := ∑ k ∈ Finset.range r.natDegree,
    Finsupp.single (fun _ ↦ ((k + 1 : ℕ) : ℤ)) (-(r.coeff (k + 1) / r.coeff 0)) with hb
  have hsym : ∀ t : ℝ, sarSymbol b (Function.const ι t) =
      (r.map (algebraMap ℝ ℂ)).eval (Circle.exp t : ℂ) / r.coeff 0 := by
    intro t
    rw [sarSymbol_eq_one_sub_linearCombination, hb, map_sum, eval_map, eval₂_eq_sum_range,
      Finset.sum_range_succ', eq_div_iff (Complex.ofReal_ne_zero.2 hr0)]
    have hz : ∀ n : ℕ, (Circle.exp t : ℂ) ^ n = Complex.exp (↑((n : ℝ) * t) * Complex.I) :=
      fun n ↦ by rw [← Circle.coe_pow, ← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul]
    simp only [linearCombination_single, latticePairing_of_unique, Function.const_apply,
      Int.cast_natCast, hz,
      Complex.real_smul, Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_div, neg_mul,
      Finset.sum_neg_distrib, sub_neg_eq_add, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, mul_one]
    rw [add_mul, one_mul, Finset.sum_mul, add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    field_simp
  have hnorm : ∀ u, ‖sarSymbol b u‖ ^ 2 = carSymbol c u / r.coeff 0 ^ 2 := fun u ↦ by
    rw [eq_const_of_unique u, hsym, norm_div, div_pow, hr, Function.const_apply,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hposSupport : ∀ s ∈ b.support, 0 < s default := by
    intro s hs
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hs)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
    dsimp only
    omega
  have hb0 : b 0 = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ (lt_irrefl (0 : ℤ)) (hposSupport 0 h)
  refine ⟨b, σ2 / r.coeff 0 ^ 2, hb0, by positivity, hposSupport, fun u h ↦ ?_, fun u ↦ ?_⟩
  · have h' := hnorm u
    rw [h, norm_zero, zero_pow two_ne_zero] at h'
    exact (div_pos (hpos u) (by positivity)).ne' h'.symm
  · rw [hnorm]
    field_simp

end DimOne

end TauCeti.Probability
