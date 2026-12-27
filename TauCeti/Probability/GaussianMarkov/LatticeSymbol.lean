/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.PositiveDefinite.FejerRiesz
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Cube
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
conditional autoregression with `c_0 = 0` whose symbol has no zero has the spectral density of a
simultaneous autoregression with coefficients supported on positive lags only.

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
* `TauCeti.Probability.latticePairing_add_left`, `TauCeti.Probability.latticePairing_add_right`,
  `TauCeti.Probability.latticePairing_sub_left`, `TauCeti.Probability.latticePairing_sub_right`:
  additivity of the pairing.
* `TauCeti.Probability.continuous_carSymbol`, `TauCeti.Probability.continuous_sarSymbol`:
  continuity of the symbols; `TauCeti.Probability.conj_sarSymbol`: the conjugate of `P(u)` is
  `P(-u)`.
* `TauCeti.Probability.re_sarSymbol`: the real part of `sarSymbol c` is `carSymbol c`.
* `TauCeti.Probability.sq_norm_sarSymbol`: `|P(u)|²` is the conditional symbol of the
  coefficients `b_h + b_{-h} - ∑_s b_{s+h} b_s`.
* `TauCeti.Probability.sarToCar_apply_zero`, `TauCeti.Probability.sarToCar_apply_neg`:
  `sarToCar b` vanishes at `0` and is symmetric.
* `TauCeti.Probability.sarSymbol_normSq_eq`: the symbol identity
  `|P(u)|² = (1 + ∑_s b_s²) P*(u)` for `b_0 = 0`, with `P*` the symbol of `sarToCar b`.
* `TauCeti.integral_Icc_cexp_sum_mul_intCast_mul_I`, `TauCeti.Probability.integral_carSymbol`:
  over the frequency cube `[-π, π]^ι`, every character `u ↦ e^{i ⟨s, u⟩}` with `s ≠ 0` has mean
  `0`, and `P*` has mean `1 - c_0`; the same holds over every period cube `[a, a + 2π]^ι`
  (`TauCeti.integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I`,
  `TauCeti.Probability.integral_add_two_pi_carSymbol`).
* `TauCeti.Probability.carSymbol_pos`: a symbol `P*` with `c_0 = 0` and without zeros is positive.
* `TauCeti.Probability.exists_polynomial_carSymbol_eq`: in dimension one, every nonnegative
  symbol that is nonzero somewhere is
  `|r(e^{it})|²` for a real polynomial `r` with `r(0) ≠ 0` (Fejér–Riesz).
* `TauCeti.Probability.exists_sar_eq_car_of_dim_one`: in dimension one, every conditional
  autoregression with `c_0 = 0` whose symbol has no zero has the spectral density of a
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

/-- Expand the convolution as a sum over pairs of lags. -/
theorem latticeAutocorrelation_def (b : (ι → ℤ) →₀ ℝ) :
    latticeAutocorrelation b =
      b.sum fun s bs ↦ b.sum fun s' bs' ↦ Finsupp.single (s - s') (bs * bs') := by
  simp only [latticeAutocorrelation, AddMonoidAlgebra.mul_def,
    Finsupp.sum_mapDomain_index_inj neg_injective]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, sub_eq_add_neg]

/-- The autocorrelation of `b` at the lag `h` is `∑_s b_{s+h} b_s`. -/
theorem latticeAutocorrelation_apply (b : (ι → ℤ) →₀ ℝ) (h : ι → ℤ) :
    latticeAutocorrelation b h = b.sum fun s bs ↦ b (s + h) * bs := by
  rw [latticeAutocorrelation, AddMonoidAlgebra.coeff_mul_apply_right,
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
  simp only [latticeAutocorrelation_def, Finsupp.sum_apply, single_apply]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun s _ ↦ Finsupp.sum_congr fun s' _ ↦ ?_
  rw [mul_comm, ← neg_sub, neg_inj]

/-- Reflecting the lattice: `b.mapDomain Neg.neg` takes the value `b (-h)` at `h`. -/
private theorem mapDomain_neg_apply (b : (ι → ℤ) →₀ ℝ) (h : ι → ℤ) :
    b.mapDomain Neg.neg h = b (-h) :=
  mapDomain_equiv_apply (f := Equiv.neg (ι → ℤ)) b h

/-- The **conditional coefficients of a simultaneous autoregression**,
`c_h = (b_h + b_{-h} - ∑_s b_{s+h} b_s) / (1 + ∑_s b_s²)` for `h ≠ 0`, and `c_0 = 0`. -/
noncomputable def sarToCar (b : (ι → ℤ) →₀ ℝ) : (ι → ℤ) →₀ ℝ :=
  (1 + b.sum fun _ bs ↦ bs ^ 2)⁻¹ •
    ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b).erase 0

/-- Unfolds `sarToCar`. -/
theorem sarToCar_def (b : (ι → ℤ) →₀ ℝ) :
    sarToCar b = (1 + b.sum fun _ bs ↦ bs ^ 2)⁻¹ •
      ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b).erase 0 := (rfl)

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

/-- The pairing vanishes at the lattice point `0`. -/
@[simp]
theorem latticePairing_zero_left (u : ι → ℝ) : latticePairing 0 u = 0 := by
  simp [latticePairing_def]

/-- The pairing vanishes at zero frequency. -/
@[simp]
theorem latticePairing_zero_right (s : ι → ℤ) : latticePairing s 0 = 0 := by
  simp [latticePairing_def]

/-- A lattice point supported at one coordinate pairs with that frequency component. -/
@[simp]
theorem latticePairing_single_left [DecidableEq ι] (i : ι) (n : ℤ) (u : ι → ℝ) :
    latticePairing (Pi.single i n) u = (n : ℝ) * u i := by
  simp [latticePairing_def, Pi.single_apply, ite_mul]

/-- The pairing is odd in the lattice point. -/
@[simp]
theorem latticePairing_neg_left (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing (-s) u = -latticePairing s u := by
  simp [latticePairing_def]

/-- The pairing is odd in the frequency. -/
@[simp]
theorem latticePairing_neg_right (s : ι → ℤ) (u : ι → ℝ) :
    latticePairing s (-u) = -latticePairing s u := by
  simp [latticePairing_def]

/-- The pairing is additive in the lattice point. -/
theorem latticePairing_add_left (s s' : ι → ℤ) (u : ι → ℝ) :
    latticePairing (s + s') u = latticePairing s u + latticePairing s' u := by
  simp [latticePairing_def, add_mul, Finset.sum_add_distrib]

/-- The pairing is additive in the frequency. -/
theorem latticePairing_add_right (s : ι → ℤ) (u v : ι → ℝ) :
    latticePairing s (u + v) = latticePairing s u + latticePairing s v := by
  simp [latticePairing_def, mul_add, Finset.sum_add_distrib]

/-- The pairing of a difference of lattice points is the difference of the pairings. -/
theorem latticePairing_sub_left (s s' : ι → ℤ) (u : ι → ℝ) :
    latticePairing (s - s') u = latticePairing s u - latticePairing s' u := by
  simp [latticePairing_def, sub_mul]

/-- The pairing with a difference of frequencies is the difference of the pairings. -/
theorem latticePairing_sub_right (s : ι → ℤ) (u v : ι → ℝ) :
    latticePairing s (u - v) = latticePairing s u - latticePairing s v := by
  simp [latticePairing_def, mul_sub]

/-- The pairing is continuous in the frequency. -/
@[fun_prop]
theorem continuous_latticePairing (s : ι → ℤ) : Continuous (latticePairing s) := by
  have h : latticePairing s = fun u ↦ ∑ k, (s k : ℝ) * u k := funext (latticePairing_def s)
  rw [h]
  fun_prop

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
theorem sarSymbol_add_two_pi_mul_intCast (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) (n : ι → ℤ) :
    sarSymbol b (u + fun k ↦ 2 * Real.pi * n k) = sarSymbol b u := by
  rw [sarSymbol_def, sarSymbol_def]
  congr 1
  refine Finsupp.sum_congr fun s _ ↦ ?_
  have h : latticePairing s (fun k ↦ 2 * Real.pi * n k) =
      (∑ k, s k * n k : ℤ) * (2 * Real.pi) := by
    rw [latticePairing_def]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [latticePairing_add_right, h, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The conditional symbol has period `2π` in each coordinate. -/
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
the symbol of a conditional autoregression with the coefficients `b_h + b_{-h} - ∑_s b_{s+h} b_s`,
whose value at lag `0` is `2 b_0 - ∑_s b_s²`. -/
theorem sq_norm_sarSymbol (b : (ι → ℤ) →₀ ℝ) (u : ι → ℝ) :
    ‖sarSymbol b u‖ ^ 2 = carSymbol ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b) u := by
  set e : (ι → ℤ) → ℂ := fun s ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I) with he
  set L := linearCombination ℝ e
  -- `e (-s) = e s` evaluated at `-u`, so the reflected coefficients give the symbol at `-u`
  have hneg : sarSymbol b (-u) = 1 - L (b.mapDomain Neg.neg) := by
    rw [sarSymbol_eq_one_sub_linearCombination, linearCombination_mapDomain]
    congr 3
    funext s
    simp only [he, Function.comp_apply, latticePairing_neg_left, latticePairing_neg_right]
  -- `e s * e (-s') = e (s - s')`, so the product of the two combinations is the autocorrelation
  have hprod : L b * L (b.mapDomain Neg.neg) = L (latticeAutocorrelation b) := by
    let χ : Multiplicative (ι → ℤ) →* ℂ :=
      { toFun := fun s ↦ e s.toAdd
        map_one' := by simp [he]
        map_mul' := by
          intro s t
          simp [he, latticePairing_add_left, add_mul, Complex.exp_add] }
    simpa only [AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.coeff_ofCoeff,
      L, linearCombination_apply, latticeAutocorrelation] using!
      (map_mul (AddMonoidAlgebra.lift ℝ ℂ _ χ) (AddMonoidAlgebra.ofCoeff b)
        (AddMonoidAlgebra.ofCoeff (b.mapDomain Neg.neg))).symm
  have hnormsq : ‖sarSymbol b u‖ ^ 2 = (sarSymbol b u * sarSymbol b (-u)).re := by
    rw [← conj_sarSymbol, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc ‖sarSymbol b u‖ ^ 2 = ((1 - L b) * (1 - L (b.mapDomain Neg.neg))).re := by
        rw [hnormsq, hneg, sarSymbol_eq_one_sub_linearCombination]
    _ = (1 - (L b + L (b.mapDomain Neg.neg) - L b * L (b.mapDomain Neg.neg))).re := by
        congr 1
        ring
    _ = carSymbol ((b + b.mapDomain Neg.neg) - latticeAutocorrelation b) u := by
        rw [hprod, carSymbol_eq_one_sub_re_linearCombination, map_sub, map_add, Complex.sub_re,
          Complex.one_re]

/-- **The symbol identity.** For coefficients `b` with `b_0 = 0`, the symbol of the
simultaneous autoregression satisfies `|P(u)|² = (1 + ∑_s b_s²) P*(u)`, where `P*` is the symbol
of the conditional coefficients `sarToCar b`. -/
theorem sarSymbol_normSq_eq {b : (ι → ℤ) →₀ ℝ} (hb : b 0 = 0) (u : ι → ℝ) :
    ‖sarSymbol b u‖ ^ 2 = (1 + b.sum fun _ bs ↦ bs ^ 2) * carSymbol (sarToCar b) u := by
  classical
  set L := linearCombination ℝ fun s ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I)
  set B := b.sum fun _ bs ↦ bs ^ 2
  set g := (b + b.mapDomain Neg.neg) - latticeAutocorrelation b with hg
  have hg0 : g 0 = -B := by
    rw [hg, sub_apply, add_apply, mapDomain_neg_apply, neg_zero, hb,
      latticeAutocorrelation_apply_zero]
    ring
  have hsplit : L g = L (g.erase 0) + g 0 := by
    conv_lhs => rw [← erase_add_single 0 g]
    simp [L]
  have hB1 : 1 + B ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).ne'
  have hc : sarToCar b = (1 + B)⁻¹ • g.erase 0 := sarToCar_def b
  calc ‖sarSymbol b u‖ ^ 2 = 1 - (L (g.erase 0)).re + B := by
        rw [sq_norm_sarSymbol, ← hg, carSymbol_eq_one_sub_re_linearCombination, hsplit,
          Complex.add_re, hg0, Complex.ofReal_re]
        ring
    _ = (1 + B) * carSymbol (sarToCar b) u := by
        rw [carSymbol_eq_one_sub_re_linearCombination, hc, map_smul, Complex.smul_re, smul_eq_mul,
          mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hB1, one_mul]
        simp only [L]
        ring

/-- Over the period cube `[a, a + 2π]^ι`, the symbol `P*` of coefficients `c` integrates to
`(2π)^|ι| (1 - c_0)`: its mean is `1 - c_0`. -/
theorem integral_add_two_pi_carSymbol (c : (ι → ℤ) →₀ ℝ) (a : ℝ) :
    ∫ u in Set.univ.pi fun _ : ι ↦ Set.Icc a (a + 2 * Real.pi), carSymbol c u =
      (2 * Real.pi) ^ Fintype.card ι * (1 - c 0) := by
  classical
  set μ := volume.restrict (Set.univ.pi fun _ : ι ↦ Set.Icc a (a + 2 * Real.pi)) with hμ
  have hint : ∀ s : ι → ℤ,
      Integrable (fun u ↦ Complex.exp ((latticePairing s u : ℂ) * Complex.I)) μ := fun s ↦
    (by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  -- `sarSymbol c` is the linear combination of the characters with coefficients `single 0 1 - c`
  have hsar : ∀ u, sarSymbol c u = (Finsupp.single 0 1 - c).sum
      fun s a ↦ (a : ℂ) * Complex.exp ((latticePairing s u : ℂ) * Complex.I) := fun u ↦ by
    rw [sarSymbol_def, Finsupp.sum_sub_index (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp
  have hre : ∫ u, carSymbol c u ∂μ = (∫ u, sarSymbol c u ∂μ).re := by
    simp_rw [← re_sarSymbol, hsar]
    exact integral_re (integrable_finsetSum _ fun s _ ↦ (hint s).const_mul _)
  have hchar (s : ι → ℤ) :
      ∫ u in Set.univ.pi fun _ : ι ↦ Set.Icc a (a + 2 * Real.pi),
          Complex.exp ((latticePairing s u : ℂ) * Complex.I) =
        if s = 0 then (((2 * Real.pi) ^ Fintype.card ι : ℝ) : ℂ) else 0 := by
    simpa [Set.pi_univ_Icc, latticePairing_def, mul_comm] using
      integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I s a
  rw [hre]
  simp_rw [hsar, Finsupp.sum]
  rw [integral_finsetSum _ fun s _ ↦ (hint s).const_mul _]
  simp_rw [integral_const_mul, hμ, hchar, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finsupp.mem_support_iff]
  rw [sub_apply, single_eq_same]
  split_ifs with h
  · rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  · rw [of_not_not h, mul_zero, Complex.zero_re]

/-- Over the frequency cube `[-π, π]^ι`, the symbol `P*` of coefficients `c` integrates to
`(2π)^|ι| (1 - c_0)`: its mean is `1 - c_0`. -/
theorem integral_carSymbol (c : (ι → ℤ) →₀ ℝ) :
    ∫ u in Set.univ.pi fun _ : ι ↦ Set.Icc (-Real.pi) Real.pi, carSymbol c u =
      (2 * Real.pi) ^ Fintype.card ι * (1 - c 0) := by
  have h : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [h] using integral_add_two_pi_carSymbol c (-Real.pi)

/-- The symbol `P*` of coefficients `c` with `c_0 = 0` and without zeros is positive. -/
theorem carSymbol_pos {c : (ι → ℤ) →₀ ℝ} (hc0 : c 0 = 0) (hP : ∀ u, carSymbol c u ≠ 0)
    (u : ι → ℝ) : 0 < carSymbol c u := by
  rcases isPreconnected_univ.forall_lt_or_forall_lt (g := fun _ ↦ (0 : ℝ))
      (continuous_carSymbol c).continuousOn continuousOn_const (fun v _ ↦ hP v) with hneg | hpos
  · have hle := integral_nonpos
      (μ := volume.restrict (Set.univ.pi fun _ : ι ↦ Set.Icc (-Real.pi) Real.pi))
      fun v ↦ (hneg v trivial).le
    rw [integral_carSymbol, hc0, sub_zero, mul_one] at hle
    exact absurd hle (pow_pos Real.two_pi_pos _).not_ge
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

/-- Reflection invariance makes the normalized outer factor equal to its conjugate. -/
private theorem exists_real_polynomial_fejerRiesz (n : ℕ) (a : ℤ → ℂ)
    (hnonneg : ∀ z : Circle, 0 ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k)
    (hne : ∃ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k ≠ 0)
    (heven : ∀ z : Circle, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (↑(z⁻¹) : ℂ) ^ k =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k) :
    ∃ r : ℝ[X], r.coeff 0 ≠ 0 ∧ ∀ z : Circle,
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, a k * (z : ℂ) ^ k =
        ((‖(r.map (algebraMap ℝ ℂ)).eval (z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨q, ⟨hq1, hq2, hq3, hq4⟩, huniq⟩ := existsUnique_polynomial_fejerRiesz n a hnonneg hne
  have hev : ∀ w, (q.map (starRingEnd ℂ)).eval w = conj (q.eval (conj w)) := fun w ↦ by
    rw [eval_map, ← eval₂_at_apply, Complex.conj_conj]
  have hreal : q.map (starRingEnd ℂ) = q := by
    refine huniq _ ⟨natDegree_map_le.trans hq1, fun w hw ↦ ?_, ?_, fun z ↦ ?_⟩
    · rw [hev]
      exact (_root_.map_ne_zero _).2 (hq2 _ (by rwa [Complex.norm_conj]))
    · rw [coeff_map, Complex.conj_eq_iff_im.2 (Complex.pos_iff.1 hq3).2.symm]
      exact hq3
    · rw [hev, Complex.norm_conj, ← Circle.coe_inv_eq_conj, ← hq4, heven]
  obtain ⟨r, hr⟩ := exists_map_of_map_conj_eq hreal
  refine ⟨r, fun h ↦ hq3.ne' ?_, fun z ↦ ?_⟩
  · rw [← hr, coeff_map, h, map_zero]
  · rw [hr, hq4]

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
  obtain ⟨r, hr0, hr⟩ := exists_real_polynomial_fejerRiesz N
    (fun k ↦ (if k = 0 then 1 else 0) - ((c fun _ ↦ k : ℂ) + c fun _ ↦ -k) / 2)
    (fun z ↦ by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hsum]
      exact Complex.zero_le_real.2 (hnonneg _))
    ⟨Circle.exp (v default), by rw [hsum]; exact Complex.ofReal_ne_zero.2 hv⟩
    (fun z ↦ by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [← Circle.exp_neg, hsum, hsum, ← Pi.neg_def, carSymbol_neg_right])
  refine ⟨r, hr0, fun u ↦ ?_⟩
  rw [eq_const_of_unique u]
  exact_mod_cast (hsum _).symm.trans (hr _)

/-- **On `ℤ` every conditional autoregression is a simultaneous one.** In dimension one, for
coefficients `c` with `c_0 = 0` whose symbol `P*` has no zero and for `σ² > 0`, there are
coefficients `b`, supported on positive lags, and `τ² > 0` such that the symbol `P` of `b` has no
zero and `σ² / P* = τ² / |P|²`. -/
theorem exists_sar_eq_car_of_dim_one (c : (ι → ℤ) →₀ ℝ) (hc0 : c 0 = 0)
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
