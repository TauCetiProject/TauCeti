/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.Basic

/-!
# Exponential scales for theta couplings

In a scaled theta expansion the coupling exponent is multiplied by `ϖ ^ (p + 1) / p`.
At inert and ramified primes, multiplying this scalar by the modulus of the coupling
congruence brings its norm to `p ^ (-(p - 1)⁻¹)`, the threshold for coefficientwise
integrality of the formal exponential of a series with zero constant term.

Two exponents congruent modulo this modulus therefore give the same normal form up to an
integral factor, since the exponential of their scaled difference is integral.
The normalization is that of `New.Parameters.norm_pow_succ_div_mul_piPrimeInt` in
`grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean (`72fead1`).
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K]

/-- The theta exponent scalar multiplied by a modulus has valuation
`(p + 1) * r - 1 + v` when the scale and modulus have valuations `r` and `v`. -/
theorem norm_pow_succ_div_mul_eq_rpow {ϖ π : K} {r v : ℝ}
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-r)) (hπ : ‖π‖ = (p : ℝ) ^ (-v)) :
    ‖ϖ ^ (p + 1) / (p : K) * π‖ = (p : ℝ) ^ (1 - ((p : ℝ) + 1) * r - v) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_div, norm_pow, hϖ, hπ, norm_natCast_p, div_inv_eq_mul,
    ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add_one hp.ne',
    ← Real.rpow_add hp]
  push_cast
  congr 1
  ring

/-- At an inert prime the scale has valuation `1 / (p² - 1)` and the congruence modulus is `p`.
The scaled congruence is exactly at the formal exponential integrality threshold. -/
theorem norm_pow_succ_div_mul_prime_eq_rpow {ϖ : K}
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) ^ 2 - 1)))) :
    ‖ϖ ^ (p + 1) / (p : K) * (p : K)‖ = (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hfactor : ((p : ℝ) ^ 2 - 1) = ((p : ℝ) - 1) * ((p : ℝ) + 1) := by ring
  rw [norm_pow_succ_div_mul_eq_rpow hϖ (by rw [Real.rpow_neg_one, norm_natCast_p]), hfactor]
  congr 1
  field_simp
  ring

/-- At a ramified prime the scale has valuation `1 / (2(p - 1))` and the congruence
modulus has valuation `1/2`. The scaled congruence reaches the same threshold as at an inert
prime. -/
theorem norm_pow_succ_div_mul_eq_rpow_of_norm_eq_rpow_neg_half {ϖ π : K}
    (hϖ : ‖ϖ‖ = (p : ℝ) ^ (-(1 / (2 * ((p : ℝ) - 1)))))
    (hπ : ‖π‖ = (p : ℝ) ^ (-(1 / 2 : ℝ))) :
    ‖ϖ ^ (p + 1) / (p : K) * π‖ = (p : ℝ) ^ (-((p : ℝ) - 1)⁻¹) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [norm_pow_succ_div_mul_eq_rpow hϖ hπ]
  congr 1
  field_simp
  ring

end TauCeti
