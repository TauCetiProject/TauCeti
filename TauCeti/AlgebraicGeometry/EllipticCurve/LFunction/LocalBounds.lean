/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial.Basic
import Mathlib.Analysis.Complex.Norm
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Local coefficient bounds for Weierstrass L-functions

Over a discrete valuation ring with finite residue field of order `q`, the inverse local
polynomial has coefficients bounded by `(m + 1) q^{m/2}`. The local polynomial factors over `ℂ` as
`(1 - α T)(1 - β T)` with `|α|, |β| ≤ √q` (`WeierstrassCurve.exists_map_localPolynomial_eq_mul`), so
its inverse is the product of the two geometric series in `α T` and `β T`
(`WeierstrassCurve.map_localPowerSeries_eq_mk_pow_mul_mk_pow`), whose coefficients are bounded
termwise.
The resulting bound on the local Euler factor uses the coefficients of `(1 - q⁻ˢ)⁻²`,
the local factor of the squared Dedekind zeta function at a prime ideal of norm `q`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.1.1 and Appendix C, §16.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., §2.6.
-/

public section

namespace WeierstrassCurve

open Polynomial

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
  [Finite (IsLocalRing.ResidueField R)]

omit [Finite (IsLocalRing.ResidueField R)] in
/-- **The local power series is a product of two geometric series.** If the local polynomial of a
Weierstrass curve factors over `ℂ` as `(1 - α T)(1 - β T)`, then its inverse, the local power
series `1 / f(T)`, is `(∑ αⁿ Tⁿ)(∑ βⁿ Tⁿ)`. -/
theorem map_localPowerSeries_eq_mk_pow_mul_mk_pow {α β : ℂ}
    (hf : (W.localPolynomial R).map (Int.castRingHom ℂ) = (1 - C α * X) * (1 - C β * X)) :
    PowerSeries.map (Int.castRingHom ℂ) (W.localPowerSeries R) =
      PowerSeries.mk (fun n ↦ α ^ n) * PowerSeries.mk (fun n ↦ β ^ n) := by
  refine TauCeti.powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one ?_
  have h := congrArg (PowerSeries.map (Int.castRingHom ℂ))
    (PowerSeries.invOfUnit_mul (W.localPolynomial R : PowerSeries ℤ) 1 ?_)
  · rw [map_mul, map_one, ← Polynomial.polynomial_map_coe, hf] at h
    simpa [localPowerSeries] using h
  · have h0 := congrArg (Polynomial.eval 0) hf
    simp only [eval_map, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero,
      sub_zero, mul_one, eval₂_at_zero, eq_intCast] at h0
    rw [Polynomial.constantCoeff_coe, Units.val_one]
    exact_mod_cast h0

/-- **The local coefficient bound.** Over a discrete valuation ring whose residue field is finite of
order `q`, the `m`-th coefficient of the local power series `1 / f(T)` of a Weierstrass curve has
absolute value at most `(m + 1) q^{m/2}`. -/
theorem abs_coeff_localPowerSeries_le (m : ℕ) :
    |((PowerSeries.coeff m (W.localPowerSeries R) : ℤ) : ℝ)| ≤
      (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul R
  have hc := congrArg (PowerSeries.coeff m) (W.map_localPowerSeries_eq_mk_pow_mul_mk_pow R hf)
  rw [PowerSeries.coeff_map, eq_intCast, PowerSeries.coeff_mul] at hc
  simp only [PowerSeries.coeff_mk] at hc
  rw [← Complex.norm_intCast, hc]
  calc ‖∑ p ∈ Finset.antidiagonal m, α ^ p.1 * β ^ p.2‖
      ≤ ∑ _p ∈ Finset.antidiagonal m, √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        rw [← Finset.mem_antidiagonal.mp hp, pow_add, norm_mul, norm_pow, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα _)
          (pow_le_pow_left₀ (norm_nonneg _) hβ _) (by positivity) (by positivity)
    _ = (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring

/-- The local Euler factor is dominated by `√n` times the factor `(1 - q⁻ˢ)⁻²`, with
`q` the residue-field order. At a prime ideal of norm `q`, this is the local factor of
the squared Dedekind zeta function `ζ_K(s)²`. -/
theorem norm_localEulerFactor_le (n : ℕ) :
    ‖W.localEulerFactor R n‖ ≤
      √n * ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (PowerSeries.mk fun m ↦ (m + 1 : ℝ)) n := by
  have hq : 1 < Nat.card (IsLocalRing.ResidueField R) := Finite.one_lt_card
  by_cases hn : ∃ m, Nat.card (IsLocalRing.ResidueField R) ^ m = n
  · obtain ⟨m, rfl⟩ := hn
    rw [localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_pow hq,
      ArithmeticFunction.ofPowerSeries_apply_pow hq, PowerSeries.coeff_mk, Int.norm_eq_abs,
      Nat.cast_pow, mul_comm]
    have hs : √((Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ m) =
        √(Nat.card (IsLocalRing.ResidueField R) : ℝ) ^ m := by
      simpa only [Real.sqrt_eq_rpow] using
        (Real.rpow_pow_comm (Nat.cast_nonneg (Nat.card (IsLocalRing.ResidueField R)))
          (1 / 2) m).symm
    rw [hs]
    exact_mod_cast W.abs_coeff_localPowerSeries_le R m
  · rw [localEulerFactor,
      ArithmeticFunction.ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq hq _ hn,
      ArithmeticFunction.ofPowerSeries_apply_eq_zero_of_not_exists_pow_eq hq _ hn]
    simp


end WeierstrassCurve
