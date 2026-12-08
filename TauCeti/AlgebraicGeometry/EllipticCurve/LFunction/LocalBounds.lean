/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import Mathlib.Analysis.Complex.Norm
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# Local coefficient bounds for Weierstrass L-functions

Over a discrete valuation ring with finite residue field of order `q`, the inverse local
polynomial has coefficients bounded by `(m + 1) q^{m/2}`. This follows by expanding the two
geometric series supplied by `WeierstrassCurve.exists_map_localPolynomial_eq_mul`.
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

/-- **The local coefficient bound.** Over a discrete valuation ring whose residue field is finite of
order `q`, the `m`-th coefficient of the local power series `1 / f(T)` of a Weierstrass curve has
absolute value at most `(m + 1) q^{m/2}`. -/
theorem abs_coeff_localPowerSeries_le (m : ℕ) :
    |((PowerSeries.coeff m (W.localPowerSeries R) : ℤ) : ℝ)| ≤
      (m + 1) * √(Nat.card (IsLocalRing.ResidueField R)) ^ m := by
  obtain ⟨α, β, hα, hβ, hf⟩ := W.exists_map_localPolynomial_eq_mul R
  have hinv : PowerSeries.map (Int.castRingHom ℂ) (W.localPowerSeries R) *
      ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) = 1 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ))
      (PowerSeries.invOfUnit_mul (W.localPolynomial R : PowerSeries ℤ) 1 ?_)
    · rwa [map_mul, map_one, ← Polynomial.polynomial_map_coe, hf, Polynomial.coe_mul,
        Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X] at h
    · have h0 := congrArg (Polynomial.eval 0) hf
      simp only [eval_map, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero,
        sub_zero, mul_one, eval₂_at_zero, eq_intCast] at h0
      rw [Polynomial.constantCoeff_coe, Units.val_one]
      exact_mod_cast h0
  have hc := congrArg (PowerSeries.coeff m)
    (TauCeti.powerSeries_eq_mk_pow_mul_mk_pow_of_mul_eq_one hinv)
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
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) m), ← pow_mul, mul_comm m, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hs]
    exact_mod_cast W.abs_coeff_localPowerSeries_le R m
  · rw [localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq,
      ArithmeticFunction.ofPowerSeries_apply hq, Function.extend_apply' _ _ _ (by simpa using hn),
      Function.extend_apply' _ _ _ (by simpa using hn)]
    simp


end WeierstrassCurve
