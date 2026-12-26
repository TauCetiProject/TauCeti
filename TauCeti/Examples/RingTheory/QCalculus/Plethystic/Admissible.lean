/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.QCalculus.Plethystic.Admissible

/-!
# A power series that is not admissible

The plethystic coefficients of a power series with constant coefficient `1` over `ℚ(q)` are rational
functions. This file gives a series for which the first of them is not a Laurent polynomial.

## Main results

* `TauCeti.Examples.not_isPlethysticAdmissible_one_add_monomial_ratFunc`: `1 + t / (1 + q)` is not
  admissible.
-/

public section

open Finsupp MvPowerSeries

namespace TauCeti.Examples

/-- The series `1 + t / (1 + q)` over `ℚ(q)` is not admissible: its first plethystic coefficient
`(q - 1) / (1 + q)` has a pole at `q = -1`. -/
theorem not_isPlethysticAdmissible_one_add_monomial_ratFunc {q : (RatFunc ℚ)ˣ}
    (hq : (q : RatFunc ℚ) = RatFunc.X) :
    ¬ IsPlethysticAdmissible (RatFunc.expandMonoidHom ℚ) q
      (1 + monomial (single () 1) (1 + (q : RatFunc ℚ))⁻¹) := by
  classical
  intro h
  have hq0 : (1 + (q : RatFunc ℚ)) ≠ 0 := by
    rw [hq, ← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial ℚ) _), ← map_add]
    exact RatFunc.algebraMap_ne_zero (by simpa [add_comm] using Polynomial.X_add_C_ne_zero (1 : ℚ))
  obtain ⟨p, hp⟩ := h.plethysticCoeff_mem (single () 1)
  rw [plethysticCoeff_def, coeff_plethysticLog_eq_coeff _ h.constantCoeff_eq_one (by simp)
    fun k hk ↦ ?_] at hp
  · obtain ⟨a, f, hf⟩ := p.exists_T_pow
    -- Clear the denominators to get an equation in `ℚ(q)`.
    have h1 : Polynomial.aeval (q : RatFunc ℚ) f * (1 + q) = (q - 1) * (q : RatFunc ℚ) ^ a := by
      have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) q) hf
      rw [map_mul, LaurentPolynomial.eval₂_toLaurent, hp, LaurentPolynomial.eval₂_T, map_add,
        coeff_monomial_same, coeff_one, ite_eq_right (by simp), zero_add, zpow_natCast,
        Units.val_pow_eq_pow_val] at h
      rw [Polynomial.aeval_def, Subsingleton.elim (algebraMap ℤ (RatFunc ℚ)) (Int.castRingHom _), h,
        mul_right_comm, inv_mul_cancel_right₀ hq0]
    -- It holds between polynomials. Put `X = -1`.
    have hpoly : Polynomial.aeval (Polynomial.X : Polynomial ℚ) f * (1 + Polynomial.X) =
        (Polynomial.X - 1) * Polynomial.X ^ a := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [map_mul, map_add, map_sub, map_one, map_pow, ← Polynomial.aeval_algebraMap_apply,
        RatFunc.algebraMap_X, ← hq] using h1
    have heval := congrArg (Polynomial.eval (-1)) hpoly
    norm_num at heval
  · obtain rfl : k = 0 := (Finsupp.degree_eq_zero_iff k).1 (by simpa using degree_strictMono hk)
    simp

end TauCeti.Examples
