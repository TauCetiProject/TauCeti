/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.FormalSeries.Admissible
import TauCeti.Examples.NumberTheory.NahmSeries.FormalSeries.ShiftRatio

/-!
# Plethystic coefficients of the formal Nahm series for `A = 0` and `A = 1`

In rank one the formal Nahm series are `1 / (t; q)_∞` for `A = 0` and `(q t; q)_∞` for `A = 1`. So
their only nonzero plethystic coefficients are `L_1 = -1` and `L_1 = q`. This file derives these
values, for the zero and the identity matrix of any size, from the shift ratios. It also gives a
power series over `ℚ(q)` that is not admissible.

## Main results

* `TauCeti.Examples.plethysticCoeff_formalNahmSeries_zero`,
  `TauCeti.Examples.plethysticCoeff_formalNahmSeries_one`: the plethystic coefficients at the
  unit vector `e_j` are `-1` for `A = 0` and `q` for `A = 1`.
* `TauCeti.Examples.not_isPlethysticAdmissible_ratFunc`: `1 + t / (1 + q)` is not admissible.
-/

public section

open Finsupp MvPowerSeries

namespace TauCeti.Examples

section UnitVector

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R] {ψ : ℕ+ →* (R →+* R)} {q : Rˣ}

/-- For `A = 0` the plethystic coefficient at the unit vector `e_j` is `-1`. -/
theorem plethysticCoeff_formalNahmSeries_zero (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (hq : IsUnit (1 - (q : R))) (j : ι) :
    plethysticCoeff ψ (q : R) (formalNahmSeries (0 : Matrix ι ι ℤ) q) (single j 1) = -1 := by
  classical
  have h := Matrix.isSymm_zero.geom_sum_mul_plethysticCoeff_formalNahmSeries hψ hq j (single j 1)
  rw [nahmShiftRatio_isSymm_zero_single, X_def,
    plethysticLog_one_sub_monomial ψ (by simp) (by simp)] at h
  simpa using h

/-- For `A = 1` the plethystic coefficient at the unit vector `e_j` is `q`. -/
theorem plethysticCoeff_formalNahmSeries_one [DecidableEq ι]
    (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (hq : IsUnit (1 - (q : R))) (j : ι) :
    plethysticCoeff ψ (q : R) (formalNahmSeries (1 : Matrix ι ι ℤ) q) (single j 1) = q := by
  have h := Matrix.isSymm_one.geom_sum_mul_plethysticCoeff_formalNahmSeries hψ hq j (single j 1)
  have hR := nahmShiftRatio_isSymm_one_single_mul q j
  have h0 : constantCoeff (monomial (single j 1) (q : R)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial_ne (single_ne_zero.2 one_ne_zero).symm]
  have hX : (1 - C (q : R) * X j : MvPowerSeries ι R) = 1 - monomial (single j 1) (q : R) := by
    rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [hX] at hR
  have hlog := congrArg (plethysticLog ψ) hR
  rw [plethysticLog_mul ψ (Matrix.IsSymm.constantCoeff_nahmShiftRatio _ q _) (by simp [h0]),
    plethysticLog_one_sub_monomial ψ (by simp) hψ, plethysticLog_one, add_neg_eq_zero] at hlog
  rw [hlog] at h
  simpa using h

end UnitVector

/-- The series `1 + t / (1 + q)` over `ℚ(q)` is not admissible: its first plethystic coefficient
`(q - 1) / (1 + q)` has a pole at `q = -1`. -/
theorem not_isPlethysticAdmissible_ratFunc {q : (RatFunc ℚ)ˣ} (hq : (q : RatFunc ℚ) = RatFunc.X) :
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
