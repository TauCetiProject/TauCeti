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
values, for the zero and the identity matrix of any size, from the shift ratios.

## Main results

* `TauCeti.Examples.plethysticCoeff_formalNahmSeries_zero_single`,
  `TauCeti.Examples.plethysticCoeff_formalNahmSeries_one_single`: the plethystic coefficients at the
  unit vector `e_j` are `-1` for `A = 0` and `q` for `A = 1`.
-/

public section

open Finsupp MvPowerSeries

namespace TauCeti.Examples

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R] {ψ : ℕ+ →* (R →+* R)} {q : Rˣ}

/-- For `A = 0` the plethystic coefficient at the unit vector `e_j` is `-1`. -/
theorem plethysticCoeff_formalNahmSeries_zero_single (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (hq : IsUnit (1 - (q : R))) (j : ι) :
    plethysticCoeff ψ (q : R) (formalNahmSeries (0 : Matrix ι ι ℤ) q) (single j 1) = -1 := by
  classical
  have h := Matrix.isSymm_zero.geom_sum_mul_plethysticCoeff_formalNahmSeries hψ hq j (single j 1)
  rw [nahmShiftRatio_isSymm_zero_single, X_def,
    plethysticLog_one_sub_monomial ψ (by simp) (by simp)] at h
  simpa using h

/-- For `A = 1` the plethystic coefficient at the unit vector `e_j` is `q`. -/
theorem plethysticCoeff_formalNahmSeries_one_single [DecidableEq ι]
    (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (hq : IsUnit (1 - (q : R))) (j : ι) :
    plethysticCoeff ψ (q : R) (formalNahmSeries (1 : Matrix ι ι ℤ) q) (single j 1) = q := by
  have h := Matrix.isSymm_one.geom_sum_mul_plethysticCoeff_formalNahmSeries hψ hq j (single j 1)
  have hR := nahmShiftRatio_isSymm_one_single_mul q j
  have hX : (1 - C (q : R) * X j : MvPowerSeries ι R) = 1 - monomial (single j 1) (q : R) := by
    rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [hX] at hR
  have hc := Matrix.isSymm_one.constantCoeff_nahmShiftRatio q (Pi.single j 1)
  have hlog := congrArg (plethysticLog ψ) hR
  rw [plethysticLog_mul ψ hc (by simpa [hc] using congrArg constantCoeff hR),
    plethysticLog_one_sub_monomial ψ (by simp) hψ, plethysticLog_one, add_neg_eq_zero] at hlog
  rw [hlog] at h
  simpa using h

end TauCeti.Examples
