/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Stability.Polynomial
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Error
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOneReverse

/-!
# Stability functions that are Padé approximants of the exponential

The numerator `P` and the denominator `Q` of the stability function of a tableau `(A, b, c)` satisfy
`P = Q * (1 + ∑ j, (bᵀ A ^ j 𝟙) X ^ (j + 1))` as power series. If `bᵀ A ^ j 𝟙 = 1 / (j + 1)!` for
`j < p`, which are the conditions of the tall trees for order `p`, then `P - exp * Q` is divisible
by `X ^ (p + 1)`. By the uniqueness of the Padé pair, `P` and `Q` are the numerator and the
denominator of the `[k/m]` Padé approximant if in addition `deg P ≤ k`, `deg Q ≤ m` and
`p = k + m`.

## Main results

* `TauCeti.ButcherTableau.coe_stabNum`: the identity between `P` and `Q`.
* `TauCeti.ButcherTableau.X_pow_dvd_stabNum_sub_exp_mul_stabDen`: the order condition.
* `TauCeti.ButcherTableau.stabNum_eq_padeNum_and_stabDen_eq_padeDen`: the criterion for the Padé
  approximants.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Section IV.3.
-/

public section

open Matrix Polynomial

namespace TauCeti.ButcherTableau

variable {s : ℕ} (T : ButcherTableau s)

/-- The numerator of the stability function is the denominator times the power series
`1 + ∑ k, (bᵀ A ^ k 𝟙) X ^ (k + 1)`. -/
theorem coe_stabNum :
    (T.stabNum : PowerSeries ℂ) = (T.stabDen : PowerSeries ℂ) * (1 + PowerSeries.X *
      PowerSeries.mk fun k ↦ ((T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) : ℝ) : ℂ)) := by
  have h := congrArg (PowerSeries.map Complex.ofRealHom)
    (coe_charpolyRev_add_vecMulVec T.A 1 (-T.b))
  rw [vecMulVec_neg, ← sub_eq_add_neg, ← realStabNum_def, map_mul, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe, ← stabNum_eq_map_realStabNum,
    ← stabDen_eq_map_charpolyRev] at h
  rw [h]
  congr 1
  ext k
  cases k <;> simp [Pi.one_def, PowerSeries.coeff_one]

variable {T}

/-- If `bᵀ A ^ k 𝟙 = 1 / (k + 1)!` for `k < p`, then `X ^ (p + 1)` divides `P - exp * Q` for the
numerator `P` and the denominator `Q` of the stability function. -/
theorem X_pow_dvd_stabNum_sub_exp_mul_stabDen {p : ℕ}
    (h : ∀ k < p, T.b ⬝ᵥ (T.A ^ k *ᵥ fun _ ↦ 1) = 1 / (k + 1).factorial) :
    PowerSeries.X ^ (p + 1) ∣
      (T.stabNum : PowerSeries ℂ) - PowerSeries.exp ℂ * (T.stabDen : PowerSeries ℂ) := by
  rw [coe_stabNum, mul_comm (PowerSeries.exp ℂ), ← mul_sub]
  refine Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_) _
  cases j with
  | zero => simp
  | succ k => simp [h k (by omega), PowerSeries.coeff_exp, PowerSeries.coeff_one]

/-- **Padé stability functions.** If the numerator and the denominator of the stability function
have degrees at most `k` and `m`, and `bᵀ A ^ j 𝟙 = 1 / (j + 1)!` for `j < k + m`, then they are
the numerator and the denominator of the `[k/m]` Padé approximant of the exponential. -/
theorem stabNum_eq_padeNum_and_stabDen_eq_padeDen {k m : ℕ} (hP : T.stabNum.natDegree ≤ k)
    (hQ : T.stabDen.natDegree ≤ m)
    (h : ∀ j < k + m, T.b ⬝ᵥ (T.A ^ j *ᵥ fun _ ↦ 1) = 1 / (j + 1).factorial) :
    T.stabNum = padeNum k m ∧ T.stabDen = padeDen k m := by
  simpa using eq_C_mul_padeNum_and_eq_C_mul_padeDen hP hQ (X_pow_dvd_stabNum_sub_exp_mul_stabDen h)

end TauCeti.ButcherTableau
