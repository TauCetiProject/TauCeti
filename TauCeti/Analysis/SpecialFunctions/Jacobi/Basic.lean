/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff

/-!
# The Jacobi function

`Complex.jacobiFunction` uses Pfaff’s transformation to evaluate the Gauss hypergeometric
expression on the nonpositive real axis using `Complex.regularizedGaussHGFun` inside the unit disc.
`Complex.jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun` recovers the untransformed series
using `Complex.regularizedGaussHGFun_pfaff`.
`Complex.jacobiFunction_zero` gives its normalization at the origin away from the lower-parameter
poles.
-/

public section

namespace Complex

/-- The Jacobi function `φ_λ^{(α,β)}(t)` (DLMF 15.9.11). For `z = -sinh² t`, Pfaff’s
transformation (DLMF 15.8.1) replaces `z` by `z / (z - 1) ∈ [0, 1)` and the second upper
parameter `b` by `c - b`, with prefactor `(1 - z)^(-a)`. The ordinary function is recovered
from the regularized series by multiplying by `Γ(c)`, giving the junk value `0` at its poles.

This adapts Bastiaan J. Braams’s lean-DLMF `jacobiFunction` to a real radius, using Pfaff’s
transformation to bring the argument inside the unit disc. -/
noncomputable def jacobiFunction (α β lam : ℂ) (t : ℝ) : ℂ :=
  let a := (α + β + 1 + Complex.I * lam) / 2
  let b := (α + β + 1 - Complex.I * lam) / 2
  let c := α + 1
  let z := -(Real.sinh t : ℂ) ^ 2
  (1 - z) ^ (-a) * (Complex.Gamma c * Complex.regularizedGaussHGFun a (c - b) c (z / (z - 1)))

/-- The value of the Jacobi function at a real radius in the Pfaff-transformed form
(DLMF 15.8.1 and 15.9.11). -/
theorem jacobiFunction_def (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t =
      (1 - (-(Real.sinh t : ℂ) ^ 2)) ^ (-((α + β + 1 + I * lam) / 2)) *
        (Gamma (α + 1) * regularizedGaussHGFun
          ((α + β + 1 + I * lam) / 2) (α + 1 - (α + β + 1 - I * lam) / 2)
          (α + 1) ((-(Real.sinh t : ℂ) ^ 2) / ((-(Real.sinh t : ℂ) ^ 2) - 1))) :=
  by rfl

/-- The Jacobi function in the untransformed form of DLMF 15.9.11, when its argument
lies in the open unit disc. -/
theorem jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun (α β lam : ℂ) {t : ℝ}
    (ht : ‖(Real.sinh t : ℂ) ^ 2‖ < 1) :
    jacobiFunction α β lam t = Gamma (α + 1) * regularizedGaussHGFun
      ((α + β + 1 + I * lam) / 2) ((α + β + 1 - I * lam) / 2) (α + 1)
      (-(Real.sinh t : ℂ) ^ 2) := by
  have hz : ‖-Real.sinh t ^ 2‖ < 1 := by
    simpa only [norm_neg, ← ofReal_pow, norm_real] using ht
  have htHalf : -Real.sinh t ^ 2 < 1 / 2 := by linarith [sq_nonneg (Real.sinh t)]
  have hw := Real.norm_div_sub_one_lt_one_of_lt_half htHalf
  have hpf := regularizedGaussHGFun_pfaff ((α + β + 1 + I * lam) / 2)
    ((α + β + 1 - I * lam) / 2) (α + 1) hz hw
  simp only [ofReal_neg, ofReal_pow] at hpf
  rw [hpf, jacobiFunction_def, mul_left_comm]

/-- The Jacobi function is normalized to `1` at the origin when `α + 1` is not a Gamma pole.
The proof adapts lean-SFVK’s `SFVK.RankOne.jacobiFunction_zero`. -/
@[simp]
theorem jacobiFunction_zero (α β lam : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) :
    jacobiFunction α β lam 0 = 1 := by
  have hGamma : Complex.Gamma (α + 1) ≠ 0 := Complex.Gamma_ne_zero hα
  rw [jacobiFunction_def]
  simp only [Real.sinh_zero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0),
    neg_zero, sub_zero, Complex.one_cpow, zero_div, Complex.regularizedGaussHGFun_zero,
    one_mul, mul_inv_cancel₀ hGamma]

end Complex
