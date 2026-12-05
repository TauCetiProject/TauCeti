/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Continuation
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff

/-!
# The Jacobi function

`Complex.jacobiFunction` uses Pfaff’s transformation to evaluate the Gauss hypergeometric
expression on the nonpositive real axis using `Complex.regularizedGaussHGFun` inside the unit disc.
`Complex.jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun` recovers the untransformed series
using `Complex.regularizedGaussHGFun_pfaff`.
`Complex.jacobiFunction_eq_Gamma_mul_mellinBarnesRegularizedGaussHGFun` recovers the
principal-branch expression (using the Gauss value at the origin) via
`Complex.mellinBarnesRegularizedGaussHGFun_eq_pfaff`.
`Complex.jacobiFunction_zero` gives its normalization at the origin away from the lower-parameter
poles.

The Pfaff-transformed expression continues `𝐅(a, b; c; ·)` to the half-plane `re z < 1/2`, which
contains every `-sinh² t` (`Complex.re_neg_ofReal_sinh_sq_lt_one_half`); there it is symmetric in
the two upper parameters (`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm`). This
gives the evenness `φ_{-λ} = φ_λ` in the spectral parameter (`Complex.jacobiFunction_neg_spectral`),
alongside the evenness `φ_λ(-t) = φ_λ(t)` in the radius (`Complex.jacobiFunction_neg`), the trivial
spherical functions `φ_{±iρ} ≡ 1` (`Complex.jacobiFunction_I_mul_rho`,
`Complex.jacobiFunction_neg_I_mul_rho`), and holomorphy in `λ`
(`Complex.differentiable_jacobiFunction`).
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
  have hw : ‖(-Real.sinh t ^ 2) / ((-Real.sinh t ^ 2) - 1)‖ < 1 := by
    simpa only [← ofReal_one, ← ofReal_sub, ← ofReal_div, norm_real] using
      norm_div_sub_one_lt_one_of_re_lt_half (z := ((-Real.sinh t ^ 2 : ℝ) : ℂ))
        (by rwa [ofReal_re])
  have hpf := regularizedGaussHGFun_pfaff ((α + β + 1 + I * lam) / 2)
    ((α + β + 1 - I * lam) / 2) (α + 1) hz hw
  simp only [ofReal_neg, ofReal_pow] at hpf
  rw [hpf, jacobiFunction_def, mul_left_comm]

/-- The principal-branch expression of DLMF 15.9.11 at any real radius when neither
upper parameter is a Gamma pole. Use the Gauss value at zero, where the Mellin–Barnes
contour formula does not apply. -/
theorem jacobiFunction_eq_Gamma_mul_mellinBarnesRegularizedGaussHGFun
    (α β lam : ℂ) (t : ℝ)
    (ha : ∀ k : ℕ, (α + β + 1 + I * lam) / 2 ≠ -k)
    (hb : ∀ k : ℕ, (α + β + 1 - I * lam) / 2 ≠ -k) :
    jacobiFunction α β lam t = Gamma (α + 1) *
      (if t = 0 then (Gamma (α + 1))⁻¹ else mellinBarnesRegularizedGaussHGFun
        ((α + β + 1 + I * lam) / 2) ((α + β + 1 - I * lam) / 2) (α + 1)
        (-(Real.sinh t : ℂ) ^ 2)) := by
  by_cases ht : t = 0
  · subst t
    simp only [jacobiFunction_def, Real.sinh_zero, ofReal_zero, zero_pow (by decide : 2 ≠ 0),
      neg_zero, sub_zero, one_cpow, zero_div, regularizedGaussHGFun_zero, one_mul, ite_true]
  rw [ite_eq_right ht]
  have hs : Real.sinh t ≠ 0 := Iff.mpr Real.sinh_ne_zero ht
  have hz : (-(Real.sinh t : ℂ) ^ 2).re < 0 := by
    simpa only [← ofReal_pow, ← ofReal_neg, ofReal_re, neg_lt_zero] using sq_pos_of_ne_zero hs
  rw [mellinBarnesRegularizedGaussHGFun_eq_pfaff (α + 1) ha hb hz, jacobiFunction_def,
    mul_left_comm]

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

/-- The Jacobi function is even in the radius: `φ_λ(-t) = φ_λ(t)`. -/
@[simp]
theorem jacobiFunction_neg (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam (-t) = jacobiFunction α β lam t := by
  simp only [jacobiFunction_def, Real.sinh_neg, ofReal_neg, neg_sq]

/-- The point `-sinh² t` lies in the half-plane `re z < 1/2` on which Pfaff’s transformation
continues the Gauss series. -/
theorem re_neg_ofReal_sinh_sq_lt_one_half (t : ℝ) : (-(Real.sinh t : ℂ) ^ 2).re < 1 / 2 := by
  rw [← ofReal_pow, ← ofReal_neg, ofReal_re]
  linarith [sq_nonneg (Real.sinh t)]

/-- **Evenness in the spectral parameter**: `φ_{-λ} = φ_λ`, for all complex `α`, `β`, `λ`. -/
@[simp]
theorem jacobiFunction_neg_spectral (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β (-lam) t = jacobiFunction α β lam t := by
  -- Changing the sign of `λ` exchanges the two upper parameters `(ρ ± iλ)/2`.
  rw [jacobiFunction_def, jacobiFunction_def, mul_left_comm _ (Gamma _), mul_left_comm _ (Gamma _),
    mul_neg, ← sub_eq_add_neg, sub_neg_eq_add (α + β + 1),
    one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm _ _ _
      (re_neg_ofReal_sinh_sq_lt_one_half t)]

/-- **The trivial spherical function**: `φ_{iρ} ≡ 1`, with `ρ = α + β + 1`, when `α + 1` is not a
pole of `Γ`. -/
theorem jacobiFunction_I_mul_rho (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) (t : ℝ) :
    jacobiFunction α β (I * (α + β + 1)) t = 1 := by
  have ha : (α + β + 1 + I * (I * (α + β + 1))) / 2 = 0 := by
    rw [← mul_assoc, I_mul_I]
    ring
  rw [jacobiFunction_def, ha, neg_zero, cpow_zero, regularizedGaussHGFun_zero_left, one_mul,
    mul_inv_cancel₀ (Gamma_ne_zero hα)]

/-- **The trivial spherical function**: `φ_{-iρ} ≡ 1` when `α + 1` is not a pole of `Γ`. -/
theorem jacobiFunction_neg_I_mul_rho (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) (t : ℝ) :
    jacobiFunction α β (-(I * (α + β + 1))) t = 1 := by
  rw [jacobiFunction_neg_spectral, jacobiFunction_I_mul_rho α β hα]

/-- **Holomorphy in the spectral parameter**: `λ ↦ φ_λ(t)` is entire. -/
theorem differentiable_jacobiFunction (α β : ℂ) (t : ℝ) :
    Differentiable ℂ fun lam => jacobiFunction α β lam t := by
  have hw : ‖(-(Real.sinh t : ℂ) ^ 2) / ((-(Real.sinh t : ℂ) ^ 2) - 1)‖ < 1 :=
    norm_div_sub_one_lt_one_of_re_lt_half (re_neg_ofReal_sinh_sq_lt_one_half t)
  have hbase : (1 - (-(Real.sinh t : ℂ) ^ 2)) ≠ 0 := by
    rw [sub_neg_eq_add, ← ofReal_pow, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]
    positivity
  simp only [jacobiFunction_def]
  exact ((differentiable_id.const_mul I).const_add _ |>.div_const 2 |>.neg.const_cpow
    (.inl hbase)).mul ((Differentiable.regularizedGaussHGFun
      ((differentiable_id.const_mul I).const_add _ |>.div_const 2)
      (differentiable_const _ |>.sub ((differentiable_id.const_mul I).const_sub _ |>.div_const 2))
      (differentiable_const _) (differentiable_const _) fun _ => hw).const_mul _)

end Complex
