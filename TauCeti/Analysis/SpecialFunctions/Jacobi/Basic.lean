/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Continuation
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The Jacobi function

`Complex.jacobiFunction` uses Pfaff’s transformation to evaluate the Gauss hypergeometric
expression on the nonpositive real axis using `Complex.regularizedGaussHGFun` inside the unit disc.
`Complex.jacobiFunction_eq_Gamma_mul_regularizedGaussHGFun` recovers the untransformed series
using `Complex.regularizedGaussHGFun_pfaff`.
`Complex.jacobiFunction_eq_Gamma_mul_mellinBarnesRegularizedGaussHGFun` recovers the
principal-branch expression (using the Gauss value at the origin) via
`Complex.mellinBarnesRegularizedGaussHGFun_eq_pfaff`, and
`Complex.jacobiFunction_eq_gaussHypergeometric` identifies the Jacobi function, at every real
radius and for all parameters, with the principal branch `Complex.gaussHypergeometric` of the
Gauss function at `-sinh² t` (DLMF 15.9.11) via `Complex.regularizedGaussHypergeometric_pfaff`.
`Complex.jacobiFunction_zero` gives its normalization at the origin away from the lower-parameter
poles. `Complex.jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq` writes the Pfaff form with
the variable `tanh² t` and the prefactor `exp(-2 a log cosh t)`.

The Pfaff-transformed expression continues `𝐅(a, b; c; ·)` to the half-plane `re z < 1/2`, which
contains every `-sinh² t` (`Complex.re_neg_ofReal_sinh_sq_lt_one_half`); there it is symmetric in
the two upper parameters (`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm`). This
gives the evenness `φ_{-λ} = φ_λ` in the spectral parameter (`Complex.jacobiFunction_neg_spectral`),
alongside the evenness `φ_λ(-t) = φ_λ(t)` in the radius (`Complex.jacobiFunction_neg`), whence
`φ_λ'(0) = 0` (`Complex.deriv_jacobiFunction_zero`), the trivial
spherical functions `φ_{±iρ} ≡ 1` when `α + 1` is not a pole of `Γ`
(`Complex.jacobiFunction_I_mul_rho`, `Complex.jacobiFunction_neg_I_mul_rho`), and holomorphy in `λ`
(`Complex.differentiable_jacobiFunction`), and real analyticity in the radius
(`Complex.analyticAt_jacobiFunction`), hence smoothness (`Complex.contDiff_jacobiFunction`). For
fixed `α` and `β`, the function is jointly continuous in the spectral parameter and radius
(`Complex.continuous_jacobiFunction`).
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

/-- The Jacobi function in Pfaff's form with the variable `tanh² t` and the prefactor
`(cosh² t)^{-a} = exp(-2 a log cosh t)`, where `a = (α + β + 1 + iλ)/2`. -/
theorem jacobiFunction_eq_exp_mul_regularizedGaussHGFun_tanh_sq (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t =
      exp (-(2 * Real.log (Real.cosh t)) * ((α + β + 1 + I * lam) / 2)) *
        (Gamma (α + 1) * regularizedGaussHGFun ((α + β + 1 + I * lam) / 2)
          (α + 1 - (α + β + 1 - I * lam) / 2) (α + 1) ((Real.tanh t : ℂ) ^ 2)) := by
  have hbase : (1 - (-(Real.sinh t : ℂ) ^ 2)) = ((Real.cosh t ^ 2 : ℝ) : ℂ) := by
    rw [Real.cosh_sq]
    push_cast
    ring
  have harg : (-(Real.sinh t : ℂ) ^ 2) / ((-(Real.sinh t : ℂ) ^ 2) - 1) =
      (Real.tanh t : ℂ) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div, div_pow,
      show -(Real.sinh t : ℂ) ^ 2 - 1 = -((Real.cosh t ^ 2 : ℝ) : ℂ) by
        rw [Real.cosh_sq]; push_cast; ring]
    push_cast
    rw [neg_div_neg_eq]
  have hpow : (((Real.cosh t ^ 2 : ℝ) : ℂ)) ^ (-((α + β + 1 + I * lam) / 2)) =
      exp (-(2 * Real.log (Real.cosh t)) * ((α + β + 1 + I * lam) / 2)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
      Real.log_pow]
    push_cast
    ring_nf
  rw [jacobiFunction_def, hbase, harg, hpow]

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

/-- The Jacobi function has derivative `0` at the origin in the radius, since it is even there. -/
@[simp]
theorem deriv_jacobiFunction_zero (α β lam : ℂ) : deriv (jacobiFunction α β lam) 0 = 0 :=
  Function.Even.deriv_zero fun t => jacobiFunction_neg α β lam t

/-- The point `-sinh² t` lies in the half-plane `re z < 1/2` on which Pfaff’s transformation
continues the Gauss series. -/
theorem re_neg_ofReal_sinh_sq_lt_one_half (t : ℝ) : (-(Real.sinh t : ℂ) ^ 2).re < 1 / 2 := by
  rw [← ofReal_pow, ← ofReal_neg, ofReal_re]
  linarith [sq_nonneg (Real.sinh t)]

/-- **The Jacobi function as a Gauss function** (DLMF 15.9.11): for all complex `α`, `β`, `λ` and
every real radius `t`, `φ_λ^{(α,β)}(t) = F((ρ + iλ)/2, (ρ - iλ)/2; α + 1; -sinh² t)` with
`ρ = α + β + 1`, where `F` is the principal branch `Complex.gaussHypergeometric` of the Gauss
function on the cut plane. -/
theorem jacobiFunction_eq_gaussHypergeometric (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t = gaussHypergeometric ((α + β + 1 + I * lam) / 2)
      ((α + β + 1 - I * lam) / 2) (α + 1) (-(Real.sinh t : ℂ) ^ 2) := by
  have hslit : 1 - -(Real.sinh t : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 (by nlinarith [sq_nonneg (Real.sinh t)])
  rw [jacobiFunction_def, gaussHypergeometric_def, regularizedGaussHypergeometric_pfaff _ _ _ hslit,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (norm_div_sub_one_lt_one_of_re_lt_half (re_neg_ofReal_sinh_sq_lt_one_half t))]
  ring

/-- **Evenness in the spectral parameter**: `φ_{-λ} = φ_λ`, for all complex `α`, `β`, `λ`. -/
@[simp]
theorem jacobiFunction_neg_spectral (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β (-lam) t = jacobiFunction α β lam t := by
  -- Changing the sign of `λ` exchanges the two upper parameters `(ρ ± iλ)/2`.
  have ha : (α + β + 1 + I * -lam) / 2 = (α + β + 1 - I * lam) / 2 := by ring
  have hb : (α + β + 1 - I * -lam) / 2 = (α + β + 1 + I * lam) / 2 := by ring
  simp only [jacobiFunction_def, ha, hb, mul_left_comm _ (Gamma (α + 1))]
  rw [one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm _ _ _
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

/-- **Real analyticity in the radius**: `t ↦ φ_λ(t)` is real analytic at every real `t`, for all
complex `α`, `β`, `λ`. -/
theorem analyticAt_jacobiFunction (α β lam : ℂ) (t : ℝ) :
    AnalyticAt ℝ (jacobiFunction α β lam) t := by
  have hU := analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one
    ((α + β + 1 + I * lam) / 2) (α + 1 - (α + β + 1 - I * lam) / 2) (α + 1) _
    (re_neg_ofReal_sinh_sq_lt_one_half t)
  have hg : AnalyticAt ℝ (fun s : ℝ => -(Real.sinh s : ℂ) ^ 2) t :=
    (((ofRealCLM.analyticAt _).comp Real.analyticAt_sinh).pow 2).neg
  have h := analyticAt_const (v := Gamma (α + 1)).mul
    ((hU.restrictScalars (𝕜 := ℝ)).comp (f := fun s : ℝ => -(Real.sinh s : ℂ) ^ 2) hg)
  convert h using 1
  funext s
  rw [jacobiFunction_def, mul_left_comm, Pi.mul_apply, Function.comp_apply]

/-- The Jacobi function is smooth in the radius. -/
theorem contDiff_jacobiFunction {n : WithTop ℕ∞} (α β lam : ℂ) :
    ContDiff ℝ n (jacobiFunction α β lam) :=
  AnalyticOnNhd.contDiff fun t _ => analyticAt_jacobiFunction α β lam t

/-- For fixed complex parameters `α` and `β`, the Jacobi function is jointly continuous in
the complex spectral parameter and the real radius. -/
theorem continuous_jacobiFunction (α β : ℂ) :
    Continuous fun p : ℂ × ℝ => jacobiFunction α β p.1 p.2 := by
  let a (p : ℂ × ℝ) : ℂ := (α + β + 1 + I * p.1) / 2
  let b (p : ℂ × ℝ) : ℂ := α + 1 - (α + β + 1 - I * p.1) / 2
  let z (p : ℂ × ℝ) : ℂ := -(Real.sinh p.2 : ℂ) ^ 2
  let w (p : ℂ × ℝ) : ℂ := z p / (z p - 1)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hRe (p : ℂ × ℝ) : (z p).re < 1 / 2 := re_neg_ofReal_sinh_sq_lt_one_half p.2
  have hw : Continuous w := hz.div (hz.sub continuous_const) fun p => by
    refine sub_ne_zero.mpr fun heq => ?_
    have h := hRe p
    norm_num [heq] at h
  have hpow : Continuous fun p => (1 - z p) ^ (-a p) :=
    (continuous_const.sub hz).cpow ha.neg fun p => by
      apply mem_slitPlane_iff.mpr ∘ Or.inl
      simp only [Pi.sub_apply, sub_re, one_re]
      linarith [hRe p]
  have hargs : Continuous fun p => (a p, b p, α + 1, w p) :=
    ha.prodMk (hb.prodMk (continuous_const.prodMk hw))
  have hGauss : Continuous fun p => regularizedGaussHGFun (a p) (b p) (α + 1) (w p) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hp : ‖w p‖ < 1 := norm_div_sub_one_lt_one_of_re_lt_half (hRe p)
    have h := (analyticAt_uncurry_regularizedGaussHGFun
      (p := (a p, b p, α + 1, w p)) hp).continuousAt
    exact h.comp (f := fun q => (a q, b q, α + 1, w q)) (hargs.continuousAt (x := p))
  simp only [jacobiFunction_def]
  exact hpow.mul ((continuous_const (y := Gamma (α + 1))).mul hGauss)

end Complex
