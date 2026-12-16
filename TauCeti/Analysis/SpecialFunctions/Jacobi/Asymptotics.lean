/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Analysis.SpecialFunctions.Jacobi.CFunction
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Pow
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic

/-!
# Growth of the Jacobi function at infinity

For complex `α`, `β`, `λ` put `ρ = α + β + 1`. In the half-plane `Im λ < 0` the Jacobi function
`φ_λ^{(α,β)}` grows like `c(λ) e^{(iλ - ρ) t}` as `t → ∞`:

`φ_λ(t) e^{(ρ - iλ) t} → c(λ)`,

where `c` is the Harish-Chandra `c`-function `TauCeti.cFunction`. At the parameters where `c(λ) = 0`
the limit is `0`, and the function is of smaller order than `e^{(iλ - ρ) t}`. If
`α + 1 ∈ {0, -1, -2, …}` both `φ_λ` and `c(λ)` are the junk value `0` of `Γ(α + 1)`.

Since `φ_{-λ} = φ_λ`, the same statement at `-λ` gives the behaviour `φ_λ(t) e^{(ρ + iλ) t} → c(-λ)`
in the half-plane `Im λ > 0`. On the real line neither exponential dominates, and there is no limit
in general.

The proof does not use the connection formula `φ_λ = c(λ) Φ_λ + c(-λ) Φ_{-λ}`. Pfaff's
transformation puts the Gauss function at the argument `tanh² t`, with a power of `cosh t` that
combines with the exponential to `(1 + tanh t)^{ρ - iλ}`:

`φ_λ(t) e^{(ρ - iλ) t} = (1 + tanh t)^{ρ - iλ} F((ρ - iλ)/2, (α - β + 1 - iλ)/2; α + 1; tanh² t)`.

As `t → ∞` the power tends to `2^{ρ - iλ}`, and the Gauss function tends to its value at `1`, given
by Gauss's summation theorem since `Re (iλ) = -Im λ > 0`.

## Main results

* `Complex.jacobiFunction_mul_exp`: the product `φ_λ(t) e^{(ρ - iλ) t}` as a function of `tanh t`.
* `Complex.tendsto_jacobiFunction_mul_exp`: `φ_λ(t) e^{(ρ - iλ) t} → c(λ)` for `Im λ < 0`.

## References

* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.4.6, (4)–(10), pp. 348–350.
* G. Heckman and H. Schlichtkrull, *Harmonic Analysis and Special Functions on Symmetric
  Spaces*, Part II, Lecture 8, Example 8.1, (8.4)–(8.5), p. 172.

The limit and its proof are adapted from B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/RankOne/JacobiAsymptotics.lean`
(`tendsto_jacobiFunction_mul_exp`), rewritten for the regularized Gauss function
`Complex.regularizedGaussHGFun` on the unit disc.
-/

public section

open Filter TauCeti
open scoped Topology

namespace Complex

/-- The Jacobi function times `e^{(ρ - iλ) t}`, with `ρ = α + β + 1`, as a function of `tanh t`:
`φ_λ(t) e^{(ρ - iλ) t} = (1 + tanh t)^{ρ - iλ} Γ(α + 1) 𝐅(a, b; α + 1; tanh² t)` with
`a = (ρ - iλ)/2` and `b = (α - β + 1 - iλ)/2`, for all complex `α`, `β`, `λ` and real `t`. -/
theorem jacobiFunction_mul_exp (α β lam : ℂ) (t : ℝ) :
    jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t) =
      (1 + (Real.tanh t : ℂ)) ^ (α + β + 1 - I * lam) *
        (Gamma (α + 1) * regularizedGaussHGFun ((α + β + 1 - I * lam) / 2)
          ((α - β + 1 - I * lam) / 2) (α + 1) ((Real.tanh t : ℂ) ^ 2)) := by
  have hcosh : 1 - -(Real.sinh t : ℂ) ^ 2 = ((Real.cosh t ^ 2 : ℝ) : ℂ) := by
    rw [Real.cosh_sq']
    push_cast
    ring
  have htanh : -(Real.sinh t : ℂ) ^ 2 / (-(Real.sinh t : ℂ) ^ 2 - 1) = (Real.tanh t : ℂ) ^ 2 := by
    rw [← neg_sub 1, hcosh, neg_div_neg_eq, Real.tanh_eq_sinh_div_cosh]
    push_cast
    rw [div_pow]
  have ha : (α + β + 1 + I * -lam) / 2 = (α + β + 1 - I * lam) / 2 := by ring
  have hb : α + 1 - (α + β + 1 - I * -lam) / 2 = (α - β + 1 - I * lam) / 2 := by ring
  -- `(cosh² t)^{-w/2} = (cosh t)^{-w}`, with both powers written through the real logarithm
  have hpow : ((Real.cosh t ^ 2 : ℝ) : ℂ) ^ (-((α + β + 1 - I * lam) / 2)) =
      exp (-((α + β + 1 - I * lam) * Real.log (Real.cosh t))) := by
    have hc : 0 < Real.cosh t ^ 2 := pow_pos (Real.cosh_pos t) 2
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hc.ne'), ← ofReal_log hc.le, Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← jacobiFunction_neg_spectral, jacobiFunction_def, htanh, hcosh, ha, hb, hpow,
    one_add_ofReal_tanh_cpow]
  ring

/-- **Growth of the Jacobi function at infinity**: for complex `α`, `β` and `Im λ < 0`,
`φ_λ(t) e^{(ρ - iλ) t} → c(λ)` as `t → ∞`, where `ρ = α + β + 1` and `c` is the Harish-Chandra
`c`-function. If `α + 1` is a pole of `Γ`, both sides are the junk value `0`. -/
theorem tendsto_jacobiFunction_mul_exp (α β lam : ℂ) (hlam : lam.im < 0) :
    Tendsto (fun t : ℝ => jacobiFunction α β lam t * exp ((α + β + 1 - I * lam) * t))
      atTop (𝓝 (cFunction α β lam)) := by
  simp only [jacobiFunction_mul_exp]
  -- the power of `1 + tanh t` tends to the power of `2`
  have hpow : Tendsto (fun t : ℝ => (1 + (Real.tanh t : ℂ)) ^ (α + β + 1 - I * lam)) atTop
      (𝓝 (2 ^ (α + β + 1 - I * lam))) := by
    have h : Tendsto (fun t : ℝ => 1 + (Real.tanh t : ℂ)) atTop (𝓝 2) := by
      simpa only [ofReal_one, one_add_one_eq_two] using
        Real.tendsto_tanh_atTop.ofReal.const_add 1
    exact (continuousAt_cpow_const (by simp)).tendsto.comp h
  -- the Gauss function tends to its value at `1`
  have htanh : Tendsto (fun t : ℝ => (Real.tanh t : ℂ) ^ 2) atTop (𝓝[Metric.ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · simpa only [ofReal_one, one_pow] using Real.tendsto_tanh_atTop.ofReal.pow 2
    · rw [mem_ball_zero_iff, ← ofReal_pow, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact Real.tanh_sq_lt_one t
  have hre : ((α + β + 1 - I * lam) / 2 + (α - β + 1 - I * lam) / 2).re < (α + 1).re := by
    rw [show (α + β + 1 - I * lam) / 2 + (α - β + 1 - I * lam) / 2 = α + 1 - I * lam by ring,
      sub_re, I_mul_re]
    linarith
  have hGauss := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one hre).comp htanh
  rw [Function.comp_def] at hGauss
  convert hpow.mul (hGauss.const_mul (Gamma (α + 1))) using 2
  rw [cFunction_def,
    show α + 1 - (α + β + 1 - I * lam) / 2 - (α - β + 1 - I * lam) / 2 = I * lam by ring,
    show α + 1 - (α + β + 1 - I * lam) / 2 = (I * lam + α - β + 1) / 2 by ring,
    show α + 1 - (α - β + 1 - I * lam) / 2 = (I * lam + (α + β + 1)) / 2 by ring]
  ring

end Complex
