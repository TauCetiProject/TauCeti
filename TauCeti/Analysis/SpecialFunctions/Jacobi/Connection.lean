/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.CFunction
public import TauCeti.Analysis.SpecialFunctions.Jacobi.HarishChandra
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Connection

/-!
# The connection formula of the Jacobi functions

For complex `α`, `β` and `λ` with `iλ ∉ ℤ` and every real `t ≠ 0`, the Jacobi function is the
combination

`φ_λ(t) = c(λ) Φ_λ(t) + c(-λ) Φ_{-λ}(t)`

of the two Harish-Chandra series `Φ_{±λ}` (`Complex.harishChandraSeries`), with Harish-Chandra's
`c`-function (`TauCeti.cFunction`) as coefficients. The functions `Φ_{±λ}` are the solutions of the
Jacobi equation with a pure exponential behaviour `e^{(±iλ - ρ) t}` at infinity, `ρ = α + β + 1`, so
this expresses the solution that is regular at the origin through the solutions that are pure at
infinity.

The condition `iλ ∉ ℤ` cannot be dropped: for `iλ ∈ ℤ` both terms on the right are `0`, since
Mathlib's `Γ` takes the value `0` at its poles.

The formula is the connection formula of the Gauss function between `z` and `(1 - z)⁻¹`
(`Complex.regularizedGaussHypergeometric_connection_inv_one_sub`) at `z = -sinh² t`, where
`1 - z = cosh² t`. The reflection formula of `Γ` turns its factor `sin (π iλ)` into the factors
`Γ(iλ)` of the `c`-function and `Γ(1 - iλ)` of the Harish-Chandra series.

## Main results

* `Complex.jacobiFunction_eq_cFunction`: the connection formula.

## References

* DLMF, *NIST Digital Library of Mathematical Functions*, 15.8.3 and 15.9.11–15.9.14.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie groups and special functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of
  Mathematical Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4, (15), p. 233.

The statement is adapted from B. Braams, `lean-SFVK` (<https://github.com/bjbraams/lean-SFVK>),
file `SFVK/RankOne/JacobiAsymptotics.lean` (`jacobiFunction_eq_cFunction`), extended from `t > 0`
to `t ≠ 0`; the proof is new.
-/

public section

open TauCeti
open scoped Real

namespace Complex

/-- One term of the connection formula: `c(λ) Φ_λ(t)` is the corresponding term of the connection
formula of the Gauss function between `z` and `(1 - z)⁻¹` at `z = -sinh² t`, up to the factor
`Γ(α + 1) π / sin (π iλ)`. -/
private theorem cFunction_mul_harishChandraSeries (α β lam : ℂ) {t : ℝ} (ht : t ≠ 0) :
    cFunction α β lam * harishChandraSeries α β lam t =
      Gamma (α + 1) * (π / sin (π * (I * lam))) *
        ((1 - -(Real.sinh t : ℂ) ^ 2) ^ (-((α + β + 1 - I * lam) / 2)) *
          (Gamma ((α + β + 1 + I * lam) / 2) * Gamma ((α - β + 1 + I * lam) / 2))⁻¹ *
          regularizedGaussHypergeometric ((α + β + 1 - I * lam) / 2) ((α - β + 1 - I * lam) / 2)
            (1 - I * lam) (1 - -(Real.sinh t : ℂ) ^ 2)⁻¹) := by
  have hbase : (1 : ℂ) - -(Real.sinh t : ℂ) ^ 2 = (Real.cosh t : ℂ) ^ 2 := by
    rw [sub_neg_eq_add, add_comm]
    exact_mod_cast (Real.cosh_sq t).symm
  -- the powers of `2` cancel
  have hpow : (2 : ℂ) ^ (α + β + 1 - I * lam) *
      ((2 * Real.cosh t : ℝ) : ℂ) ^ (I * lam - (α + β + 1)) =
        ((Real.cosh t : ℂ) ^ 2) ^ (-((α + β + 1 - I * lam) / 2)) := by
    have h := cpow_mul_ofReal_nonneg (Real.cosh_pos t).le 2 (-((α + β + 1 - I * lam) / 2))
    rw [ofReal_ofNat, Real.rpow_two, ofReal_pow] at h
    rw [← h, ofReal_mul, ← neg_sub (α + β + 1),
      ofReal_mul_cpow zero_le_two, ofReal_ofNat, cpow_neg, ← mul_assoc,
      mul_inv_cancel₀ (cpow_ne_zero_iff.2 (.inl two_ne_zero)), one_mul]
    congr 1
    ring
  rw [hbase, ← hpow, ← Gamma_mul_Gamma_one_sub, cFunction_def, harishChandraSeries_def,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
      (norm_inv_ofReal_cosh_sq_lt_one ht), add_comm (I * lam) (α + β + 1),
    show I * lam + α - β + 1 = α - β + 1 + I * lam by ring]
  ring

/-- **The connection formula of the Jacobi functions**: `φ_λ = c(λ) Φ_λ + c(-λ) Φ_{-λ}` at every
real `t ≠ 0`, for all complex `α`, `β` and all `λ` with `iλ ∉ ℤ`. If `α + 1` is a pole of `Γ`, both
sides are the junk value `0`. -/
theorem jacobiFunction_eq_cFunction (α β lam : ℂ) (hlam : ∀ k : ℤ, I * lam ≠ k) {t : ℝ}
    (ht : t ≠ 0) :
    jacobiFunction α β lam t = cFunction α β lam * harishChandraSeries α β lam t +
      cFunction α β (-lam) * harishChandraSeries α β (-lam) t := by
  have hsin : sin (π * (I * lam)) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact hlam k (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (hk.trans (mul_comm _ _)))
  have hz : -(-(Real.sinh t : ℂ) ^ 2) ∈ slitPlane := by
    rw [neg_neg, ← ofReal_pow]
    exact ofReal_mem_slitPlane.2 (sq_pos_of_ne_zero (Real.sinh_ne_zero.2 ht))
  have hconn := regularizedGaussHypergeometric_connection_inv_one_sub ((α + β + 1 + I * lam) / 2)
    ((α + β + 1 - I * lam) / 2) (α + 1) hz
  have h₁ : (α + β + 1 - I * lam) / 2 - (α + β + 1 + I * lam) / 2 = -(I * lam) := by ring
  have h₂ : (α + β + 1 + I * lam) / 2 - (α + β + 1 - I * lam) / 2 = I * lam := by ring
  have h₃ : α + 1 - (α + β + 1 + I * lam) / 2 = (α - β + 1 - I * lam) / 2 := by ring
  have h₄ : α + 1 - (α + β + 1 - I * lam) / 2 = (α - β + 1 + I * lam) / 2 := by ring
  rw [h₁, h₂, h₃, h₄, mul_neg, sin_neg, neg_add_eq_sub, add_comm (I * lam) 1] at hconn
  rw [jacobiFunction_eq_gaussHypergeometric, gaussHypergeometric_def,
    cFunction_mul_harishChandraSeries α β lam ht, cFunction_mul_harishChandraSeries α β (-lam) ht]
  have hcancel : π / sin (π * (I * lam)) * (sin (π * (I * lam)) / π) = 1 := by
    rw [div_mul_div_cancel₀ hsin, div_self (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp only [mul_neg, sin_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hconn ⊢
  linear_combination (-Gamma (α + 1) * (π / sin (π * (I * lam)))) * hconn -
    Gamma (α + 1) * regularizedGaussHypergeometric ((α + β + 1 + I * lam) / 2)
      ((α + β + 1 - I * lam) / 2) (α + 1) (-(Real.sinh t : ℂ) ^ 2) * hcancel

end Complex
