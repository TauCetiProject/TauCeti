/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Binomial

/-!
# The matrix elements `𝔓^τ_{mn}(cosh t)` of `SU(1,1)` as Jacobi functions

For `τ ∈ ℂ`, real `n` and `m = n + k` with `k ∈ ℕ`, the matrix element
`𝔓^τ_{mn}(cosh t) = TauCeti.SU11.boostMatrixElement τ m n t` of the boosts of `SU(1,1)` is a
Jacobi function at half the rapidity:

`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2) · φ_λ^{(k, −(m+n))}(t/2)`

with `λ = i(2τ + 1)`, so that `ρ = α + β + 1 = 1 − 2n`, `(ρ + iλ)/2 = −τ − n` and
`(ρ − iλ)/2 = τ − n + 1` (Vilenkin–Klimyk Vol. 2, §11.4.1 (4)–(5)). Here
`φ_λ^{(α,β)} = Complex.jacobiFunction α β λ`, and the power `cosh^{−(m+n)}(t/2)` is the principal
power of a positive real number.

## Main results

* `TauCeti.SU11.boostMatrixElement_eq_jacobiFunction`: the identity above.
* `Complex.jacobiFunction_zero_zero_eq_boostMatrixElement`: the zonal case `m = n = 0`,
  `φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`.

## Implementation notes

Both sides are hypergeometric at `tanh²(t/2)`: the left side by
`TauCeti.SU11.boostMatrixElement_add_natCast_eq_ordinaryHypergeometric`, the right side by the
Pfaff-transformed definition of the Jacobi function (`Complex.jacobiFunction_def`), whose argument
at radius `t/2` is `−sinh²(t/2) / (−sinh²(t/2) − 1) = tanh²(t/2)`. The prefactors match through
`(−1)^k Ring.multichoose (n − τ) k = (τ − n − k + 1)_k / k!`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.4.1, (4)–(5), pp. 332–333.

The zonal case adapts `SFVK.RankOne.jacobiFunction_zero_zero_eq_boostMatrixElement` of B. Braams,
`lean-SFVK` (`SFVK/RankOne/JacobiIdentities.lean`), <https://github.com/bjbraams/lean-SFVK>.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- **`𝔓^τ_{mn}` as a Jacobi function** (Vilenkin–Klimyk Vol. 2, §11.4.1 (4)–(5)). For `τ ∈ ℂ`,
real `n`, `k ∈ ℕ`, `m = n + k` and real `t`,
`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2) · φ_λ^{(k, −(m+n))}(t/2)`
with `λ = i(2τ + 1)`. -/
theorem boostMatrixElement_eq_jacobiFunction (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) *
        (Real.sinh (t / 2) : ℂ) ^ k * ((Real.cosh (t / 2) : ℝ) : ℂ) ^ (-((2 * n + k : ℝ) : ℂ)) *
        jacobiFunction k (-((2 * n + k : ℝ) : ℂ)) (I * (2 * τ + 1)) (t / 2) := by
  -- the parameters of the Jacobi function at `α = k`, `β = -(2n + k)`, `λ = i(2τ + 1)`
  have ha : ((k : ℂ) + -((2 * n + k : ℝ) : ℂ) + 1 + I * (I * (2 * τ + 1))) / 2 = -(τ + n) := by
    push_cast
    linear_combination (τ + 1 / 2) * I_mul_I
  have hb : (k : ℂ) + 1 - ((k : ℂ) + -((2 * n + k : ℝ) : ℂ) + 1 - I * (I * (2 * τ + 1))) / 2 =
      -(τ - n) + k := by
    push_cast
    linear_combination (τ + 1 / 2) * I_mul_I
  -- the argument and the prefactor at radius `t / 2`
  have hC : (Real.cosh (t / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hCsq : (Real.cosh (t / 2) : ℂ) ^ 2 = (Real.sinh (t / 2) : ℂ) ^ 2 + 1 := by
    exact_mod_cast Real.cosh_sq (t / 2)
  have htanh : (Real.tanh (t / 2) : ℂ) = Real.sinh (t / 2) / Real.cosh (t / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, ofReal_div]
  have hz : -(Real.sinh (t / 2) : ℂ) ^ 2 / (-(Real.sinh (t / 2) : ℂ) ^ 2 - 1) =
      (Real.tanh (t / 2) : ℂ) ^ 2 := by
    rw [htanh, div_pow, hCsq, show -(Real.sinh (t / 2) : ℂ) ^ 2 - 1 =
      -((Real.sinh (t / 2) : ℂ) ^ 2 + 1) by ring, neg_div_neg_eq]
  have h1 : 1 - -(Real.sinh (t / 2) : ℂ) ^ 2 = (Real.cosh (t / 2) : ℂ) * Real.cosh (t / 2) := by
    rw [← sq, hCsq]
    ring
  -- `Γ(k + 1) 𝐅(a, b; k + 1; w) = ₂F₁(b, a; k + 1; w)`
  have hF (a b w : ℂ) : Gamma (k + 1) * regularizedGaussHGFun a b (k + 1) w =
      ₂F₁ b a (k + 1 : ℂ) w := by
    have hc : ∀ j : ℕ, (k + 1 : ℂ) ≠ -j :=
      Complex.ne_neg_natCast_of_re_pos (by rw [add_re, natCast_re, one_re]; positivity)
    rw [regularizedGaussHGFun_symm, Gamma_mul_regularizedGaussHGFun hc]
  -- `(-1)^k Ring.multichoose (n - τ) k = (τ - n - k + 1)_k / k!`
  have hM : Ring.multichoose (-(τ - n)) k * (-1) ^ k =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) := by
    rw [TauCeti.Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
    push_cast
    rw [sub_sub]
    have h : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((ascPochhammer ℂ k).eval (τ - (n + k) + 1) / (k.factorial : ℂ)) * h
  -- the powers of `cosh (t / 2)`
  have hpow : (Real.cosh (t / 2) : ℂ) ^ (2 * τ) =
      (Real.cosh (t / 2) : ℂ) ^ (-((2 * n + k : ℝ) : ℂ)) *
        ((Real.cosh (t / 2) : ℂ) * Real.cosh (t / 2)) ^ (-(-(τ + n))) *
          (Real.cosh (t / 2) : ℂ) ^ k := by
    rw [neg_neg, ofReal_mul_cpow (Real.cosh_pos _).le,
      ← cpow_natCast, ← cpow_add _ _ hC, ← cpow_add _ _ hC, ← cpow_add _ _ hC]
    congr 1
    push_cast
    ring
  rw [boostMatrixElement_add_natCast_eq_ordinaryHypergeometric, jacobiFunction_def, ha, hb, hz,
    h1, hF, hpow, ← hM, htanh, neg_pow, div_pow]
  generalize (Real.cosh (t / 2) : ℂ) ^ (-((2 * n + k : ℝ) : ℂ)) = P
  generalize ((Real.cosh (t / 2) : ℂ) * Real.cosh (t / 2)) ^ (-(-(τ + n))) = Q
  field_simp

end TauCeti.SU11

namespace Complex

/-- **The zonal `SU(1,1)` case**: `φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`. -/
theorem jacobiFunction_zero_zero_eq_boostMatrixElement (lam : ℂ) (t : ℝ) :
    jacobiFunction 0 0 lam t =
      TauCeti.SU11.boostMatrixElement (-1 / 2 + I * lam / 2) 0 0 (2 * t) := by
  have h := TauCeti.SU11.boostMatrixElement_eq_jacobiFunction (-1 / 2 + I * lam / 2) 0 0 (2 * t)
  have hlam : I * (2 * (-1 / 2 + I * lam / 2) + 1) = -lam := by
    linear_combination lam * I_mul_I
  simp only [CharP.cast_eq_zero, add_zero, mul_zero, ofReal_zero, neg_zero, cpow_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ascPochhammer_zero, Polynomial.eval_one,
    mul_one, one_mul, hlam, jacobiFunction_neg_spectral] at h
  rw [h, mul_div_cancel_left₀ t two_ne_zero]

end Complex
