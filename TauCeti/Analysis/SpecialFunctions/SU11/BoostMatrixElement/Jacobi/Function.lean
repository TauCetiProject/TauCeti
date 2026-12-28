/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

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

Since the Jacobi function is the Gauss function at `−sinh²` (DLMF 15.9.11), this is the
`−sinh²` form of the matrix element (Vilenkin–Klimyk Vol. 1, §6.5.3 (1′)),

`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2) ·
F(−τ − n, τ − n + 1; k + 1; −sinh²(t/2))`,

with the principal branch `F = Complex.gaussHypergeometric` of the Gauss function on the cut plane;
the reflection `τ ↦ −τ − 1` of the degree exchanges its two upper parameters. At `n = 0` and
`t ≥ 0` it is `(τ − k + 1)_k P^{-k}_τ(cosh t)`
(`TauCeti.SU11.boostMatrixElement_natCast_zero_eq_associatedLegendreP`).

## Main results

* `TauCeti.SU11.boostMatrixElement_eq_jacobiFunction`: the identity above.
* `TauCeti.SU11.boostMatrixElement_eq_gaussHypergeometric_neg_sinh_sq`: the `−sinh²` form.
* `Complex.jacobiFunction_zero_zero_eq_boostMatrixElement`: the zonal case `m = n = 0`,
  `φ_λ^{(0,0)}(t) = 𝔓^{−1/2+iλ/2}_{00}(cosh 2t)`.

## Implementation notes

Both sides are hypergeometric at `tanh²(t/2)`: the left side by
`TauCeti.SU11.boostMatrixElement_eq_hypergeometric`, the right side by the
Pfaff-transformed definition of the Jacobi function (`Complex.jacobiFunction_def`), whose argument
at radius `t/2` is `−sinh²(t/2) / (−sinh²(t/2) − 1) = tanh²(t/2)`. Both forms have the same
Pochhammer prefactor.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.3 (1′), p. 314.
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
  have hparams : -(τ + n) = -τ - n ∧ -(τ - n) + k = -τ + (n + k : ℝ) := by
    push_cast
    constructor <;> ring
  rw [boostMatrixElement_eq_hypergeometric, jacobiFunction_def, ha, hb, hz,
    h1, hF, ordinaryHypergeometric_symm (-(τ - n) + k), hpow, hparams.1, hparams.2,
    htanh, div_pow]
  generalize (Real.cosh (t / 2) : ℂ) ^ (-((2 * n + k : ℝ) : ℂ)) = P
  generalize ((Real.cosh (t / 2) : ℂ) * Real.cosh (t / 2)) ^ (-(-τ - n)) = Q
  field_simp

/-- **The `−sinh²` form** (Vilenkin–Klimyk Vol. 1, §6.5.3 (1′)). For `τ ∈ ℂ`, real `n`,
`m = n + k` with `k ∈ ℕ`, and real `t`,
`𝔓^τ_{mn}(cosh t) = (τ − m + 1)_k / k! · sinh^k(t/2) cosh^{−(m+n)}(t/2)
F(−τ − n, τ − n + 1; k + 1; −sinh²(t/2))`, with the Pochhammer polynomial `(x)_k` and the principal
branch `F` of the Gauss function on the cut plane. -/
theorem boostMatrixElement_eq_gaussHypergeometric_neg_sinh_sq (τ : ℂ) (n : ℝ) (k : ℕ) (t : ℝ) :
    boostMatrixElement τ (n + k) n t =
      (ascPochhammer ℂ k).eval (τ - (n + k : ℝ) + 1) / (k.factorial : ℂ) *
        (Real.sinh (t / 2) : ℂ) ^ k * (Real.cosh (t / 2) : ℂ) ^ (-((2 * n + k : ℝ) : ℂ)) *
        gaussHypergeometric (-τ - n) (τ - n + 1) ((k : ℂ) + 1) (-(Real.sinh (t / 2) : ℂ) ^ 2) := by
  -- the upper parameters `(ρ ± iλ)/2` at `α = k`, `β = -(2n + k)`, `λ = i(2τ + 1)`
  have ha : ((k : ℂ) + -((2 * n + k : ℝ) : ℂ) + 1 + I * (I * (2 * τ + 1))) / 2 = -τ - n := by
    push_cast
    linear_combination (τ + 1 / 2) * I_mul_I
  have hb : ((k : ℂ) + -((2 * n + k : ℝ) : ℂ) + 1 - I * (I * (2 * τ + 1))) / 2 = τ - n + 1 := by
    push_cast
    linear_combination -(τ + 1 / 2) * I_mul_I
  rw [boostMatrixElement_eq_jacobiFunction, jacobiFunction_eq_gaussHypergeometric, ha, hb]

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
