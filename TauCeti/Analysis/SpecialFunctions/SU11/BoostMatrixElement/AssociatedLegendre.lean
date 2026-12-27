/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Jacobi.Function

/-!
# The first column of `𝔓^τ` as associated Legendre functions

For `τ ∈ ℂ`, an integer `m` and `t ≥ 0`, the matrix element `𝔓^τ_{m0}(cosh t)` of the boosts of
`SU(1,1)` (`TauCeti.SU11.boostMatrixElement`) is an associated Legendre function of the first kind
of `cosh t` (Vilenkin–Klimyk, §6.5.10 (2)):

`𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{-m}_τ(cosh t) / Γ(τ - m + 1)`,

stated with reciprocal Gamma functions, so that it holds at the poles too; off the poles it is
`𝔓^τ_{m0} = Γ(τ + 1) / Γ(τ - m + 1) · P^{-m}_τ`. Here `P^μ_ν` is `Complex.associatedLegendreP`,
defined through the principal branch of the regularized Gauss function. At `m = 0` it says that
`𝔓^τ_{00}(cosh t)` is the Legendre function `P_τ(cosh t)`, for every real `t`; at
`τ = -1/2 + iρ` this is the conical function `P_{-1/2+iρ}(cosh t)`.

The restriction `t ≥ 0` is needed for `m ≠ 0`: by parity `𝔓^τ_{m0}` changes sign with `t` when `m`
is odd, while `P^{-m}_τ(cosh t)` is even in `t`.

## Main results

* `TauCeti.SU11.boostMatrixElement_natCast_zero_eq_associatedLegendreP`: for `k ∈ ℕ` and `t ≥ 0`,
  `𝔓^τ_{k0}(cosh t) = (τ - k + 1)_k P^{-k}_τ(cosh t)`, with the Pochhammer polynomial
  `(τ - k + 1)_k = Γ(τ + 1) / Γ(τ - k + 1)`.
* `TauCeti.SU11.boostMatrixElement_mul_inv_Gamma_eq_associatedLegendreP_mul_inv_Gamma`: for an
  integer `m` and `t ≥ 0`,
  `𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{-m}_τ(cosh t) / Γ(τ - m + 1)`.
* `TauCeti.SU11.boostMatrixElement_zero_zero_eq_associatedLegendreP`: `𝔓^τ_{00}(cosh t)` is the
  Legendre function `P^0_τ(cosh t)` for every real `t`.

## Implementation notes

The `−sinh²` form of `𝔓^τ_{k0}`
(`TauCeti.SU11.boostMatrixElement_eq_gaussHypergeometric_neg_sinh_sq`) carries the Gauss function
`F(-τ, τ + 1; k + 1; -sinh²(t/2))`, which is `k!` times the regularized one; since
`(1 - cosh t) / 2 = -sinh²(t/2)` and `((cosh t + 1) / (cosh t - 1))^{-k/2} = tanh^k(t/2)` for
`t ≥ 0`, this is the definition of `P^{-k}_τ(cosh t)`. Negative `m` reduces to positive `m` by
the sign reversal `𝔓^τ_{-m,0} = 𝔓^τ_{m0}` and the relation `(τ - m + 1)_{2m} P^{-m}_τ = P^m_τ`
(`Complex.associatedLegendreP_neg_nat_order`).

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.10 (1)–(2), pp. 325–326.
* NIST *Digital Library of Mathematical Functions*, 14.3.6, <https://dlmf.nist.gov/14.3>.
-/

public section

noncomputable section

open Complex

namespace TauCeti.SU11

/-- The associated Legendre function of `cosh t` in the variable `-sinh²(t/2)`: its
hypergeometric argument `(1 - cosh t) / 2` is `-sinh²(t/2)`. -/
private theorem associatedLegendreP_cosh (τ μ : ℂ) (t : ℝ) :
    associatedLegendreP τ μ (Real.cosh t) =
      (((Real.cosh t : ℂ) + 1) / ((Real.cosh t : ℂ) - 1)) ^ (μ / 2) *
        regularizedGaussHypergeometric (τ + 1) (-τ) (1 - μ) (-(Real.sinh (t / 2) : ℂ) ^ 2) := by
  rw [associatedLegendreP_def]
  congr 2
  rw [Real.cosh_eq_one_add_two_mul_sinh_half_sq]
  simp only [ofReal_add, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat]
  ring

/-- For `t ≥ 0`, the prefactor of `P^{-k}_τ(cosh t)` is `tanh^k(t/2)`:
`((cosh t + 1) / (cosh t - 1))^{-k/2} = (sinh(t/2) / cosh(t/2))^k`. -/
private theorem cosh_add_one_div_cosh_sub_one_cpow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((Real.cosh t : ℂ) + 1) / ((Real.cosh t : ℂ) - 1)) ^ (-(k : ℂ) / 2) =
      ((Real.sinh (t / 2) : ℂ) / (Real.cosh (t / 2) : ℂ)) ^ k := by
  have hc0 : 0 < Real.cosh (t / 2) := Real.cosh_pos _
  have hy : 0 ≤ Real.sinh (t / 2) / Real.cosh (t / 2) :=
    div_nonneg (Real.sinh_nonneg_iff.2 (by linarith)) hc0.le
  -- `(cosh t + 1) / (cosh t - 1) = (2 cosh²(t/2)) / (2 sinh²(t/2)) = tanh⁻²(t/2)`
  have hreal : (Real.cosh t + 1) / (Real.cosh t - 1) =
      ((Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2)⁻¹ := by
    rw [div_pow, inv_div, Real.cosh_eq_one_add_two_mul_sinh_half_sq,
      show 1 + 2 * Real.sinh (t / 2) ^ 2 + 1 = 2 * Real.cosh (t / 2) ^ 2 by
        rw [Real.cosh_sq]; ring,
      show 1 + 2 * Real.sinh (t / 2) ^ 2 - 1 = 2 * Real.sinh (t / 2) ^ 2 by ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hbase : ((Real.cosh t : ℂ) + 1) / ((Real.cosh t : ℂ) - 1) =
      (((Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2)⁻¹ : ℝ) := by
    rw [← hreal, ofReal_div, ofReal_add, ofReal_sub, ofReal_one]
  rw [hbase, ofReal_inv, inv_cpow_ofReal_nonneg (sq_nonneg _), ← cpow_neg, ← Real.rpow_natCast,
    ← cpow_mul_ofReal_nonneg hy, ofReal_div,
    show (((2 : ℕ) : ℝ) : ℂ) * -(-(k : ℂ) / 2) = (k : ℂ) by push_cast; ring, cpow_natCast]

/-- **The first column as associated Legendre functions**, Pochhammer form
(Vilenkin–Klimyk, §6.5.10 (2)). For `τ ∈ ℂ`, `k ∈ ℕ` and `t ≥ 0`,
`𝔓^τ_{k0}(cosh t) = (τ - k + 1)_k P^{-k}_τ(cosh t)`, where the Pochhammer polynomial
`(τ - k + 1)_k` is `Γ(τ + 1) / Γ(τ - k + 1)` wherever both are defined. -/
theorem boostMatrixElement_natCast_zero_eq_associatedLegendreP (τ : ℂ) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    boostMatrixElement τ k 0 t =
      (ascPochhammer ℂ k).eval (τ - k + 1) * associatedLegendreP τ (-k) (Real.cosh t) := by
  have h := boostMatrixElement_eq_gaussHypergeometric_neg_sinh_sq τ 0 k t
  have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [zero_add, ofReal_zero, sub_zero, mul_zero, ofReal_natCast] at h
  rw [h, associatedLegendreP_cosh, cosh_add_one_div_cosh_sub_one_cpow k ht, gaussHypergeometric_def,
    Gamma_nat_eq_factorial, regularizedGaussHypergeometric_comm, sub_neg_eq_add, add_comm 1,
    cpow_neg, cpow_natCast, div_pow]
  field_simp

/-- **The first column as associated Legendre functions** (Vilenkin–Klimyk, §6.5.10 (2)). For
`τ ∈ ℂ`, an integer `m` and `t ≥ 0`,
`𝔓^τ_{m0}(cosh t) / Γ(τ + 1) = P^{-m}_τ(cosh t) / Γ(τ - m + 1)`, with reciprocal Gamma functions,
so that the identity holds at the poles as well. Off the poles it reads
`𝔓^τ_{m0}(cosh t) = Γ(τ + 1) / Γ(τ - m + 1) · P^{-m}_τ(cosh t)`. -/
theorem boostMatrixElement_mul_inv_Gamma_eq_associatedLegendreP_mul_inv_Gamma (τ : ℂ) (m : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    boostMatrixElement τ m 0 t * (Gamma (τ + 1))⁻¹ =
      associatedLegendreP τ (-m) (Real.cosh t) * (Gamma (τ - m + 1))⁻¹ := by
  -- `1 / Γ(τ - k + 1) = (τ - k + 1)_k / Γ(τ + 1) = (τ - k + 1)_{2k} / Γ(τ + k + 1)`
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · have hΓ := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (τ - k + 1) k
    rw [show τ - k + 1 + k = τ + 1 by ring] at hΓ
    simp only [Int.cast_natCast]
    rw [boostMatrixElement_natCast_zero_eq_associatedLegendreP τ k ht, hΓ]
    ring
  · have hneg := boostMatrixElement_neg_neg τ 0 k t
    simp only [zero_add, neg_zero, Int.cast_natCast] at hneg
    have hΓ := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (τ - k + 1) k
    have hΓ₂ := inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast (τ - k + 1) (2 * k)
    rw [show τ - k + 1 + k = τ + 1 by ring] at hΓ
    rw [show τ - k + 1 + ((2 * k : ℕ) : ℂ) = τ + k + 1 by push_cast; ring] at hΓ₂
    simp only [Int.cast_neg, Int.cast_natCast, neg_neg, sub_neg_eq_add]
    rw [hneg, boostMatrixElement_natCast_zero_eq_associatedLegendreP τ k ht,
      ← associatedLegendreP_neg_nat_order τ k]
    linear_combination associatedLegendreP τ (-k) (Real.cosh t) * hΓ₂ -
      associatedLegendreP τ (-k) (Real.cosh t) * hΓ

/-- **Legendre's function as a matrix element**: for `τ ∈ ℂ` and every real `t`,
`𝔓^τ_{00}(cosh t) = P^0_τ(cosh t)`, the Legendre function of the first kind of degree `τ`; at
`τ = -1/2 + iρ` it is the conical function. -/
theorem boostMatrixElement_zero_zero_eq_associatedLegendreP (τ : ℂ) (t : ℝ) :
    boostMatrixElement τ 0 0 t = associatedLegendreP τ 0 (Real.cosh t) := by
  have h := boostMatrixElement_eq_gaussHypergeometric_neg_sinh_sq τ 0 0 t
  simp only [CharP.cast_eq_zero, add_zero, mul_zero, ofReal_zero, sub_zero, neg_zero,
    ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    cpow_zero, one_mul, zero_add] at h
  rw [h, associatedLegendreP_cosh, zero_div, cpow_zero, one_mul, sub_zero,
    gaussHypergeometric_def, Gamma_one, one_mul, regularizedGaussHypergeometric_comm]

end TauCeti.SU11
