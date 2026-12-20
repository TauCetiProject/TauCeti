/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The logarithmic series of `Y_n` and the product formula

At an integer order `n`, the Bessel function of the second kind is
`Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})` (`Complex.besselY_intCast`).
Differentiating the power series of `J_ν(z) = (z/2)^ν ∑ₖ (−z²/4)ᵏ / (k! Γ(ν + k + 1))` termwise in
the order gives `∂_ν J_ν(z) = log(z/2) J_ν(z) + ∑ₖ (−1)ᵏ (z/2)^(2k+ν) (1/Γ)′(k + ν + 1) / k!`.
At `ν = n` the derivatives `(1/Γ)′(k + n + 1) = −ψ(k + n + 1)/(k + n)!` bring in the digamma
function; at `ν = −n` the first `n` terms meet the zeros of `1/Γ` at the nonpositive integers,
where `(1/Γ)′(−m) = (−1)ᵐ m!`, and give the finite sum with negative powers of `z`. This is the
logarithmic series DLMF 10.8.1 of `Y_n`, and at `n = 0`, with `ψ(k + 1) = Hₖ − γ`, the series
10.8.2 of `Y₀`. The product formula 10.8.3 for `J_μ J_ν` is the Cauchy product of the two series
(`Complex.hasSum_regularizedHGFun_zero_singleton_mul`).

The termwise differentiation of `₀𝐅₁(; c; w) = ∑ₖ wᵏ / (k! Γ(c + k))` in its parameter is
`Complex.hasSum_deriv_regularizedHGFun_zero_singleton_left`.

All statements hold for every `z ≠ 0`, with the principal logarithm and powers of Mathlib's
`Complex.besselJ`.

## Main results

* `Complex.hasSum_deriv_besselJ_left`: the series of the derivative `∂_ν J_ν(z)` in the order.
* `Complex.hasSum_besselY_natCast`: the logarithmic series of `Y_n` (DLMF 10.8.1).
* `Complex.hasSum_besselY_zero_left`: the logarithmic series of `Y₀` (DLMF 10.8.2).
* `Complex.hasSum_besselJ_mul_besselJ`: the product formula for `J_μ J_ν` (DLMF 10.8.3).

## References

* *NIST Digital Library of Mathematical Functions*, 10.8.1–10.8.3, <https://dlmf.nist.gov/10.8>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.15), p. 228.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.5.7), p. 200.
* N. N. Lebedev, *Special Functions and Their Applications*, Dover, 1972, (5.5.1)–(5.5.3),
  p. 107.

The termwise differentiation in the order, the logarithmic series and the product formula are
adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Bessel/WeberSeries.lean` (`hasSum_deriv_regularized0F1_param`, `deriv_besselJ_order`,
`besselY_nat_eq_series`, `besselY_zero_eq_series`, `besselJ_mul_besselJ`).
-/

public section

open Filter Set
open scoped Nat Real

namespace Complex

/-! ### Differentiation of `J_ν` in the order -/

/-- **The derivative of `J_ν` in the order**, as a series: for `z ≠ 0`,
`∂_ν J_ν(z) = log(z/2) J_ν(z) + ∑ₖ (-1)ᵏ (z/2)^(2k+ν) (1/Γ)′(k + ν + 1) / k!`. -/
theorem hasSum_deriv_besselJ_left (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k + ν) / k ! *
        deriv (fun s => (Gamma s)⁻¹) (k + ν + 1))
      (deriv (fun μ => besselJ μ z) ν - log (z / 2) * besselJ ν z) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set w : ℂ := -(z / 2) ^ 2
  have h1 : HasDerivAt (fun μ : ℂ => (z / 2) ^ μ) ((z / 2) ^ ν * log (z / 2)) ν := by
    simpa using (hasDerivAt_id ν).const_cpow (c := z / 2) (Or.inl hz2)
  have h2 : HasDerivAt (fun μ : ℂ => regularizedHGFun 0 {μ + 1} w)
      (deriv (fun c => regularizedHGFun 0 {c} w) (ν + 1)) ν := by
    have hd : DifferentiableAt ℂ (fun c => regularizedHGFun 0 {c} w) (ν + 1) :=
      differentiableAt_id.regularizedHGFun_zero_singleton (differentiableAt_const _)
    exact hd.hasDerivAt.comp_add_const ν 1
  simp only [besselJ_def]
  rw [(h1.fun_mul h2).deriv]
  convert (hasSum_deriv_regularizedHGFun_zero_singleton_left w (ν + 1)).mul_left ((z / 2) ^ ν)
    using 1
  · funext k
    rw [cpow_two_mul_natCast_add hz2, show ν + 1 + k = k + ν + 1 by ring, neg_pow ((z / 2) ^ 2)]
    ring
  · ring

/-! ### The logarithmic series of `Y_n` -/

/-- **The logarithmic series of `Y_n`** (DLMF 10.8.1): for `z ≠ 0` and `n : ℕ`,
`π Y_n(z) = 2 log(z/2) J_n(z) - (z/2)⁻ⁿ ∑_{k<n} (n-k-1)!/k! (z/2)^(2k)
  - ∑ₖ (-1)ᵏ (ψ(k+1) + ψ(k+n+1)) (z/2)^(2k+n) / (k! (k+n)!)`. -/
theorem hasSum_besselY_natCast (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k + n) *
        (digamma (k + 1) + digamma (k + n + 1)) / (k ! * (k + n)!))
      (2 * log (z / 2) * besselJ n z - π * besselY n z -
        ∑ k ∈ Finset.range n, (n - k - 1)! / k ! * (z / 2) ^ (2 * k) / (z / 2) ^ n) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hA := hasSum_deriv_besselJ_left n hz
  have hB := (hasSum_nat_add_iff' n).mpr (hasSum_deriv_besselJ_left (-n) hz)
  have hY : π * besselY n z = deriv (fun μ => besselJ μ z) n +
      (-1) ^ n * deriv (fun μ => besselJ μ z) (-n) := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show (n : ℂ) = ((n : ℤ) : ℂ) by simp, besselY_intCast, zpow_natCast]
    field_simp
  have hJ : besselJ (-n) z = (-1) ^ n * besselJ n z := by
    simpa using besselJ_neg_int n z
  have hfin : (-1) ^ n * ∑ k ∈ Finset.range n, (-1) ^ k * (z / 2) ^ (2 * (k : ℂ) + -n) / k ! *
      deriv (fun s => (Gamma s)⁻¹) (k + -n + 1) =
        -∑ k ∈ Finset.range n, (n - k - 1)! / k ! * (z / 2) ^ (2 * k) / (z / 2) ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hc : ((n - k - 1 : ℕ) : ℂ) = n - k - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [show (k : ℂ) + -n + 1 = -((n - k - 1 : ℕ) : ℂ) by rw [hc]; ring,
      (hasDerivAt_inv_Gamma_neg_nat _).deriv, cpow_two_mul_natCast_add hz2, cpow_neg,
      cpow_natCast, ← pow_mul]
    have hsign : ((-1 : ℂ)) ^ n * ((-1) ^ k * (-1) ^ (n - k - 1)) = -1 := by
      rw [← pow_add, ← pow_add, show n + (k + (n - k - 1)) = 2 * (n - 1) + 1 by omega, pow_succ,
        pow_mul]
      norm_num
    linear_combination ((n - k - 1)! : ℂ) * (z / 2) ^ (2 * k) * ((z / 2) ^ n)⁻¹ / k ! * hsign
  have hm : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  convert hA.neg.sub (hB.mul_left ((-1) ^ n)) using 1
  · funext k
    have e₁ : (2 : ℂ) * k + n = ((2 * k + n : ℕ) : ℂ) := by push_cast; ring
    have e₂ : (2 : ℂ) * ((k + n : ℕ) : ℂ) + -n = ((2 * k + n : ℕ) : ℂ) := by push_cast; ring
    have e₃ : (k : ℂ) + n + 1 = ((k + n : ℕ) : ℂ) + 1 := by push_cast; ring
    have e₄ : ((k + n : ℕ) : ℂ) + -n + 1 = (k : ℂ) + 1 := by push_cast; ring
    rw [e₁, e₂, e₃, e₄, cpow_natCast, deriv_inv_Gamma_natCast_add_one,
      deriv_inv_Gamma_natCast_add_one, pow_add (-1 : ℂ) k n]
    push_cast
    linear_combination -((-1 : ℂ) ^ k * (z / 2) ^ (2 * k + n) * digamma ((k : ℂ) + 1) /
      (k ! * (k + n)!)) * hm
  · rw [mul_sub, hfin, hY, hJ]
    linear_combination (-log (z / 2) * besselJ n z) * hm

/-- **The logarithmic series of `Y₀`** (DLMF 10.8.2): for `z ≠ 0`, with the harmonic numbers
`Hₖ = 1 + 1/2 + ⋯ + 1/k`,
`(π/2) Y₀(z) = (log(z/2) + γ) J₀(z) - ∑ₖ (-1)ᵏ Hₖ (z/2)^(2k) / (k!)²`. -/
theorem hasSum_besselY_zero_left {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * harmonic k * (z / 2) ^ (2 * k) / (k ! : ℂ) ^ 2)
      ((log (z / 2) + Real.eulerMascheroniConstant) * besselJ 0 z - π / 2 * besselY 0 z) := by
  have h := hasSum_besselY_natCast 0 hz
  simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  convert (h.div_const 2).add ((hasSum_besselJ_zero_left z).mul_left
    (Real.eulerMascheroniConstant : ℂ)) using 1
  · funext k
    rw [digamma_nat_add_one]
    ring
  · ring

/-! ### The product formula -/

/-- **The product formula** (DLMF 10.8.3): for `z ≠ 0` and all complex orders `μ`, `ν`,
`J_μ(z) J_ν(z) = ∑ₖ (-1)ᵏ (μ + ν + k + 1)ₖ (z/2)^(2k+μ+ν) / (k! Γ(k + μ + 1) Γ(k + ν + 1))`,
the Cauchy product of the two series. -/
theorem hasSum_besselJ_mul_besselJ (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (ascPochhammer ℂ k).eval (μ + ν + k + 1) *
        (z / 2) ^ (2 * k + (μ + ν)) / (k ! * Gamma (k + μ + 1) * Gamma (k + ν + 1)))
      (besselJ μ z * besselJ ν z) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  convert (hasSum_regularizedHGFun_zero_singleton_mul (μ + 1) (ν + 1) (-(z / 2) ^ 2)).mul_left
    ((z / 2) ^ (μ + ν)) using 1
  · funext k
    rw [cpow_two_mul_natCast_add hz2, neg_pow ((z / 2) ^ 2),
      show μ + 1 + (ν + 1) + k - 1 = μ + ν + k + 1 by ring,
      show μ + 1 + k = k + μ + 1 by ring, show ν + 1 + k = k + ν + 1 by ring]
    ring
  · rw [cpow_add _ _ hz2]
    simp only [besselJ_def]
    ring

end Complex
