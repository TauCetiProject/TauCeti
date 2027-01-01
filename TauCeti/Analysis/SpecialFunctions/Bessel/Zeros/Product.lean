/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.GrowthOrder
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zeros.Reality
import TauCeti.Analysis.Complex.CanonicalProduct.Quadratic.Divisor
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Hadamard.OrderOne
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The product of `J_ν` over its positive zeros

For real `ν > -1`, the normalized Bessel function satisfies `𝔧_ν(0) = 1` and
`𝔧_ν(z) = Γ(ν + 1) (z/2)^{-ν} J_ν(z)` for `z ≠ 0`. Its product over the positive zeros of `J_ν` is

`𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)`,

for all complex `z` (DLMF 10.21.15).

*Product.* `𝔧_ν` is an even entire function of order at most one with `𝔧_ν(0) = 1`, so Hadamard's
factorization has no exponential factor. Its zeros are the points `±j_{ν,k}`, all simple, and the
factors at opposite zeros are multiplied together.

## Main results

* `TauCeti.hasProd_besselJNormalized`: `𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)` for real `ν > -1` and all
  complex `z`.
* `Real.hasProd_besselJ`: the same product for `Γ(ν + 1) J_ν(z) / (z/2)^ν`, `z ≠ 0`.

## References

* NIST *Digital Library of Mathematical Functions*, 10.21.15, <https://dlmf.nist.gov/10.21>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §4.14,
  (4.14.4), p. 228.

The proof of the product is adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Bessel/CanonicalProduct.lean`; the reality of
the zeros is `im_eq_zero_of_besselJ_eq_zero` in `DLMF/Bessel/DiniZeros.lean` there.
-/

public section

open Complex Set

namespace TauCeti

/-- **The infinite product of the normalized Bessel function**: for real `ν > -1` and all complex
`z`, `𝔧_ν(z) = ∏ₖ (1 - z² / j_{ν,k}²)`, the product over the positive zeros of `J_ν`. -/
theorem hasProd_besselJNormalized {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / (Real.besselJZero ν (k + 1) : ℂ) ^ 2)
      (besselJNormalized ν z) := by
  have hΓ := Gamma_ofReal_add_one_ne_zero hν
  have h1 := besselJNormalized_zero_right hΓ
  have hf := differentiable_besselJNormalized (ν : ℂ)
  have hford := orderLE_besselJNormalized (ν : ℂ)
  have hfa : AnalyticOnNhd ℂ (besselJNormalized ν) univ := fun w _ ↦ hf.analyticAt w
  have heven : (besselJNormalized ν).Even := besselJNormalized_neg ν
  have h0 : besselJNormalized ν 0 ≠ 0 := h1.symm ▸ one_ne_zero
  have hprod := hasProd_divisorProductOne_of_neg_eq
    (fun ρ ↦ congrArg Int.toNat (hfa.divisor_neg_eq_of_even heven ρ))
    (hford.summable_divisor_toNat_mul_norm_inv_sq hf one_lt_two)
    (a := fun k : ℕ ↦ (Real.besselJZero ν (k + 1) : ℂ)) (fun k l h ↦ ?_)
    (fun ρ hρ _ ↦ (besselJNormalized_ofReal_eq_zero_iff hν).1 ?_) z
  · rw [hford.eq_mul_divisorProductOne_of_even hf h0 heven, h1, one_mul]
    refine hprod.congr_fun fun k ↦ ?_
    -- The zeros are simple, so every factor has multiplicity one.
    have hzero := (besselJNormalized_ofReal_eq_zero_iff hν).2 ⟨k, rfl⟩
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfa.meromorphicOn (hfa _ (mem_univ _))
      (mem_univ _), analyticOrderNatAt,
      (hfa _ (mem_univ _)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero
        (deriv_besselJNormalized_ne_zero_of_eq_zero hΓ hzero)]
    simp
  · have h' : Real.besselJZero ν (k + 1) ^ 2 = Real.besselJZero ν (l + 1) ^ 2 := by
      dsimp only at h
      exact_mod_cast h
    exact (Real.strictMono_besselJZero_add_one ν).injective ((sq_eq_sq₀
      (Real.besselJZero_pos ν _).le (Real.besselJZero_pos ν _).le).1 h')
  · by_contra hne
    exact hρ.ne' ((hf.analyticAt ρ).divisor_apply_eq_zero hne)

end TauCeti

namespace Real

/-- **The infinite product of `J_ν`** (DLMF 10.21.15): for real `ν > -1` and complex `z ≠ 0`,
`Γ(ν + 1) J_ν(z) / (z/2)^ν = ∏ₖ (1 - z² / j_{ν,k}²)`, with the principal power. -/
theorem hasProd_besselJ {ν : ℝ} (hν : -1 < ν) {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun k : ℕ ↦ 1 - z ^ 2 / (besselJZero ν (k + 1) : ℂ) ^ 2)
      (Complex.Gamma (ν + 1) * Complex.besselJ ν z / (z / 2) ^ (ν : ℂ)) := by
  rw [← TauCeti.cpow_mul_besselJNormalized,
    mul_div_cancel_left₀ _ (by simp [cpow_eq_zero_iff, hz])]
  exact TauCeti.hasProd_besselJNormalized hν z

end Real
