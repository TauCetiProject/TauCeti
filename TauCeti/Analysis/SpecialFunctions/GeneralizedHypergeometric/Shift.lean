/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral

/-!
# Parameter shifts of the principal branch of `ₚF_q`

The shifts of `Complex.regularizedHGFun` extend to identities of
`Complex.regularizedGeneralizedHypergeometric` on its full domain. For `p = q + 1` this uses
uniqueness of the principal continuation; for `p ≤ q` the coefficient identities can be summed
on the whole plane. Neither identity divides by a parameter, so one can use them to transport
estimates from the region of validity of Euler's integral even to poles of the Gamma factors.

These are the analogues of DLMF 15.5.15 and 15.5.16_5 for the regularized `ₚF_q`.
-/

public section

namespace Complex

/-- Raise a lower parameter `b₀` by one in both terms, also raising the upper parameter `a₁`
in the second term. This holds for all parameters, on the cut plane when `p = q + 1` and on
the entire plane when `p ≤ q`. -/
theorem regularizedGeneralizedHypergeometric_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : a.card = b.card + 1 → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (a₁ ::ₘ a) (b₀ ::ₘ b) z =
      (b₀ - a₁) * regularizedGeneralizedHypergeometric (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) z +
        a₁ * regularizedGeneralizedHypergeometric ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) z := by
  rcases h.lt_or_eq with h | h
  · have hc (x y : ℂ) : (x ::ₘ a).card ≤ (y ::ₘ b).card := by simpa using Nat.lt_succ_iff.mp h
    simp (disch := simp [h.ne]) only [regularizedGeneralizedHypergeometric_of_card_ne]
    exact (hasSum_regularizedHGFun (hc _ _) z).unique <|
      hasSum_regularizedHGFunCoeff_shift_bottom (hasSum_regularizedHGFun (hc _ _) z)
        (hasSum_regularizedHGFun (hc _ _) z)
  · have hf (x : ℂ) := isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (a := x ::ₘ a) (b := (b₀ + 1) ::ₘ b) (by simp [h])
    exact ((hf a₁).shift_bottom h.le (hf (a₁ + 1))).eqOn_regularizedGeneralizedHypergeometric
      (by simp [h]) (hz h)

/-- Raise an upper parameter `a₀` by one in both terms. The correction term shifts every
other parameter and has a factor `z` times the product of the remaining upper parameters.
This holds on the cut plane when `p = q + 1` and on the entire plane when `p ≤ q`. -/
theorem regularizedGeneralizedHypergeometric_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : a.card = b.card + 1 → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (a₀ ::ₘ a) (b₀ ::ₘ b) z =
      regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) z -
        z * a.prod * regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a.map (· + 1))
          ((b₀ + 1) ::ₘ b.map (· + 1)) z := by
  rcases h.lt_or_eq with h | h
  · have hc (x : ℂ) : (x ::ₘ a).card ≤ (b₀ ::ₘ b).card := by simpa using Nat.lt_succ_iff.mp h
    have hc' : ((a₀ + 1) ::ₘ a.map (· + 1)).card ≤ ((b₀ + 1) ::ₘ b.map (· + 1)).card := by
      simpa using Nat.lt_succ_iff.mp h
    simp (disch := simp [h.ne]) only [regularizedGeneralizedHypergeometric_of_card_ne]
    exact (hasSum_regularizedHGFun (hc _) z).unique <|
      hasSum_regularizedHGFunCoeff_shift_top (hasSum_regularizedHGFun (hc _) z)
        (hasSum_regularizedHGFun hc' z)
  · have hf := isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (a := (a₀ + 1) ::ₘ a) (b := b₀ ::ₘ b) (by simp [h])
    exact (hf.shift_top h.le (isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (by simp [h]))).eqOn_regularizedGeneralizedHypergeometric (by simp [h]) (hz h)

end Complex
