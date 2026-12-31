/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.QuadraticRelation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# The quadratic relation of Whittaker's function

For the regularized Whittaker function `𝐌_{κ,μ}(z)`, which is `Complex.regularizedWhittakerM κ μ z`,
this file proves
`𝐌_{κ,μ} 𝐌_{κ,-μ-1} + (1/2 + μ + κ) (1/2 + μ - κ) 𝐌_{κ,μ+1} 𝐌_{κ,-μ} = 1 / (Γ(1 + 2μ) Γ(-1 - 2μ))`
at every `z ≠ 0`, for all complex `κ` and `μ`. For `2μ ∉ ℤ` this is the relation DLMF 13.25.1
between products of the functions `M_{κ,μ} = Γ(1 + 2μ) 𝐌_{κ,μ}`. Both are the quadratic relation of
Kummer's function, by Kummer's transformation.

## Main results

* `Complex.regularizedWhittakerM_quadratic_relation`: the relation for `𝐌_{κ,μ}`, without
  restriction on the parameters.
* `Complex.whittakerM_quadratic_relation`: DLMF 13.25.1, for `2μ ∉ ℤ`.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.25(i)](https://dlmf.nist.gov/13.25.i).
* The reduction to Kummer's function is adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), `whittakerM_product` in
  `DLMF/Confluent/ProductsAddition.lean`.
-/

public section

namespace Complex

/-- A product of two regularized Whittaker functions with the same `κ` as a product of regularized
Kummer functions of opposite arguments. -/
private theorem regularizedWhittakerM_mul (κ μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ μ z * regularizedWhittakerM κ ν z =
      z ^ (1 + μ + ν) * (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z *
        regularizedHGFun {1 / 2 + ν + κ} {1 + 2 * ν} (-z)) := by
  have he : exp (-z / 2) * exp (-z / 2) * exp z = 1 := by
    rw [← exp_add, ← exp_add, ← exp_zero]
    ring_nf
  rw [regularizedWhittakerM_def, regularizedWhittakerM_def,
    regularizedHGFun_singleton_eq_exp_mul (1 / 2 + ν - κ),
    show 1 + 2 * ν - (1 / 2 + ν - κ) = 1 / 2 + ν + κ by ring,
    show 1 + μ + ν = 1 / 2 + μ + (1 / 2 + ν) by ring,
    cpow_add (1 / 2 + μ) (1 / 2 + ν) hz]
  linear_combination z ^ (1 / 2 + μ) * z ^ (1 / 2 + ν) *
    regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z *
      regularizedHGFun {1 / 2 + ν + κ} {1 + 2 * ν} (-z) * he

/-- **The quadratic relation of the regularized Whittaker function**: at every `z ≠ 0` and for all
complex `κ` and `μ`,
`𝐌_{κ,μ} 𝐌_{κ,-μ-1} + (1/2 + μ + κ) (1/2 + μ - κ) 𝐌_{κ,μ+1} 𝐌_{κ,-μ} = 1 / (Γ(1 + 2μ) Γ(-1 - 2μ))`.
The right side is `0` for `2μ ∈ ℤ`. -/
theorem regularizedWhittakerM_quadratic_relation (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ μ z * regularizedWhittakerM κ (-μ - 1) z +
        (1 / 2 + μ + κ) * (1 / 2 + μ - κ) *
          (regularizedWhittakerM κ (μ + 1) z * regularizedWhittakerM κ (-μ) z) =
      (Gamma (1 + 2 * μ))⁻¹ * (Gamma (-1 - 2 * μ))⁻¹ := by
  have h := regularizedHGFun_singleton_quadratic_relation (1 / 2 + μ - κ) (1 + 2 * μ) z
  rw [show -(1 / 2 + μ - κ) = 1 / 2 + (-μ - 1) + κ by ring,
    show -(1 + 2 * μ) = 1 + 2 * (-μ - 1) by ring,
    show 1 + (1 / 2 + μ - κ) = 1 / 2 + (μ + 1) - κ by ring,
    show 2 + (1 + 2 * μ) = 1 + 2 * (μ + 1) by ring,
    show 1 - (1 / 2 + μ - κ) = 1 / 2 + -μ + κ by ring,
    show 2 - (1 + 2 * μ) = 1 + 2 * -μ by ring] at h
  rw [regularizedWhittakerM_mul κ μ (-μ - 1) hz, regularizedWhittakerM_mul κ (μ + 1) (-μ) hz,
    show 1 + μ + (-μ - 1) = 0 by ring, show 1 + (μ + 1) + -μ = (2 : ℕ) by push_cast; ring,
    cpow_zero, cpow_natCast, show -1 - 2 * μ = 1 + 2 * (-μ - 1) by ring]
  linear_combination h

/-- **The quadratic relation of Whittaker's function** (DLMF 13.25.1): for `2μ ∉ ℤ` and `z ≠ 0`,
`M_{κ,μ} M_{κ,-μ-1} +
  (1/2 + μ + κ) (1/2 + μ - κ) / (4μ (1 + μ) (1 + 2μ)²) M_{κ,μ+1} M_{κ,-μ} = 1`. -/
theorem whittakerM_quadratic_relation (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) {z : ℂ}
    (hz : z ≠ 0) :
    whittakerM κ μ z * whittakerM κ (-μ - 1) z +
        (1 / 2 + μ + κ) * (1 / 2 + μ - κ) / (4 * μ * (1 + μ) * (1 + 2 * μ) ^ 2) *
          (whittakerM κ (μ + 1) z * whittakerM κ (-μ) z) = 1 := by
  have h₀ : μ ≠ 0 := fun h ↦ hμ 0 (by simp [h])
  have h₁ : 1 + μ ≠ 0 := fun h ↦ hμ (-2) (by push_cast; linear_combination 2 * h)
  have h₂ : 1 + 2 * μ ≠ 0 := fun h ↦ hμ (-1) (by push_cast; linear_combination h)
  have hΓ : Gamma (1 + 2 * μ) ≠ 0 :=
    Gamma_ne_zero fun n h ↦ hμ (-n - 1) (by push_cast; linear_combination h)
  have hΓ' : Gamma (-1 - 2 * μ) ≠ 0 :=
    Gamma_ne_zero fun n h ↦ hμ (n - 1) (by push_cast; linear_combination -h)
  have hΓ₂ : Gamma (1 + 2 * (μ + 1)) = 2 * (1 + μ) * ((1 + 2 * μ) * Gamma (1 + 2 * μ)) := by
    rw [← Gamma_add_one _ h₂, show 1 + 2 * μ + 1 = 2 * (1 + μ) by ring,
      ← Gamma_add_one _ (mul_ne_zero two_ne_zero h₁)]
    ring_nf
  have hΓ₂' : Gamma (1 + 2 * -μ) = -(2 * μ) * ((-1 - 2 * μ) * Gamma (-1 - 2 * μ)) := by
    rw [← Gamma_add_one _ fun h ↦ h₂ (by linear_combination -h),
      show -1 - 2 * μ + 1 = -(2 * μ) by ring,
      ← Gamma_add_one _ (neg_ne_zero.2 (mul_ne_zero two_ne_zero h₀))]
    ring_nf
  have hc : (1 / 2 + μ + κ) * (1 / 2 + μ - κ) / (4 * μ * (1 + μ) * (1 + 2 * μ) ^ 2) *
      (4 * μ * (1 + μ) * (1 + 2 * μ) ^ 2) = (1 / 2 + μ + κ) * (1 / 2 + μ - κ) :=
    div_mul_cancel₀ _ (by simp [h₀, h₁, h₂])
  have h := regularizedWhittakerM_quadratic_relation κ μ hz
  have hinv : Gamma (1 + 2 * μ) * Gamma (-1 - 2 * μ) *
      ((Gamma (1 + 2 * μ))⁻¹ * (Gamma (-1 - 2 * μ))⁻¹) = 1 := by
    rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hΓ hΓ')]
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM]
  rw [hΓ₂, hΓ₂', show 1 + 2 * (-μ - 1) = -1 - 2 * μ by ring]
  linear_combination Gamma (1 + 2 * μ) * Gamma (-1 - 2 * μ) * h + hinv +
    Gamma (1 + 2 * μ) * Gamma (-1 - 2 * μ) *
      (regularizedWhittakerM κ (μ + 1) z * regularizedWhittakerM κ (-μ) z) * hc

end Complex
