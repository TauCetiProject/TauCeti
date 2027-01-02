/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative

/-!
# The quadratic relation of Kummer's function

For the regularized Kummer function `𝐌(a, b, z)`, which is `Complex.regularizedHGFun {a} {b} z`,
this file proves
`𝐌(a, b, z) 𝐌(-a, -b, -z) - a (a - b) z² 𝐌(1 + a, 2 + b, z) 𝐌(1 - a, 2 - b, -z) = 1 / (Γ(b) Γ(-b))`
for all complex `a`, `b` and `z`. For `b ∉ ℤ` this is the relation DLMF 13.12.1 between the products
of the functions `M(a, b, z) = Γ(b) 𝐌(a, b, z)`.

## Main results

* `Complex.regularizedHGFun_singleton_quadratic_relation`: the relation for `𝐌`, without
  restriction on the parameters.
* `Complex.kummer_quadratic_relation`: DLMF 13.12.1, for `b ∉ ℤ`.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.12](https://dlmf.nist.gov/13.12).
* The proof, by differentiation and the contiguous relations, is adapted from B. Braams, `lean-DLMF`
  (<https://github.com/bjbraams/lean-DLMF>), `kummerM_product` in
  `DLMF/Confluent/ProductsAddition.lean`.
-/

public section

namespace Complex

/-- **The quadratic relation of the regularized Kummer function**, for all complex `a`, `b`, `z`:
`𝐌(a, b, z) 𝐌(-a, -b, -z) - a (a - b) z² 𝐌(1 + a, 2 + b, z) 𝐌(1 - a, 2 - b, -z)` does not depend on
`z` and equals `1 / (Γ(b) Γ(-b))`, which is `0` for `b ∈ ℤ`. -/
theorem regularizedHGFun_singleton_quadratic_relation (a b z : ℂ) :
    regularizedHGFun {a} {b} z * regularizedHGFun {-a} {-b} (-z) -
        a * (a - b) * z ^ 2 *
          (regularizedHGFun {1 + a} {2 + b} z * regularizedHGFun {1 - a} {2 - b} (-z)) =
      (Gamma b)⁻¹ * (Gamma (-b))⁻¹ := by
  have hd (a b w : ℂ) : HasDerivAt (regularizedHGFun {a} {b})
      (deriv (regularizedHGFun {a} {b}) w) w :=
    (hasDerivAt_regularizedHGFun_singleton a b w).differentiableAt.hasDerivAt
  have hdn (a b w : ℂ) : HasDerivAt (fun w ↦ regularizedHGFun {a} {b} (-w))
      (-deriv (regularizedHGFun {a} {b}) (-w)) w := by
    simpa [Function.comp_def] using (hd a b (-w)).comp w (hasDerivAt_neg w)
  have hlow (a b w : ℂ) : w * deriv (regularizedHGFun {a} {b}) w =
      regularizedHGFun {a} {b - 1} w - (b - 1) * regularizedHGFun {a} {b} w := by
    have h := sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right (a := {a}) (b := {b})
      (by simp) (Multiset.mem_singleton_self b) w
    rw [Multiset.erase_singleton, Multiset.cons_zero] at h
    linear_combination h
  -- The derivative of the left side vanishes, by the lowering and the contiguous relations.
  have hder (w : ℂ) : HasDerivAt (fun w ↦
      regularizedHGFun {a} {b} w * regularizedHGFun {-a} {-b} (-w) -
        a * (a - b) * w ^ 2 *
          (regularizedHGFun {1 + a} {2 + b} w * regularizedHGFun {1 - a} {2 - b} (-w))) 0 w := by
    refine (((hd a b w).mul (hdn (-a) (-b) w)).sub
      (((hasDerivAt_pow 2 w).const_mul (a * (a - b))).mul
        ((hd (1 + a) (2 + b) w).mul (hdn (1 - a) (2 - b) w)))).congr_deriv ?_
    have hR := hlow (1 + a) (2 + b) w
    have hS := hlow (1 - a) (2 - b) (-w)
    have hP := regularizedHGFun_singleton_sub_mul_add_one_left a b w
    have hQ := regularizedHGFun_singleton_sub_mul_add_one_left (-a) (-b) (-w)
    rw [show (2 + b - 1 : ℂ) = b + 1 by ring, add_comm 1 a, add_comm 2 b] at hR
    rw [show (2 - b - 1 : ℂ) = 1 - b by ring] at hS
    rw [neg_add_eq_sub, neg_add_eq_sub, neg_add_eq_sub] at hQ
    simp only [Pi.mul_apply, deriv_regularizedHGFun_singleton a b,
      deriv_regularizedHGFun_singleton (-a) (-b), neg_add_eq_sub, add_comm 1 a, add_comm 2 b]
    push_cast
    linear_combination
      (-a * (a - b) * w * regularizedHGFun {1 - a} {2 - b} (-w)) * hR -
        a * (a - b) * w * regularizedHGFun {a + 1} {b + 2} w * hS +
      a * regularizedHGFun {a + 1} {b + 1} w * hQ +
      a * regularizedHGFun {1 - a} {1 - b} (-w) * hP
  have h := is_const_of_deriv_eq_zero (fun w ↦ (hder w).differentiableAt) (fun w ↦ (hder w).deriv)
    z 0
  simpa [regularizedHGFun_zero] using h

/-- **The quadratic relation of Kummer's function** (DLMF 13.12.1), in terms of
`M(a, b, z) = Γ(b) 𝐌(a, b, z)`: for `b ∉ ℤ`,
`M(a, b, z) M(-a, -b, -z) +
  a (a - b) z² / (b² (1 - b²)) M(1 + a, 2 + b, z) M(1 - a, 2 - b, -z) = 1`. -/
theorem kummer_quadratic_relation (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (z : ℂ) :
    Gamma b * regularizedHGFun {a} {b} z * (Gamma (-b) * regularizedHGFun {-a} {-b} (-z)) +
        a * (a - b) * z ^ 2 / (b ^ 2 * (1 - b ^ 2)) *
          (Gamma (2 + b) * regularizedHGFun {1 + a} {2 + b} z) *
            (Gamma (2 - b) * regularizedHGFun {1 - a} {2 - b} (-z)) = 1 := by
  have h₀ : b ≠ 0 := by simpa using hb 0
  have h₁ : 1 + b ≠ 0 := fun h ↦ hb (-1) (by push_cast; linear_combination h)
  have h₂ : 1 - b ≠ 0 := fun h ↦ hb 1 (by push_cast; linear_combination -h)
  have hΓ : Gamma b ≠ 0 := Gamma_ne_zero fun n ↦ by simpa using hb (-n)
  have hΓ' : Gamma (-b) ≠ 0 := Gamma_ne_zero fun n h ↦ hb n (by simpa using h)
  have hΓ₂ : Gamma (2 + b) = (1 + b) * (b * Gamma b) := by
    rw [← Gamma_add_one b h₀, add_comm b 1, ← Gamma_add_one _ h₁]
    ring_nf
  have hΓ₂' : Gamma (2 - b) = (1 - b) * (-b * Gamma (-b)) := by
    rw [← Gamma_add_one (-b) (neg_ne_zero.2 h₀), neg_add_eq_sub, ← Gamma_add_one _ h₂]
    ring_nf
  have h₃ : 1 - b ^ 2 ≠ 0 := by
    rw [show 1 - b ^ 2 = (1 + b) * (1 - b) by ring]
    exact mul_ne_zero h₁ h₂
  have hc : a * (a - b) * z ^ 2 / (b ^ 2 * (1 - b ^ 2)) * (b ^ 2 * (1 - b ^ 2)) =
      a * (a - b) * z ^ 2 := div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 h₀) h₃)
  have h := regularizedHGFun_singleton_quadratic_relation a b z
  have hinv : Gamma b * Gamma (-b) * ((Gamma b)⁻¹ * (Gamma (-b))⁻¹) = 1 := by
    rw [← mul_inv, mul_inv_cancel₀ (mul_ne_zero hΓ hΓ')]
  rw [hΓ₂, hΓ₂']
  linear_combination Gamma b * Gamma (-b) * h + hinv - Gamma b * Gamma (-b) *
    (regularizedHGFun {1 + a} {2 + b} z * regularizedHGFun {1 - a} {2 - b} (-z)) * hc

end Complex
