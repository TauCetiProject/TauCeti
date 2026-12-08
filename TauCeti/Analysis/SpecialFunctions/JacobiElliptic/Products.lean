/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.Complex.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.LogDeriv
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Infinite products for the Jacobian elliptic functions

With `u = θ₃²(0|τ) ζ` (that is, `ζ = πu/(2K)`) and the nome `q = e^{iπτ}`, the Jacobian elliptic
functions `sn`, `cn`, `dn` are quotients of theta functions at `ζ` (DLMF 22.2.4–22.2.6),

  `sn u = θ₃(0)/θ₂(0) · θ₁(ζ)/θ₄(ζ)`, `cn u = θ₄(0)/θ₂(0) · θ₂(ζ)/θ₄(ζ)`,
  `dn u = θ₄(0)/θ₃(0) · θ₃(ζ)/θ₄(ζ)`,

and dividing the cosine products of the theta functions gives, where `θ₄(ζ|τ) ≠ 0`,

  `sn u = θ₃(0)/θ₂(0) · 2 q^{1/4} sin ζ ∏_{n ≥ 1} (1 - 2 q^{2n} cos 2ζ + q^{4n}) / Dₙ`,
  `cn u = θ₄(0)/θ₂(0) · 2 q^{1/4} cos ζ ∏_{n ≥ 1} (1 + 2 q^{2n} cos 2ζ + q^{4n}) / Dₙ`,
  `dn u = θ₄(0)/θ₃(0) · ∏_{n ≥ 1} (1 + 2 q^{2n-1} cos 2ζ + q^{4n-2}) / Dₙ`,

with `Dₙ = 1 - 2 q^{2n-1} cos 2ζ + q^{4n-2}`, the factors of the product of `θ₄`. The products
converge unconditionally. The prefactors are the `k^{-1/2}`, `k′^{1/2} k^{-1/2}` and `k′^{1/2}` of
the sources, with the roots `θ₂(0)/θ₃(0)` of `k` and `θ₄(0)/θ₃(0)` of `k′`. The zeros of
`θ₄(ζ|τ)` are the poles of the three functions; there a denominator `Dₙ` vanishes, and the
products are not stated.

## Main results

* `TauCeti.jacobiSnTau_jacobiThetaThree_zero_sq_mul`,
  `TauCeti.jacobiCnTau_jacobiThetaThree_zero_sq_mul`,
  `TauCeti.jacobiDnTau_jacobiThetaThree_zero_sq_mul`: `sn`, `cn`, `dn` at `θ₃²(0|τ) ζ` as
  quotients of theta functions at `ζ`.
* `TauCeti.exists_hasProd_jacobiSnTau`, `TauCeti.exists_hasProd_jacobiCnTau`,
  `TauCeti.exists_hasProd_jacobiDnTau`: the three products, with the factors written in powers
  `qᵐ` of the nome.
* `TauCeti.hasProd_jacobiSnTau`: the three products together, with the factors written with
  `q^a = e^{iπτa}`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §22.5, p. 508.
* K. Chandrasekharan, *Elliptic Functions*, Grundlehren 281, Springer, 1985, Ch. VII, §5,
  p. 105.
* NIST *Digital Library of Mathematical Functions*, §22.2, 22.2.4–22.2.6.
-/

public section

open Complex
open scoped Real

namespace TauCeti

variable {τ ζ : ℂ}

/-! ### The Jacobian elliptic functions as quotients of theta functions -/

/-- `sn(θ₃²(0|τ) ζ | τ) = θ₃(0|τ)/θ₂(0|τ) · θ₁(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.4). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiSnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaOne ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_s, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3), deriv_jacobiThetaOne_zero]
  field_simp

/-- `cn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₂(0|τ) · θ₂(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.5). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiCnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * (jacobiThetaTwo ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_c, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-- `dn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₃(0|τ) · θ₃(ζ|τ)/θ₄(ζ|τ)` (DLMF 22.2.6). For `τ.im ≤ 0` both
sides are `0`. -/
theorem jacobiDnTau_jacobiThetaThree_zero_sq_mul (τ ζ : ℂ) :
    jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
      jacobiThetaFour 0 τ / jacobiThetaThree 0 τ *
        (jacobiThetaThree ζ τ / jacobiThetaFour ζ τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ, jacobiThetaFour_undef _ hτ]
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  simp only [jacobiGlaisherTau_def, nevilleTheta_d, nevilleTheta_n]
  rw [mul_div_cancel_left₀ ζ (pow_ne_zero 2 h3)]
  field_simp

/-! ### Quotients of cosine products -/

/-- Where `θ₄(ζ|τ) ≠ 0`, the quotient of the cosine product with parameter `b` by the cosine
product of `θ₄` is the product of the quotients of their factors. -/
private theorem hasProd_cos_div (hζ : jacobiThetaFour ζ τ ≠ 0) (b : ℂ) :
    HasProd
      (fun k : ℕ ↦ (1 - 2 * (b * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (b * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) /
        (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2))
      ((∏' k : ℕ, (1 - 2 * (b * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (b * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) /
        ∏' k : ℕ, (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * ζ) +
          (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hζ (jacobiThetaFour_undef ζ h)
  have hq := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  exact (hasProd_tprod_cos hq ζ).div₀ (hasProd_tprod_cos hq ζ) (right_ne_zero_of_mul hζ)

/-- Cancelling the Euler product, given in the two forms `E₁ = ∏ (1 - (q²)^{n+1})` and
`E₄ = ∏ (1 - q^{2n+2})`, in the quotient of the cosine products of `θ₁` or `θ₂` and of `θ₄`. -/
private theorem mul_two_mul_mul_mul_div_mul {a c E₁ E₄ s T₁ T₄ : ℂ} (hE : E₁ = E₄)
    (hE₄ : E₄ ≠ 0) :
    a * (2 * c * E₁ * (s * T₁) / (E₄ * T₄)) = a * 2 * c * s * (T₁ / T₄) := by
  subst hE
  rw [show 2 * c * E₁ * (s * T₁) = E₁ * (2 * c * (s * T₁)) by ring, mul_div_mul_left _ _ hE₄]
  ring

/-! ### The products -/

/-- **The product of `sn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`sn(θ₃²(0|τ) ζ | τ) = θ₃(0|τ)/θ₂(0|τ) · 2 q^{1/4} sin ζ ·
∏_{n ≥ 1} (1 - 2 q^{2n} cos 2ζ + q^{4n}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the product
converges unconditionally. -/
theorem exists_hasProd_jacobiSnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * sin ζ * P := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hζ (jacobiThetaFour_undef ζ h)
  refine ⟨_, (hasProd_cos_div hζ (cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiSnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  exact mul_two_mul_mul_mul_div_mul (tprod_congr fun n ↦ by ring) (left_ne_zero_of_mul hζ)

/-- **The product of `cn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`cn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₂(0|τ) · 2 q^{1/4} cos ζ ·
∏_{n ≥ 1} (1 + 2 q^{2n} cos 2ζ + q^{4n}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the product
converges unconditionally. -/
theorem exists_hasProd_jacobiCnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * cos ζ * P := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hζ (jacobiThetaFour_undef ζ h)
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiCnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  exact mul_two_mul_mul_mul_div_mul (tprod_congr fun n ↦ by ring) (left_ne_zero_of_mul hζ)

/-- **The product of `dn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`dn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₃(0|τ) ·
∏_{n ≥ 1} (1 + 2 q^{2n-1} cos 2ζ + q^{4n-2}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the
product converges unconditionally. -/
theorem exists_hasProd_jacobiDnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 2)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaThree 0 τ * P := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hζ (jacobiThetaFour_undef ζ h)
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ))).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiDnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaThree_eq_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ, mul_div_mul_left _ _ (left_ne_zero_of_mul hζ)]

/-- `e^{iπτc} = qᵐ` with `q = e^{iπτ}` when the complex number `c` is the natural number `m`. -/
private theorem exp_pi_mul_I_mul_eq_pow (τ : ℂ) {c : ℂ} {m : ℕ} (hc : c = m) :
    cexp (π * I * τ * c) = cexp (π * I * τ) ^ m := by
  rw [hc, ← exp_natCast_mul, mul_comm]

/-- **The products of `sn`, `cn` and `dn`** (Whittaker–Watson §22.5; Chandrasekharan Ch. VII §5):
with `u = θ₃²(0|τ) ζ`, `q^a = e^{iπτa}` and `Dₙ = 1 - 2 q^{2n-1} cos 2ζ + q^{4n-2}`, where
`θ₄(ζ|τ) ≠ 0`,

  `sn u = θ₃(0)/θ₂(0) · 2 q^{1/4} sin ζ ∏_{n ≥ 1} (1 - 2 q^{2n} cos 2ζ + q^{4n}) / Dₙ`,
  `cn u = θ₄(0)/θ₂(0) · 2 q^{1/4} cos ζ ∏_{n ≥ 1} (1 + 2 q^{2n} cos 2ζ + q^{4n}) / Dₙ`,
  `dn u = θ₄(0)/θ₃(0) · ∏_{n ≥ 1} (1 + 2 q^{2n-1} cos 2ζ + q^{4n-2}) / Dₙ`,

each product converging unconditionally. -/
theorem hasProd_jacobiSnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    let q : ℂ → ℂ := fun a ↦ cexp (π * I * τ * a)
    let u := jacobiThetaThree 0 τ ^ 2 * ζ
    let den : ℕ → ℂ := fun n ↦ 1 - 2 * q (2 * n + 1) * cos (2 * ζ) + q (4 * n + 2)
    (∃ P, HasProd (fun n : ℕ ↦
        (1 - 2 * q (2 * (n + 1)) * cos (2 * ζ) + q (4 * (n + 1))) / den n) P ∧
      jacobiSnTau τ u = jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * 2 * q (1 / 4) *
        sin ζ * P) ∧
    (∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * q (2 * (n + 1)) * cos (2 * ζ) + q (4 * (n + 1))) / den n) P ∧
      jacobiCnTau τ u = jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * 2 * q (1 / 4) *
        cos ζ * P) ∧
    (∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * q (2 * n + 1) * cos (2 * ζ) + q (4 * n + 2)) / den n) P ∧
      jacobiDnTau τ u = jacobiThetaFour 0 τ / jacobiThetaThree 0 τ * P) := by
  intro q u den
  have h1 (n : ℕ) : q (2 * (n + 1)) = cexp (π * I * τ) ^ (2 * n + 2) :=
    exp_pi_mul_I_mul_eq_pow τ (by push_cast; ring)
  have h2 (n : ℕ) : q (4 * (n + 1)) = cexp (π * I * τ) ^ (4 * n + 4) :=
    exp_pi_mul_I_mul_eq_pow τ (by push_cast; ring)
  have h3 (n : ℕ) : q (2 * n + 1) = cexp (π * I * τ) ^ (2 * n + 1) :=
    exp_pi_mul_I_mul_eq_pow τ (by push_cast; ring)
  have h4 (n : ℕ) : q (4 * n + 2) = cexp (π * I * τ) ^ (4 * n + 2) :=
    exp_pi_mul_I_mul_eq_pow τ (by push_cast; ring)
  have h5 : q (1 / 4) = cexp (π * I * τ / 4) := by simp only [q, mul_one_div]
  simp only [den, h1, h2, h3, h4, h5, u]
  exact ⟨exists_hasProd_jacobiSnTau hζ, exists_hasProd_jacobiCnTau hζ,
    exists_hasProd_jacobiDnTau hζ⟩

end TauCeti
