/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.Complex.Periodic.Basic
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

with `q^{1/4} = e^{iπτ/4}` and
`Dₙ = 1 - 2 q^{2n-1} cos 2ζ + q^{4n-2}`, the factors of the product of `θ₄`. The products
converge unconditionally. The prefactors are the `k^{-1/2}`, `k′^{1/2} k^{-1/2}` and `k′^{1/2}` of
the sources, with the roots `θ₂(0)/θ₃(0)` of `k` and `θ₄(0)/θ₃(0)` of `k′`. The zeros of
`θ₄(ζ|τ)` are the poles of the three functions; there a denominator `Dₙ` vanishes, and the
products are not stated.

## Main results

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
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  have hq := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  exact ((hasProdLocallyUniformlyOn_cos hq).hasProd (Set.mem_univ ζ)).div₀
    ((hasProdLocallyUniformlyOn_cos hq).hasProd (Set.mem_univ ζ)) (right_ne_zero_of_mul hζ)

/-! ### The products -/

/-- **The product of `sn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`sn(θ₃²(0|τ) ζ | τ) = θ₃(0|τ)/θ₂(0|τ) · 2 q^{1/4} sin ζ ·
∏_{n ≥ 1} (1 - 2 q^{2n} cos 2ζ + q^{4n}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the product
converges unconditionally. Here `q^{1/4} = e^{iπτ/4}`. -/
private theorem exists_hasProd_jacobiSnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiSnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * sin ζ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiSnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  simp only [← pow_mul, Nat.mul_add, mul_one]
  -- Keep the theta-constant quotient intact while cancelling the shared Euler product.
  generalize jacobiThetaThree 0 τ / jacobiThetaTwo 0 τ = A
  field_simp [left_ne_zero_of_mul hζ, right_ne_zero_of_mul hζ]
  ring_nf

/-- **The product of `cn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`cn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₂(0|τ) · 2 q^{1/4} cos ζ ·
∏_{n ≥ 1} (1 + 2 q^{2n} cos 2ζ + q^{4n}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the product
converges unconditionally. Here `q^{1/4} = e^{iπτ/4}`. -/
private theorem exists_hasProd_jacobiCnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 4)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiCnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ * 2 * cexp (π * I * τ / 4) * cos ζ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ) ^ 2)).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiCnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ]
  simp only [← pow_mul, Nat.mul_add, mul_one]
  -- Keep the theta-constant quotient intact while cancelling the shared Euler product.
  generalize jacobiThetaFour 0 τ / jacobiThetaTwo 0 τ = A
  field_simp [left_ne_zero_of_mul hζ, right_ne_zero_of_mul hζ]
  ring_nf

/-- **The product of `dn`** (Whittaker–Watson §22.5): where `θ₄(ζ|τ) ≠ 0`, with `q = e^{iπτ}`,
`dn(θ₃²(0|τ) ζ | τ) = θ₄(0|τ)/θ₃(0|τ) ·
∏_{n ≥ 1} (1 + 2 q^{2n-1} cos 2ζ + q^{4n-2}) / (1 - 2 q^{2n-1} cos 2ζ + q^{4n-2})`, and the
product converges unconditionally. -/
private theorem exists_hasProd_jacobiDnTau (hζ : jacobiThetaFour ζ τ ≠ 0) :
    ∃ P, HasProd (fun n : ℕ ↦
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) + cexp (π * I * τ) ^ (4 * n + 2)) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * ζ) +
            cexp (π * I * τ) ^ (4 * n + 2))) P ∧
      jacobiDnTau τ (jacobiThetaThree 0 τ ^ 2 * ζ) =
        jacobiThetaFour 0 τ / jacobiThetaThree 0 τ * P := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hζ
  refine ⟨_, (hasProd_cos_div hζ (-cexp (π * I * τ))).congr_fun fun n ↦ by ring, ?_⟩
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ] at hζ
  rw [jacobiDnTau_jacobiThetaThree_zero_sq_mul, jacobiThetaThree_eq_mul_tprod_cos hτ ζ,
    jacobiThetaFour_eq_mul_tprod_cos hτ ζ, mul_div_mul_left _ _ (left_ne_zero_of_mul hζ)]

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
  have hq (m : ℕ) : q (m : ℂ) = cexp (π * I * τ) ^ m :=
    exp_mul_natCast (π * I * τ) m
  have h1 (n : ℕ) : q (2 * (n + 1)) = cexp (π * I * τ) ^ (2 * n + 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_one] using hq (2 * n + 2)
  have h2 (n : ℕ) : q (4 * (n + 1)) = cexp (π * I * τ) ^ (4 * n + 4) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, mul_one] using hq (4 * n + 4)
  have h3 (n : ℕ) : q (2 * n + 1) = cexp (π * I * τ) ^ (2 * n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hq (2 * n + 1)
  have h4 (n : ℕ) : q (4 * n + 2) = cexp (π * I * τ) ^ (4 * n + 2) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hq (4 * n + 2)
  have hquarter : q (1 / 4) = cexp (π * I * τ / 4) := by simp only [q, mul_one_div]
  simp only [den, h1, h2, h3, h4, hquarter, u]
  exact ⟨exists_hasProd_jacobiSnTau hζ, exists_hasProd_jacobiCnTau hζ,
    exists_hasProd_jacobiDnTau hζ⟩

end TauCeti
