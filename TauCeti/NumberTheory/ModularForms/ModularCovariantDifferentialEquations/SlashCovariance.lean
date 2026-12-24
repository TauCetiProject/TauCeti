/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SecondOrderFrobenius
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Slash covariance of second-order Serre operators

For a holomorphic function `F` on the upper half-plane, the second-order Serre operator

`L F = ∂_(k+2) (∂_k F) + B₁ ∂_k F + B₀ F`

of `TauCeti.ModularCovariantDifferentialEquations.secondOrderSerreOperator` satisfies, for every
`γ ∈ SL(2, ℤ)`,

`(L F) ∣[k + 4] γ = L' (F ∣[k] γ)`, where `L'` has coefficients `B₁ ∣[2] γ` and `B₀ ∣[4] γ`.

So when `B₁` and `B₀` are invariant of weights `2` and `4` under `γ`, the weight-`k` slash by
`γ` maps solutions of `L F = 0` to solutions.

A constant first coefficient `B₁ = β ≠ 0` is not of weight two: `β ∣[2] S = β τ⁻²`. For such an
operator, `F` and `F ∣[k] S` both solve `L F = 0` (with `B₀` of weight four under `S`) only when
`∂_k F = 0`. In weight `12` with `B₀ = 0`, the discriminant `Δ` solves the equation for every `β`
since `∂₁₂ Δ = 0`, and the holomorphic `F` with `∂₁₂ F = 0` are exactly the multiples of `Δ`.
Hence, for `β ≠ 0`, the solutions `F` such that `F ∣[12] S` is again a solution are exactly the
multiples of `Δ`: `S` does not act on the solution space of this equation unless it is a line
of multiples of `Δ`.

## Main results

* `secondOrderSerreOperator_slash`: slash covariance of the operator.
* `secondOrderSerreOperator_slash_eq_zero`: invariant coefficients preserve solutions.
* `serreDerivative_eq_zero_of_slash_S`: the obstruction for a constant `B₁ = β ≠ 0`.
* `eq_smul_discriminant_of_serreDerivative_eq_zero`: `∂₁₂ F = 0` forces `F = c Δ`.
* `secondOrderSerreOperator_const_slash_S_iff`: for `β ≠ 0`, `F` and `F ∣[12] S` both solve
  the weight-`12` equation with `B₁ = β`, `B₀ = 0` if and only if `F` is a multiple of `Δ`.

## References

* T. Gannon, _The theory of vector-valued modular forms for the modular group_,
  arXiv:1310.4458, §2.4, equation (15), and §3.
-/

public noncomputable section

open Complex UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold ModularForm

namespace TauCeti.ModularCovariantDifferentialEquations

open Derivative

/-- The second-order Serre operator as a sum of functions. -/
theorem secondOrderSerreOperator_eq (k : ℂ) (B₁ B₀ F : ℍ → ℂ) :
    secondOrderSerreOperator k B₁ B₀ F =
      serreDerivative (k + 2) (serreDerivative k F) + B₁ * serreDerivative k F + B₀ * F := by
  ext τ
  simp only [secondOrderSerreOperator_apply, Pi.add_apply, Pi.mul_apply]

/-- **Slash covariance of the second-order Serre operator.** For holomorphic `F` and
`γ ∈ SL(2, ℤ)`, the weight-`(k + 4)` slash of `L F` is the operator with coefficients
`B₁ ∣[2] γ`, `B₀ ∣[4] γ` applied to the weight-`k` slash of `F`. -/
theorem secondOrderSerreOperator_slash {k : ℤ} {B₁ B₀ F : ℍ → ℂ} (hF : MDiff F)
    (γ : SL(2, ℤ)) :
    secondOrderSerreOperator k B₁ B₀ F ∣[k + 4] γ =
      secondOrderSerreOperator k (B₁ ∣[(2 : ℤ)] γ) (B₀ ∣[(4 : ℤ)] γ) (F ∣[k] γ) := by
  have h₁ : serreDerivative k F ∣[k + 2] γ = serreDerivative k (F ∣[k] γ) :=
    serreDerivative_slash_equivariant hF
  have h₂ : serreDerivative ((k + 2 : ℤ) : ℂ) (serreDerivative k F) ∣[k + 2 + 2] γ =
      serreDerivative ((k + 2 : ℤ) : ℂ) (serreDerivative k F ∣[k + 2] γ) :=
    serreDerivative_slash_equivariant (serreDerivative_mdifferentiable _ hF)
  have t₁ : serreDerivative ((k + 2 : ℤ) : ℂ) (serreDerivative k F) ∣[k + 4] γ =
      serreDerivative ((k + 2 : ℤ) : ℂ) (serreDerivative k (F ∣[k] γ)) := by
    rw [show k + 4 = k + 2 + 2 by ring, h₂, h₁]
  have t₂ : (B₁ * serreDerivative k F) ∣[k + 4] γ =
      (B₁ ∣[(2 : ℤ)] γ) * serreDerivative k (F ∣[k] γ) := by
    rw [show k + 4 = 2 + (k + 2) by ring, mul_slash_SL2, h₁]
  have t₃ : (B₀ * F) ∣[k + 4] γ = (B₀ ∣[(4 : ℤ)] γ) * (F ∣[k] γ) := by
    rw [show k + 4 = 4 + k by ring, mul_slash_SL2]
  rw [secondOrderSerreOperator_eq, secondOrderSerreOperator_eq, show ((k : ℂ) + 2) =
    ((k + 2 : ℤ) : ℂ) by push_cast; ring, SlashAction.add_slash, SlashAction.add_slash, t₁, t₂, t₃]

/-- If the coefficients are invariant of weights `2` and `4` under `γ`, the weight-`k` slash
by `γ` of a holomorphic solution is a solution. -/
theorem secondOrderSerreOperator_slash_eq_zero {k : ℤ} {B₁ B₀ F : ℍ → ℂ} (hF : MDiff F)
    {γ : SL(2, ℤ)} (h₁ : B₁ ∣[(2 : ℤ)] γ = B₁) (h₀ : B₀ ∣[(4 : ℤ)] γ = B₀)
    (hL : secondOrderSerreOperator k B₁ B₀ F = 0) :
    secondOrderSerreOperator k B₁ B₀ (F ∣[k] γ) = 0 := by
  have h := secondOrderSerreOperator_slash (k := k) (B₁ := B₁) (B₀ := B₀) hF γ
  rw [h₁, h₀, hL, SlashAction.zero_slash] at h
  exact h.symm

/-- A function on the upper half-plane whose weight-`k` slash by `S` vanishes is zero. -/
theorem eq_zero_of_slash_S_eq_zero {k : ℤ} {G : ℍ → ℂ}
    (hG : G ∣[k] ModularGroup.S = 0) : G = 0 := by
  ext τ
  have h := congrFun hG (ModularGroup.S • τ : ℍ)
  rw [SL_slash_apply, ← mul_smul, ModularGroup.S_mul_S_eq] at h
  have hd : denom ModularGroup.S ((ModularGroup.S • τ : ℍ) : ℂ) ^ (-k) ≠ 0 :=
    zpow_ne_zero _ (denom_ne_zero _ _)
  simpa using (mul_eq_zero.mp h).resolve_right hd

/-- **Obstruction for a constant first coefficient.** Let `β ≠ 0` and let `B₀` be invariant of
weight `4` under `S`. If a holomorphic `F` and its weight-`k` slash by `S` both solve the
second-order Serre equation with `B₁ = β`, then `∂_k F = 0`. -/
theorem serreDerivative_eq_zero_of_slash_S {k : ℤ} {β : ℂ} (hβ : β ≠ 0) {B₀ F : ℍ → ℂ}
    (hF : MDiff F) (h₀ : B₀ ∣[(4 : ℤ)] ModularGroup.S = B₀)
    (hL : secondOrderSerreOperator k (fun _ ↦ β) B₀ F = 0)
    (hS : secondOrderSerreOperator k (fun _ ↦ β) B₀ (F ∣[k] ModularGroup.S) = 0) :
    serreDerivative k F = 0 := by
  have h := secondOrderSerreOperator_slash (k := k) (B₁ := fun _ ↦ β) (B₀ := B₀) hF ModularGroup.S
  rw [h₀, hL, SlashAction.zero_slash] at h
  have hD : serreDerivative k (F ∣[k] ModularGroup.S) = 0 := by
    ext τ
    have h1 := congrFun h τ
    have h2 := congrFun hS τ
    simp only [secondOrderSerreOperator_apply, Pi.zero_apply, SL_slash_apply, ModularGroup.denom_S]
      at h1 h2
    have hτ : (τ : ℂ) ^ (-(2 : ℤ)) - 1 ≠ 0 := by
      intro h0
      have hsq : (τ : ℂ) ^ 2 = 1 := by
        rw [zpow_neg, sub_eq_zero, inv_eq_one] at h0
        exact_mod_cast h0
      have him : ((τ : ℂ) ^ 2).im = 0 := by rw [hsq, one_im]
      have hre : ((τ : ℂ) ^ 2).re = 1 := by rw [hsq, one_re]
      rw [sq, mul_im] at him
      rw [sq, mul_re] at hre
      have hpos := τ.im_pos
      simp only [coe_re, coe_im] at him hre
      nlinarith
    have : β * ((τ : ℂ) ^ (-(2 : ℤ)) - 1) * serreDerivative k (F ∣[k] ModularGroup.S) τ = 0 := by
      linear_combination h1.symm - h2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hβ hτ)
  rw [← serreDerivative_slash_equivariant hF] at hD
  exact eq_zero_of_slash_S_eq_zero hD

/-- The discriminant solves the weight-`12` second-order Serre equation with `B₀ = 0`, for
every first coefficient `B₁`. -/
theorem secondOrderSerreOperator_discriminant (B₁ : ℍ → ℂ) :
    secondOrderSerreOperator 12 B₁ 0 discriminant = 0 := by
  ext τ
  rw [secondOrderSerreOperator_apply, serreDerivative_discriminant, serreDerivative_zero_fun]
  simp

/-- The holomorphic functions annihilated by `∂₁₂` are the multiples of the discriminant. -/
theorem eq_smul_discriminant_of_serreDerivative_eq_zero {F : ℍ → ℂ} (hF : MDiff F)
    (hD : serreDerivative 12 F = 0) : ∃ c : ℂ, F = c • discriminant := by
  have hΔ : MDiff discriminant := CuspForm.discriminant.holo'
  have hΔ0 : ∀ τ, discriminant τ ≠ 0 := discriminant_ne_zero
  set G : ℍ → ℂ := fun τ ↦ F τ / discriminant τ
  have hG : MDiff G := hF.div hΔ hΔ0
  have hFG : F = G * discriminant := by
    ext τ
    simp [G, div_mul_cancel₀ _ (hΔ0 τ)]
  have hDG : serreDerivative 0 G = 0 := by
    have h := serreDerivative_mul 0 12 hG hΔ
    rw [zero_add, ← hFG, hD, serreDerivative_discriminant, mul_zero, add_zero] at h
    ext τ
    simpa [hΔ0 τ] using (congrFun h τ).symm
  have hd : DifferentiableOn ℂ (G ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hG
  have hderiv : Set.EqOn (deriv (G ∘ ofComplex)) 0 upperHalfPlaneSet := fun z hz ↦ by
    have h := congrFun hDG (ofComplex z)
    simp only [serreDerivative_apply, normalizedDerivOfComplex, zero_mul, sub_zero,
      Pi.zero_apply, ofComplex_apply_of_im_pos hz, mul_eq_zero, inv_eq_zero] at h
    simpa [two_pi_I_ne_zero] using h
  refine ⟨G UpperHalfPlane.I, funext fun τ ↦ ?_⟩
  have hc := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hd hderiv τ.coe_im_pos UpperHalfPlane.I.coe_im_pos
  simp only [Function.comp_apply, ofComplex_apply] at hc
  rw [hFG, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hc]

/-- **`S`-stable solutions of the constant-coefficient equation.** For `β ≠ 0` and holomorphic
`F`, both `F` and its weight-`12` slash by `S` solve the second-order Serre equation with
`B₁ = β`, `B₀ = 0` if and only if `F` is a multiple of the discriminant. -/
theorem secondOrderSerreOperator_const_slash_S_iff {β : ℂ} (hβ : β ≠ 0) {F : ℍ → ℂ}
    (hF : MDiff F) :
    (secondOrderSerreOperator 12 (fun _ ↦ β) 0 F = 0 ∧
        secondOrderSerreOperator 12 (fun _ ↦ β) 0 (F ∣[(12 : ℤ)] ModularGroup.S) = 0) ↔
      ∃ c : ℂ, F = c • discriminant := by
  constructor
  · rintro ⟨hL, hS⟩
    have h := serreDerivative_eq_zero_of_slash_S (k := 12) hβ hF (SlashAction.zero_slash _ _)
      (by exact_mod_cast hL) (by exact_mod_cast hS)
    exact eq_smul_discriminant_of_serreDerivative_eq_zero hF (by exact_mod_cast h)
  · rintro ⟨c, rfl⟩
    have h := secondOrderSerreOperator_discriminant (fun _ ↦ β)
    have hsmul : ∀ G : ℍ → ℂ, secondOrderSerreOperator 12 (fun _ ↦ β) 0 (c • G) =
        c • secondOrderSerreOperator 12 (fun _ ↦ β) 0 G := fun G ↦ by
      ext τ
      simp only [secondOrderSerreOperator_apply, serreDerivative_smul', Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      ring
    rw [SL_smul_slash, discriminant_S_invariant, hsmul, h, smul_zero]
    exact ⟨rfl, rfl⟩

end TauCeti.ModularCovariantDifferentialEquations
