/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.SecondOrderFrobenius
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# Slash covariance of second-order Serre operators

For a holomorphic function `F` on the upper half-plane, the second-order Serre operator

`L F = ∂_(k+2) (∂_k F) + B₁ ∂_k F + B₀ F`

of `TauCeti.ModularCovariantDifferentialEquations.secondOrderSerreOperator` satisfies, for every
`γ ∈ SL(2, ℤ)`,

`(L F) ∣[k + 4] γ = L' (F ∣[k] γ)`, where `L'` has coefficients `B₁ ∣[2] γ` and `B₀ ∣[4] γ`.

So when `B₁` and `B₀` are invariant of weights `2` and `4` under `γ`, the weight-`k` slash by
`γ` maps solutions of `L F = 0` to solutions.

A constant first coefficient `B₁ = β ≠ 0` is not of weight two: for `γ = [[a, b], [c, d]]`,
`β ∣[2] γ = β (cτ + d)⁻²`, which equals `β` exactly when `c = 0`, that is, when `γ = ±Tⁿ`. For
`c ≠ 0`, `F` and `F ∣[k] γ` both solve `L F = 0` (with `B₀` of weight four under `γ`) only when
`∂_k F = 0`, because `(cτ + d)² ≠ 1` on the upper half-plane. In weight `12` with `B₀ = 0`, the
discriminant `Δ` solves the equation for every `β` since `∂₁₂ Δ = 0`, and the holomorphic `F` with
`∂₁₂ F = 0` are exactly the multiples of `Δ`. Hence, for `β ≠ 0` and a holomorphic solution `F`,
`F ∣[12] γ` is again a solution exactly when `c = 0` or `F` is a multiple of `Δ`. The elements
with `c ≠ 0`, such as `S`, do not act on the solution space unless it is a line of multiples of
`Δ`.

Following the cusp convention `F_c = F ∣[k] δ` of modular covariant differential equations, the
slash by any `γ` transports holomorphic solutions: it is a linear isomorphism from the solution
space of `L` onto that of the operator with coefficients `B₁ ∣[2] γ`, `B₀ ∣[4] γ`, with inverse the
slash by `γ⁻¹` (`slashSolutionsEquiv`). For a constant `B₁ = β` and `c ≠ 0` the target operator has
the nonconstant coefficient `β (cτ + d)⁻²`, so this transport is a map between two different
solution spaces and not an action on one of them.

## Main results

* `secondOrderSerreOperator_slash`: slash covariance of the operator.
* `secondOrderSerreOperator_slash_eq_zero`: invariant coefficients preserve solutions.
* `serreSolutions`, `slashSolutionsEquiv`: the holomorphic solution space and its transport by the
  slash of `γ`.
* `const_slash_eq_of_lowerLeft_eq_zero`: a constant is invariant of weight two under `γ` with
  `c = 0`.
* `serreDerivative_eq_zero_of_slash`: the obstruction for a constant `B₁ = β ≠ 0` and `c ≠ 0`.
* `eq_smul_discriminant_of_serreDerivative_eq_zero`: `∂₁₂ F = 0` forces `F = c Δ`.
* `secondOrderSerreOperator_const_slash_eq_zero_iff`: for `β ≠ 0` and a holomorphic solution `F`
  of the weight-`12` equation with `B₁ = β`, `B₀ = 0`, the slash `F ∣[12] γ` is a solution if and
  only if `c = 0` or `F` is a multiple of `Δ`.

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

/-! ### Transport of solution spaces by the slash action -/

theorem secondOrderSerreOperator_add (k : ℂ) (B₁ B₀ : ℍ → ℂ) {F G : ℍ → ℂ} (hF : MDiff F)
    (hG : MDiff G) :
    secondOrderSerreOperator k B₁ B₀ (F + G) =
      secondOrderSerreOperator k B₁ B₀ F + secondOrderSerreOperator k B₁ B₀ G := by
  rw [secondOrderSerreOperator_eq, secondOrderSerreOperator_eq, secondOrderSerreOperator_eq,
    serreDerivative_add k hF hG, serreDerivative_add (k + 2) (serreDerivative_mdifferentiable k hF)
      (serreDerivative_mdifferentiable k hG)]
  ring

theorem secondOrderSerreOperator_smul (k : ℂ) (B₁ B₀ : ℍ → ℂ) (c : ℂ) (F : ℍ → ℂ) :
    secondOrderSerreOperator k B₁ B₀ (c • F) = c • secondOrderSerreOperator k B₁ B₀ F := by
  ext τ
  simp only [secondOrderSerreOperator_apply, serreDerivative_smul', Pi.smul_apply, smul_eq_mul]
  ring

/-- The holomorphic solutions of the second-order Serre equation `L F = 0`. -/
def serreSolutions (k : ℂ) (B₁ B₀ : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {F | MDiff F ∧ secondOrderSerreOperator k B₁ B₀ F = 0}
  add_mem' := fun ⟨hF, hLF⟩ ⟨hG, hLG⟩ ↦
    ⟨hF.add hG, by rw [secondOrderSerreOperator_add k B₁ B₀ hF hG, hLF, hLG, add_zero]⟩
  zero_mem' := ⟨mdifferentiable_const, by
    simpa using secondOrderSerreOperator_smul k B₁ B₀ 0 0⟩
  smul_mem' c F := fun ⟨hF, hLF⟩ ↦
    ⟨hF.const_smul c, by rw [secondOrderSerreOperator_smul, hLF, smul_zero]⟩

theorem mem_serreSolutions {k : ℂ} {B₁ B₀ F : ℍ → ℂ} :
    F ∈ serreSolutions k B₁ B₀ ↔ MDiff F ∧ secondOrderSerreOperator k B₁ B₀ F = 0 :=
  Iff.rfl

/-- The weight-`k` slash by `γ` maps the solutions of `L` to the solutions of the operator with
coefficients `B₁ ∣[2] γ` and `B₀ ∣[4] γ`. -/
theorem slash_mem_serreSolutions {k : ℤ} {B₁ B₀ F : ℍ → ℂ} (hF : F ∈ serreSolutions k B₁ B₀)
    (γ : SL(2, ℤ)) :
    F ∣[k] γ ∈ serreSolutions k (B₁ ∣[(2 : ℤ)] γ) (B₀ ∣[(4 : ℤ)] γ) := by
  obtain ⟨hF, hL⟩ := hF
  refine ⟨hF.slash k γ, ?_⟩
  rw [← secondOrderSerreOperator_slash hF γ, hL, SlashAction.zero_slash]

/-- **Transport of solution spaces to another cusp.** The weight-`k` slash by `γ` is a linear
isomorphism from the holomorphic solutions of `L` onto those of the operator with coefficients
`B₁ ∣[2] γ` and `B₀ ∣[4] γ`, with inverse the slash by `γ⁻¹`. -/
def slashSolutionsEquiv (k : ℤ) (B₁ B₀ : ℍ → ℂ) (γ : SL(2, ℤ)) :
    serreSolutions k B₁ B₀ ≃ₗ[ℂ] serreSolutions k (B₁ ∣[(2 : ℤ)] γ) (B₀ ∣[(4 : ℤ)] γ) where
  toFun F := ⟨(F : ℍ → ℂ) ∣[k] γ, slash_mem_serreSolutions F.property γ⟩
  map_add' F G := Subtype.ext (SlashAction.add_slash _ _ _ _)
  map_smul' c F := Subtype.ext (SL_smul_slash _ _ _ _)
  invFun G := ⟨(G : ℍ → ℂ) ∣[k] γ⁻¹, by
    have h := slash_mem_serreSolutions G.property γ⁻¹
    rwa [← SlashAction.slash_mul, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
      SlashAction.slash_one] at h⟩
  left_inv F := Subtype.ext (by
    simp only
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one])
  right_inv G := Subtype.ext (by
    simp only
    rw [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one])

theorem coe_slashSolutionsEquiv_apply (k : ℤ) (B₁ B₀ : ℍ → ℂ) (γ : SL(2, ℤ))
    (F : serreSolutions k B₁ B₀) :
    (slashSolutionsEquiv k B₁ B₀ γ F : ℍ → ℂ) = (F : ℍ → ℂ) ∣[k] γ :=
  (rfl)

/-- The weight-`2` slash of a constant: `β ∣[2] γ = β (cτ + d)⁻²`. -/
theorem const_slash_apply (β : ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ((fun _ : ℍ ↦ β) ∣[(2 : ℤ)] γ) τ = β * denom γ τ ^ (-(2 : ℤ)) := by
  rw [SL_slash_apply]

/-- A function on the upper half-plane whose weight-`k` slash by `γ` vanishes is zero. -/
theorem eq_zero_of_slash_eq_zero {k : ℤ} {G : ℍ → ℂ} {γ : SL(2, ℤ)} (hG : G ∣[k] γ = 0) :
    G = 0 := by
  have h := congrArg (fun f : ℍ → ℂ ↦ f ∣[k] γ⁻¹) hG
  simpa [← SlashAction.slash_mul] using h

/-- A constant function is invariant of weight `2` under every `γ` with lower left entry `0`,
that is, under `±Tⁿ`. -/
theorem const_slash_eq_of_lowerLeft_eq_zero (β : ℂ) {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) :
    (fun _ : ℍ ↦ β) ∣[(2 : ℤ)] γ = fun _ ↦ β := by
  have had : γ 0 0 * γ 1 1 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two, hc] at h
    lia
  have hd : (γ 1 1 : ℂ) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  ext τ
  rw [SL_slash_apply, ModularGroup.denom_apply, hc]
  simp [zpow_neg, hd]

/-- **Obstruction for a constant first coefficient.** Let `β ≠ 0`, let `γ ∈ SL(2, ℤ)` have lower
left entry `c ≠ 0`, and let `B₀` be invariant of weight `4` under `γ`. If a holomorphic `F` and its
weight-`k` slash by `γ` both solve the second-order Serre equation with `B₁ = β`, then
`∂_k F = 0`. -/
theorem serreDerivative_eq_zero_of_slash {k : ℤ} {β : ℂ} (hβ : β ≠ 0) {γ : SL(2, ℤ)}
    (hc : γ 1 0 ≠ 0) {B₀ F : ℍ → ℂ} (hF : MDiff F) (h₀ : B₀ ∣[(4 : ℤ)] γ = B₀)
    (hL : secondOrderSerreOperator k (fun _ ↦ β) B₀ F = 0)
    (hγ : secondOrderSerreOperator k (fun _ ↦ β) B₀ (F ∣[k] γ) = 0) :
    serreDerivative k F = 0 := by
  have h := secondOrderSerreOperator_slash (k := k) (B₁ := fun _ ↦ β) (B₀ := B₀) hF γ
  rw [h₀, hL, SlashAction.zero_slash] at h
  have hD : serreDerivative k (F ∣[k] γ) = 0 := by
    ext τ
    have h1 := congrFun h τ
    have h2 := congrFun hγ τ
    simp only [secondOrderSerreOperator_apply, Pi.zero_apply, SL_slash_apply] at h1 h2
    set w := denom γ (τ : ℂ)
    have hτ : w ^ (-(2 : ℤ)) - 1 ≠ 0 := by
      intro h0
      have hsq : w * w = 1 := by
        rw [zpow_neg, sub_eq_zero, inv_eq_one] at h0
        rw [← sq]; exact_mod_cast h0
      have him : w.im = (γ 1 0 : ℝ) * τ.im := by
        simp [w, ModularGroup.denom_apply]
      rcases mul_self_eq_one_iff.mp hsq with h | h <;>
      · rw [h] at him
        simp only [Complex.one_im, Complex.neg_im, neg_zero] at him
        have : ((γ 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
        exact (mul_ne_zero this τ.im_pos.ne') him.symm
    have : β * (w ^ (-(2 : ℤ)) - 1) * serreDerivative k (F ∣[k] γ) τ = 0 := by
      linear_combination h1.symm - h2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hβ hτ)
  rw [← serreDerivative_slash_equivariant hF] at hD
  exact eq_zero_of_slash_eq_zero hD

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

/-- **Which slashes preserve a solution of the constant-coefficient equation.** Let `β ≠ 0` and
let `F` be a holomorphic solution of the weight-`12` second-order Serre equation with `B₁ = β`,
`B₀ = 0`. For `γ ∈ SL(2, ℤ)`, `F ∣[12] γ` is again a solution if and only if the lower left entry
of `γ` vanishes or `F` is a multiple of the discriminant. -/
theorem secondOrderSerreOperator_const_slash_eq_zero_iff {β : ℂ} (hβ : β ≠ 0) {F : ℍ → ℂ}
    (hF : MDiff F) (hL : secondOrderSerreOperator 12 (fun _ ↦ β) 0 F = 0) (γ : SL(2, ℤ)) :
    secondOrderSerreOperator 12 (fun _ ↦ β) 0 (F ∣[(12 : ℤ)] γ) = 0 ↔
      γ 1 0 = 0 ∨ ∃ c : ℂ, F = c • discriminant := by
  constructor
  · intro hγ
    by_cases hc : γ 1 0 = 0
    · exact Or.inl hc
    · have h := serreDerivative_eq_zero_of_slash (k := 12) hβ hc hF (SlashAction.zero_slash _ _)
        (by exact_mod_cast hL) (by exact_mod_cast hγ)
      exact Or.inr (eq_smul_discriminant_of_serreDerivative_eq_zero hF (by exact_mod_cast h))
  · rintro (hc | ⟨c, rfl⟩)
    · exact_mod_cast secondOrderSerreOperator_slash_eq_zero (k := 12) hF
        (const_slash_eq_of_lowerLeft_eq_zero β hc) (SlashAction.zero_slash _ _)
        (by exact_mod_cast hL)
    · have hΔγ : discriminant ∣[(12 : ℤ)] γ = discriminant :=
        SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
          discriminant_T_invariant γ
      rw [SL_smul_slash, hΔγ]
      exact hL

end TauCeti.ModularCovariantDifferentialEquations
