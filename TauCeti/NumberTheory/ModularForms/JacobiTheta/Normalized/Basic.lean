/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Sigma.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Smoothed.Basic
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.DerivativeFormula
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Transform

/-!
# Jacobi's theta function divided by the Dedekind eta function

For `τ` in the upper half-plane and `z ∈ ℂ`, let

`Θ(τ, z) = i θ₁(πz|τ) / η(τ) = q^{1/12} (ζ^{1/2} - ζ^{-1/2}) ∏_{n ≥ 1} (1 - ζ qⁿ) (1 - ζ⁻¹ qⁿ)`,

with `q = e^{2πiτ}` and `ζ = e^{2πiz}`. It is holomorphic on `ℍ × ℂ`, odd in `z`, and `Θ(τ, ·)`
vanishes exactly on `ℤ + ℤτ`, with simple zeros and derivative `2πi η(τ)²` at the origin.

Under `z ↦ z + ατ + β` it is multiplied by `(-1)^{α+β} e^{-πi(α²τ + 2αz)}`, and under
`(τ, z) ↦ (γτ, z/(cτ + d))` by `ε(γ)² e^{πi c z²/(cτ + d)}`, where `ε` is the multiplier of `η`,
a 24th root of unity. So `Θ^{12m}` satisfies the transformation laws of Jacobi forms of weight `0`
and index `6m` for the whole group `SL₂(ℤ) ⋉ ℤ²`. Its expansion at the cusp is computed in
`TauCeti/NumberTheory/ModularForms/JacobiTheta/Normalized/Expansion.lean`.

The law under `SL₂(ℤ)` is proved for all `γ` at once. For real `r₁` and `r₂` and `z = r₁τ + r₂`,
`e^{πi r₁ z} Θ(τ, z)` is the Siegel function `g_r(τ)`, and `g_r(γτ) = ε(γ)² g_{rγ}(τ)`. As `r` runs
over `ℝ²`, `z` runs over `ℂ`.

## Main definitions

* `TauCeti.normalizedJacobiTheta τ z`: the function `Θ(τ, z)`, with value `0` for `τ.im ≤ 0`.

## Main results

* `TauCeti.normalizedJacobiTheta_eq_tprod`, `TauCeti.normalizedJacobiTheta_eq_qTheta`: the product
  formula.
* `TauCeti.normalizedJacobiTheta_eq_zero_iff`,
  `TauCeti.deriv_normalizedJacobiTheta_ne_zero_of_eq_zero`,
  `TauCeti.deriv_normalizedJacobiTheta_zero`: the zeros, their simplicity, and the derivative at
  the origin.
* `TauCeti.normalizedJacobiTheta_add_lattice`, `TauCeti.normalizedJacobiTheta_smul`: the elliptic
  and modular transformation laws. The generators of `SL₂(ℤ)` are
  `TauCeti.normalizedJacobiTheta_add_one_left` and `TauCeti.normalizedJacobiTheta_neg_one_div`.
* `TauCeti.normalizedJacobiTheta_add_lattice_pow`, `TauCeti.normalizedJacobiTheta_smul_pow`: the
  laws of weight `0` and index `6m` for `Θ^{12m}`; by
  `TauCeti.normalizedJacobiTheta_add_one_left_pow_eq_iff` the exponent `12` is the least possible.
* `TauCeti.exp_mul_normalizedJacobiTheta_eq_siegelFunction`,
  `TauCeti.normalizedJacobiTheta_eq_characteristicTheta`,
  `TauCeti.normalizedJacobiTheta_eq_weierstrassSigma`,
  `TauCeti.smoothedTheta_eq_normalizedJacobiTheta`: the relations with Siegel functions, theta
  functions with characteristics, the Weierstrass `σ` function and Kato's smoothed theta function.

## References

* J. Bruinier, B. Howard, S. Kudla, M. Rapoport, T. Yang, *Modularity of generating series of
  divisors on unitary Shimura varieties*, arXiv:1702.07812, §5.1.
* D. Kubert, S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981, Chapter 2, §1.
-/

public section

open Complex UpperHalfPlane
open scoped Real ModularForm MatrixGroups

namespace TauCeti

/-- **Jacobi's theta function** `Θ(τ, z) = i θ₁(πz|τ) / η(τ)`, normalised by the Dedekind eta
function. It is `0` for `τ.im ≤ 0`. -/
noncomputable def normalizedJacobiTheta (τ z : ℂ) : ℂ :=
  I * jacobiThetaOne (π * z) τ / η τ

/-- The defining formula `Θ(τ, z) = i θ₁(πz|τ) / η(τ)`. -/
theorem normalizedJacobiTheta_def (τ z : ℂ) :
    normalizedJacobiTheta τ z = I * jacobiThetaOne (π * z) τ / η τ := (rfl)

/-- The junk value of `Θ` off the upper half-plane. -/
theorem normalizedJacobiTheta_undef {τ : ℂ} (hτ : τ.im ≤ 0) (z : ℂ) :
    normalizedJacobiTheta τ z = 0 := by
  rw [normalizedJacobiTheta_def, jacobiThetaOne_undef _ hτ, mul_zero, zero_div]

/-! ### The product formula -/

/-- **The product formula for `Θ`**, in terms of the theta product `θ_q = TauCeti.qTheta`:
`Θ(τ, z) = -e^{πi(τ/6 - z)} θ_q(ζ)` with `q = e^{2πiτ}` and `ζ = e^{2πiz}`. -/
theorem normalizedJacobiTheta_eq_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    normalizedJacobiTheta τ z =
      -cexp (π * I * (τ / 6 - z)) * qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  have hP := tprod_one_sub_pow_ne_zero (TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.2 hτ)
  rw [normalizedJacobiTheta_def, jacobiThetaOne_eq_qTheta_mul_tprod _ hτ,
    ModularForm.eta_eq_exp_mul_tprod, div_eq_iff (mul_ne_zero (exp_ne_zero _) hP)]
  have he : cexp (π * I * τ / 4 - I * (π * z)) =
      cexp (π * I * (τ / 6 - z)) * cexp (2 * π * I * τ / 24) := by
    rw [← exp_add]
    ring_nf
  rw [he, show 2 * I * (π * z) = 2 * π * I * z by ring]
  linear_combination cexp (π * I * (τ / 6 - z)) * cexp (2 * π * I * τ / 24) *
    qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) *
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) * I_sq

/-- **The product formula for `Θ`** in its classical form: with `q = e^{2πiτ}` and `ζ = e^{2πiz}`,
`Θ(τ, z) = q^{1/12} (ζ^{1/2} - ζ^{-1/2}) ∏_{n ≥ 1} (1 - ζ qⁿ) (1 - ζ⁻¹ qⁿ)`, where
`q^{1/12} = e^{πiτ/6}` and `ζ^{1/2} = e^{πiz}`. -/
theorem normalizedJacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    normalizedJacobiTheta τ z =
      cexp (π * I * τ / 6) * (cexp (π * I * z) - cexp (-(π * I * z))) *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z)) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * z))) := by
  have h₁ : cexp (π * I * (τ / 6 - z)) = cexp (π * I * τ / 6) * cexp (-(π * I * z)) := by
    rw [← exp_add]
    ring_nf
  have h₂ : cexp (-(π * I * z)) * cexp (2 * π * I * z) = cexp (π * I * z) := by
    rw [← exp_add]
    ring_nf
  rw [normalizedJacobiTheta_eq_qTheta hτ, qTheta_def, h₁, ← exp_neg, ← h₂]
  ring

/-! ### Parity, holomorphy, zeros -/

/-- `Θ(τ, ·)` is odd. -/
@[simp]
theorem normalizedJacobiTheta_neg (τ z : ℂ) :
    normalizedJacobiTheta τ (-z) = -normalizedJacobiTheta τ z := by
  simp only [normalizedJacobiTheta_def, mul_neg, jacobiThetaOne_neg, neg_div]

/-- `Θ(τ, 0) = 0`. -/
@[simp]
theorem normalizedJacobiTheta_zero (τ : ℂ) : normalizedJacobiTheta τ 0 = 0 := by
  simp [normalizedJacobiTheta_def]

/-- `Θ(τ, ·)` is entire. -/
theorem differentiable_normalizedJacobiTheta (τ : ℂ) :
    Differentiable ℂ (normalizedJacobiTheta τ) := by
  rcases lt_or_ge 0 τ.im with hτ | hτ
  · have h := (differentiable_jacobiThetaOne hτ).comp (differentiable_id.const_mul (π : ℂ))
    exact (h.const_mul I).div_const (η τ)
  · rw [funext (normalizedJacobiTheta_undef hτ)]
    exact differentiable_const 0

/-- `Θ` is holomorphic on `ℍ × ℂ`. -/
theorem differentiableOn_uncurry_normalizedJacobiTheta :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ normalizedJacobiTheta p.1 p.2) {p | 0 < p.1.im} := by
  have hη : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ η p.1) {p | 0 < p.1.im} := fun p hp ↦
    ((_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp p
      differentiableAt_fst).differentiableWithinAt
  have hθ : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ jacobiThetaOne (π * p.2) p.1) {p | 0 < p.1.im} :=
    differentiableOn_uncurry_jacobiThetaOne.comp
      (f := fun p : ℂ × ℂ ↦ (π * p.2, p.1)) (by fun_prop) fun _ hp ↦ hp
  simpa only [Function.uncurry_def, normalizedJacobiTheta_def, div_eq_mul_inv] using
    (hθ.const_mul I).fun_mul (hη.fun_inv fun p hp ↦ _root_.ModularForm.eta_ne_zero hp)

/-- **Zeros of `Θ`**: `Θ(τ, ·)` vanishes exactly on `ℤ + ℤτ`. -/
theorem normalizedJacobiTheta_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} :
    normalizedJacobiTheta τ z = 0 ↔ ∃ α β : ℤ, z = α * τ + β := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [normalizedJacobiTheta_def, div_eq_zero_iff, or_iff_left (_root_.ModularForm.eta_ne_zero hτ),
    mul_eq_zero, or_iff_right I_ne_zero, jacobiThetaOne_eq_zero_iff hτ, exists_comm]
  refine exists₂_congr fun α β ↦ ?_
  rw [mul_comm (π : ℂ), mul_left_inj' hπ, add_comm]

/-- The derivative of `Θ(τ, ·)` in terms of that of `θ₁(·|τ)`. -/
theorem deriv_normalizedJacobiTheta (τ z : ℂ) :
    deriv (normalizedJacobiTheta τ) z =
      π * I * deriv (jacobiThetaOne · τ) (π * z) / η τ := by
  have h : normalizedJacobiTheta τ = fun w ↦ I * jacobiThetaOne (π * w) τ / η τ :=
    funext (normalizedJacobiTheta_def τ)
  rw [h, deriv_div_const, deriv_const_mul_field, deriv_comp_mul_left (π : ℂ) (jacobiThetaOne · τ),
    smul_eq_mul]
  ring

/-- **The derivative of `Θ` at the origin**: `∂_z Θ(τ, 0) = 2πi η(τ)²`. -/
theorem deriv_normalizedJacobiTheta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (normalizedJacobiTheta τ) 0 = 2 * π * I * η τ ^ 2 := by
  have hη := _root_.ModularForm.eta_ne_zero hτ
  rw [deriv_normalizedJacobiTheta, mul_zero, deriv_jacobiThetaOne_zero_eq_eta hτ]
  field_simp

/-- **The zeros of `Θ` are simple**: `∂_z Θ(τ, z) ≠ 0` wherever `Θ(τ, z) = 0`. -/
theorem deriv_normalizedJacobiTheta_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : normalizedJacobiTheta τ z = 0) : deriv (normalizedJacobiTheta τ) z ≠ 0 := by
  have hη := _root_.ModularForm.eta_ne_zero hτ
  have hz' : jacobiThetaOne (π * z) τ = 0 := by
    simpa [normalizedJacobiTheta_def, hη] using hz
  rw [deriv_normalizedJacobiTheta]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
    (deriv_jacobiThetaOne_ne_zero_of_eq_zero hτ hz')) hη

/-! ### The transformation laws -/

/-- **The elliptic transformation law of `Θ`**: for integers `α` and `β`,
`Θ(τ, z + ατ + β) = (-1)^{α+β} e^{-πi(α²τ + 2αz)} Θ(τ, z)`. -/
theorem normalizedJacobiTheta_add_lattice (τ z : ℂ) (α β : ℤ) :
    normalizedJacobiTheta τ (z + α * τ + β) =
      (-1) ^ (α + β) * cexp (-(π * I * (α ^ 2 * τ + 2 * α * z))) * normalizedJacobiTheta τ z := by
  have he : cexp (-(π * I * (α ^ 2 * τ + 2 * α * z))) =
      cexp (-(π * I * τ * α ^ 2)) * cexp (-(2 * I * α * (π * z))) := by
    rw [← exp_add]
    ring_nf
  rw [normalizedJacobiTheta_def, normalizedJacobiTheta_def,
    show π * (z + α * τ + β) = π * z + (β + α * τ) * π by ring, jacobiThetaOne_add_lattice, he,
    add_comm β α]
  ring

/-- `Θ(τ + 1, z) = e^{πi/6} Θ(τ, z)`. -/
theorem normalizedJacobiTheta_add_one_left (τ z : ℂ) :
    normalizedJacobiTheta (τ + 1) z = cexp (π * I / 6) * normalizedJacobiTheta τ z := by
  have he : cexp (π * I / 4) = cexp (π * I / 6) * cexp (π * I / 12) := by
    rw [← exp_add]
    ring_nf
  rw [normalizedJacobiTheta_def, normalizedJacobiTheta_def, jacobiThetaOne_add_one,
    ModularForm.eta_add_one, he]
  field_simp

/-- For real `r₁` and `r₂`, `e^{πi r₁ z} Θ(τ, z)` at `z = r₁τ + r₂` is the Siegel function
`g_r(τ)`. -/
theorem exp_mul_normalizedJacobiTheta_eq_siegelFunction (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (π * I * r 0 * (r 0 * τ + r 1)) * normalizedJacobiTheta τ (r 0 * τ + r 1) =
      ModularForm.siegelFunction r τ := by
  have he : cexp (π * I * r 0 * (r 0 * τ + r 1)) * cexp (π * I * (τ / 6 - (r 0 * τ + r 1))) =
      cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) := by
    rw [← exp_add, ← exp_add, bernoulliFun_two]
    congr 1
    push_cast
    ring
  rw [normalizedJacobiTheta_eq_qTheta hτ, ModularForm.siegelFunction_eq_qTheta]
  linear_combination
    (-qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (r 0 * τ + r 1)))) * he

/-- **The modular transformation law of `Θ`**: for `γ = (a b; c d) ∈ SL₂(ℤ)`,
`Θ(γτ, z/(cτ + d)) = ε(γ)² e^{πi c z²/(cτ + d)} Θ(τ, z)`, where `ε(γ)` is the multiplier of the
Dedekind eta function. -/
theorem normalizedJacobiTheta_smul (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    normalizedJacobiTheta ↑(γ • τ) (z / denom γ τ) =
      ModularForm.etaMultiplier γ ^ 2 * cexp (π * I * γ 1 0 * z ^ 2 / denom γ τ) *
        normalizedJacobiTheta τ z := by
  -- the real coordinates of `z / (cτ + d)` with respect to `γτ` and `1`
  obtain ⟨r, hr⟩ := (periodCoordEquiv (ω₁ := ↑(γ • τ)) (ω₂ := 1)
    (by simpa using (γ • τ).im_ne_zero)).surjective (z / denom γ τ)
  rw [periodCoordEquiv_apply, mul_one, eq_comm] at hr
  set s := Matrix.vecMul r ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) with hs
  have hD : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hs₀ : (s 0 : ℂ) = r 0 * γ 0 0 + r 1 * γ 1 0 := by
    simp [hs, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hs₁ : (s 1 : ℂ) = r 0 * γ 0 1 + r 1 * γ 1 1 := by
    simp [hs, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hden : denom γ τ = γ 1 0 * τ + γ 1 1 := ModularGroup.denom_apply γ τ
  have hdet := Matrix.SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one (R := ℂ) γ
  -- the coordinates `s = r γ` of `z` with respect to `τ`
  have hz : z = s 0 * τ + s 1 := by
    have h := (div_eq_iff hD).1 hr
    have hτ' : (↑(γ • τ) : ℂ) * denom γ τ = γ 0 0 * τ + γ 0 1 := by
      rw [coe_specialLinearGroup_int_apply, hden, div_mul_cancel₀ _ (hden ▸ hD)]
    rw [hs₀, hs₁]
    linear_combination h + r 0 * hτ' + r 1 * hden
  have h := ModularForm.siegelFunction_smul_eq_etaMultiplier_sq_mul γ r τ
  rw [← exp_mul_normalizedJacobiTheta_eq_siegelFunction r (γ • τ).im_pos, ← hr, ← hs,
    ← exp_mul_normalizedJacobiTheta_eq_siegelFunction s τ.im_pos, ← hz] at h
  have he : cexp (π * I * s 0 * z) = cexp (π * I * r 0 * (z / denom γ τ)) *
      cexp (π * I * γ 1 0 * z ^ 2 / denom γ τ) := by
    rw [← exp_add]
    congr 1
    field_simp
    linear_combination z * s 0 * hden - z * γ 1 0 * hz + z * γ 1 1 * hs₀ - z * γ 1 0 * hs₁ +
      z * r 0 * hdet
  rw [he] at h
  refine mul_left_cancel₀ (exp_ne_zero (π * I * r 0 * (z / denom γ τ))) (h.trans ?_)
  ring

/-- **Jacobi's imaginary transformation of `Θ`**: `Θ(-1/τ, z/τ) = -i e^{πiz²/τ} Θ(τ, z)`. -/
theorem normalizedJacobiTheta_neg_one_div (τ z : ℂ) :
    normalizedJacobiTheta (-1 / τ) (z / τ) =
      -I * cexp (π * I * z ^ 2 / τ) * normalizedJacobiTheta τ z := by
  rcases lt_or_ge 0 τ.im with hτ | hτ
  · have h := normalizedJacobiTheta_smul ModularGroup.S ⟨τ, hτ⟩ z
    rw [ModularGroup.denom_S, ModularForm.etaMultiplier_S_sq, modular_S_smul] at h
    simpa [ModularGroup.coe_S, neg_div, inv_neg] using h
  · have hτ' : (-1 / τ).im ≤ 0 :=
      not_lt.1 fun h ↦ hτ.not_gt (by simpa using im_neg_one_div_pos h)
    rw [normalizedJacobiTheta_undef hτ', normalizedJacobiTheta_undef hτ, mul_zero]

/-! ### Powers of `Θ` -/

/-- **Even powers of `Θ` satisfy the elliptic law of Jacobi forms**: `Θ^{2m}` satisfies that of
index `m`, `F(τ, z + ατ + β) = e^{-2πim(α²τ + 2αz)} F(τ, z)`. -/
theorem normalizedJacobiTheta_add_lattice_pow (m : ℕ) (τ z : ℂ) (α β : ℤ) :
    normalizedJacobiTheta τ (z + α * τ + β) ^ (2 * m) =
      cexp (-(2 * π * I * m * (α ^ 2 * τ + 2 * α * z))) *
        normalizedJacobiTheta τ z ^ (2 * m) := by
  have hs : ((-1 : ℂ) ^ (α + β)) ^ (2 * m) = 1 := by
    rw [pow_mul, pow_two, ← mul_zpow]
    simp
  rw [normalizedJacobiTheta_add_lattice, mul_pow, mul_pow, hs, one_mul, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **Powers of `Θ^{12}` satisfy the modular law of Jacobi forms** of weight `0`: `Θ^{12m}`
satisfies that of index `6m`, `F(γτ, z/(cτ + d)) = e^{2πi(6m)cz²/(cτ + d)} F(τ, z)`. -/
theorem normalizedJacobiTheta_smul_pow (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ) :
    normalizedJacobiTheta ↑(γ • τ) (z / denom γ τ) ^ (12 * m) =
      cexp (2 * π * I * (6 * m) * γ 1 0 * z ^ 2 / denom γ τ) *
        normalizedJacobiTheta τ z ^ (12 * m) := by
  have hε : (ModularForm.etaMultiplier γ ^ 2) ^ (12 * m) = 1 := by
    rw [← pow_mul, show 2 * (12 * m) = 24 * m by ring, pow_mul,
      ModularForm.etaMultiplier_pow_twentyFour, one_pow]
  rw [normalizedJacobiTheta_smul, mul_pow, mul_pow, hε, one_mul, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **The exponent `12` is the least possible**: at a point where `Θ` does not vanish, `Θ^k` is
invariant under `τ ↦ τ + 1` only if `12 ∣ k`. -/
theorem normalizedJacobiTheta_add_one_left_pow_eq_iff {τ z : ℂ}
    (h : normalizedJacobiTheta τ z ≠ 0) (k : ℕ) :
    normalizedJacobiTheta (τ + 1) z ^ k = normalizedJacobiTheta τ z ^ k ↔ 12 ∣ k := by
  have he : cexp (π * I / 6) = cexp (2 * π * I / (12 : ℕ)) := by
    congr 1
    push_cast
    ring
  rw [normalizedJacobiTheta_add_one_left, mul_pow, mul_eq_right₀ (pow_ne_zero k h), he,
    (Complex.isPrimitiveRoot_exp 12 (by norm_num)).pow_eq_one_iff_dvd]

/-! ### Comparison with other theta functions -/

/-- `Θ(τ, z) = e^{πiτ/4} η(τ)⁻¹ ϑ(z)`, where `ϑ` is the theta function of level one with
characteristics `(1/2, 1/2)`. -/
theorem normalizedJacobiTheta_eq_characteristicTheta (τ z : ℂ) :
    normalizedJacobiTheta τ z =
      cexp (π * I * τ / 4) * (η τ)⁻¹ * characteristicTheta 1 τ (1 / 2) (1 / 2) 0 z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hper : jacobiTheta₂ (z + 1 / 2 + τ / 2) τ = jacobiTheta₂ (z + 1 / 2 * τ - 1 / 2) τ := by
    rw [← jacobiTheta₂_add_left (z + 1 / 2 * τ - 1 / 2)]
    ring_nf
  have he : cexp (I * (π * z) + π * I * τ / 4) =
      cexp (π * I * τ / 4) * cexp (2 * π * I * (1 / 2) * z) := by
    rw [← exp_add]
    ring_nf
  rw [normalizedJacobiTheta_def, jacobiThetaOne_def, thetaMultiplier_def,
    mul_div_cancel_left₀ _ hπ, hper, he, characteristicTheta_apply]
  push_cast
  simp only [zero_add, one_mul]
  linear_combination -(cexp (π * I * τ / 4) * cexp (2 * π * I * (1 / 2) * z) *
    jacobiTheta₂ (z + 1 / 2 * τ - 1 / 2) τ * (η τ)⁻¹) * I_sq

/-- `Θ(τ, ·)` is a theta function of level one with characteristics `(1/2, 1/2)`. -/
theorem normalizedJacobiTheta_mem_thetaSections (τ : ℂ) :
    normalizedJacobiTheta τ ∈ thetaSections 1 τ (1 / 2) (1 / 2) := by
  rw [funext (normalizedJacobiTheta_eq_characteristicTheta τ)]
  exact Submodule.smul_mem _ _ (characteristicTheta_mem_thetaSections 1 τ _ _ 0)

/-- **`Θ` through the Weierstrass `σ` function** of `ℤτ + ℤ`:
`Θ(τ, z) = 2πi η(τ)² e^{-η₁z²/2} σ(z)`, where `η₁` is the quasi-period of `1`. -/
theorem normalizedJacobiTheta_eq_weierstrassSigma (τ : ℍ) (z : ℂ) :
    normalizedJacobiTheta τ z = 2 * π * I * η τ ^ 2 *
      cexp (-(τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ * z ^ 2 / 2)) *
        τ.periodPair.weierstrassSigma z := by
  have hP := tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_lt_one τ)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [normalizedJacobiTheta_eq_qTheta τ.im_pos, weierstrassSigma_periodPair_eq_qTheta,
    ModularForm.eta_eq_exp_mul_tprod]
  generalize τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ = e
  have he : cexp (π * I * (τ / 6 - z)) =
      cexp (2 * π * I * τ / 24) ^ 2 * cexp (-(e * z ^ 2 / 2)) *
        cexp (e * z ^ 2 / 2 - π * I * z) := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_add]
    ring_nf
  rw [he]
  field_simp

/-- **Kato's smoothed theta function through `Θ`**:
`c-θ(τ, z) = (-1)^{c(c-1)/2 + c² + 1} Θ(τ, z)^{c²} / Θ(τ, cz)`. -/
theorem smoothedTheta_eq_normalizedJacobiTheta (c : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ModularForm.smoothedTheta c τ z =
      (-1) ^ (c.choose 2 + c ^ 2 + 1) * normalizedJacobiTheta τ z ^ (c ^ 2) /
        normalizedJacobiTheta τ (c * z) := by
  obtain ⟨r, rfl⟩ := (periodCoordEquiv (ω₁ := τ) (ω₂ := 1) (by simpa using hτ.ne')).surjective z
  rw [periodCoordEquiv_apply, mul_one]
  have hc : (c : ℂ) * (r 0 * τ + r 1) =
      (((c : ℝ) • r) 0 : ℝ) * τ + (((c : ℝ) • r) 1 : ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have he : cexp (π * I * (((c : ℝ) • r) 0 : ℝ) * (c * (r 0 * τ + r 1))) =
      cexp (π * I * r 0 * (r 0 * τ + r 1)) ^ (c ^ 2) := by
    rw [← exp_natCast_mul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [ModularForm.smoothedTheta_eq_siegelFunction,
    ← exp_mul_normalizedJacobiTheta_eq_siegelFunction r hτ,
    ← exp_mul_normalizedJacobiTheta_eq_siegelFunction _ hτ, ← hc, he, mul_pow, mul_left_comm,
    mul_div_mul_left _ _ (pow_ne_zero _ (exp_ne_zero _))]

end TauCeti
