/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives and the heat equation for the two-variable Jacobi theta function

Mathlib's two-variable theta function `θ(z, τ) = jacobiTheta₂ z τ = ∑_{n∈ℤ} e^{2πinz + πin²τ}`
satisfies the heat equation `∂θ/∂τ = (4πi)⁻¹ ∂²θ/∂z²` for `0 < τ.im`: termwise,
`∂_τ e^{2πinz + πin²τ} = πin² e^{2πinz + πin²τ}` and `∂_z² e^{2πinz + πin²τ} = (2πin)² e^{…}`.
This file evaluates Mathlib's Fréchet derivative `jacobiTheta₂_fderiv` on the basis vectors,
identifies the `z`-derivatives of `jacobiTheta₂` and `jacobiTheta₂'`, and proves the heat equation,
also along the lines `σ ↦ (w + bσ, σ)` and for the shifted theta functions
`e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, which satisfy `∂F/∂τ = -(iπ/4) ∂²F/∂z²`.

The equations are stated for `τ.im ≠ 0`: for `τ.im < 0` all these functions are Mathlib's junk
value `0` near `τ`, so both sides vanish, while on the real axis `σ ↦ θ(0, σ)` is not even
continuous (it is `0` at `σ = 0` and at least `1` at `σ = it`, `t > 0`).

## Main results

* `TauCeti.hasDerivAt_jacobiTheta₂_snd`: the heat equation for `jacobiTheta₂`.
* `TauCeti.hasDerivAt_jacobiTheta₂_add_mul_snd`: the derivative in `τ` of `θ(w + bτ, τ)`.
* `TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd`: the heat equation for
  `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`.
* `TauCeti.hasSum_deriv_jacobiTheta₂'`, `TauCeti.jacobiTheta₂_fderiv_apply_zero_one`: the second
  derivative of `jacobiTheta₂` in `z` as a series, and its derivative in `τ` in terms of it.
* `TauCeti.deriv_jacobiTheta₂_fst`, `TauCeti.differentiableAt_jacobiTheta₂'_fst`: the
  `z`-derivative of `jacobiTheta₂` is `jacobiTheta₂'`, which is differentiable in `z`.

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §21.4.
* K. Chandrasekharan, *Elliptic Functions*, Ch. V, (4.1).
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-- The Fréchet derivative of `jacobiTheta₂` in the direction `(1, 0)` is the `z`-derivative
`jacobiTheta₂'` (for `τ.im ≤ 0` both are `0`). -/
@[simp]
theorem jacobiTheta₂_fderiv_apply_one_zero (z τ : ℂ) :
    jacobiTheta₂_fderiv z τ (1, 0) = jacobiTheta₂' z τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiTheta₂'_undef _ hτ, jacobiTheta₂_fderiv_undef _ hτ]
  have h := ((hasFDerivAt_jacobiTheta₂ z hτ).comp z (hasFDerivAt_prodMk_left z τ)).hasDerivAt
  simpa using h.unique (hasDerivAt_jacobiTheta₂_fst z hτ)

/-- The derivative of `jacobiTheta₂'` in `z` is the termwise series
`∑_{n∈ℤ} (2πin)² e^{2πinz + πin²τ}`, the second `z`-derivative of `jacobiTheta₂`. -/
theorem hasSum_deriv_jacobiTheta₂' (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => (2 * π * I * n) ^ 2 * jacobiTheta₂_term n z τ)
      (deriv (jacobiTheta₂' · τ) z) := by
  obtain ⟨T, hT, hτ'⟩ := exists_between hτ
  obtain ⟨S, hz⟩ := exists_gt |z.im|
  have hu : Summable fun n : ℤ =>
      2 * π * ((|n| : ℤ) : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * ((|n| : ℤ) : ℝ))) := by
    simpa only [mul_assoc, pow_one]
      using (summable_pow_mul_jacobiTheta₂_term_bound S hT 1).mul_left (2 * π)
  have h := hasSum_deriv_of_summable_norm hu (F := fun n w => jacobiTheta₂'_term n w τ)
    (fun n => by unfold jacobiTheta₂'_term jacobiTheta₂_term; fun_prop)
    ((_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio)
    (fun n w hw => norm_jacobiTheta₂'_term_le hT (le_of_lt hw) hτ'.le n) hz
  -- `jacobiTheta₂' w τ` is by definition the series `∑' n, jacobiTheta₂'_term n w τ`
  unfold jacobiTheta₂'
  refine h.congr_fun fun n => ?_
  have hd : HasDerivAt (fun w => jacobiTheta₂'_term n w τ)
      ((2 * π * I * n) ^ 2 * jacobiTheta₂_term n z τ) z := by
    refine ((((hasDerivAt_id z).const_mul (2 * π * I * n)).add_const (π * I * n ^ 2 * τ)).cexp
      ).const_mul (2 * π * I * n) |>.congr_deriv ?_
    simp only [jacobiTheta₂_term, id_eq, mul_one]
    ring
  exact hd.deriv.symm

/-- The derivative of `jacobiTheta₂` in `τ`, its Fréchet derivative in the direction `(0, 1)`, is
`(4πi)⁻¹` times its second derivative in `z` (for `τ.im ≤ 0` both are `0`). -/
@[simp]
theorem jacobiTheta₂_fderiv_apply_zero_one (z τ : ℂ) :
    jacobiTheta₂_fderiv z τ (0, 1) = (4 * π * I)⁻¹ * deriv (jacobiTheta₂' · τ) z := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiTheta₂'_undef _ hτ, jacobiTheta₂_fderiv_undef _ hτ]
  have h := (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).hasSum
    (hasSum_jacobiTheta₂_term_fderiv z hτ)
  refine h.unique (((hasSum_deriv_jacobiTheta₂' z hτ).mul_left (4 * π * I)⁻¹).congr_fun
    fun n => ?_)
  simp only [jacobiTheta₂_term_fderiv, jacobiTheta₂_term, ContinuousLinearMap.apply_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp
  ring

/-- The `z`-derivative of `jacobiTheta₂ · τ` is `jacobiTheta₂' · τ`, as functions (for
`τ.im ≤ 0` both are `0`). -/
@[simp]
theorem deriv_jacobiTheta₂_fst (τ : ℂ) :
    deriv (jacobiTheta₂ · τ) = (jacobiTheta₂' · τ) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · ext z
    simp [jacobiTheta₂_undef _ hτ, jacobiTheta₂'_undef _ hτ]
  exact funext fun z => (hasDerivAt_jacobiTheta₂_fst z hτ).deriv

/-- Differentiability of `jacobiTheta₂' z τ` in `z`, for fixed `τ`. -/
theorem differentiableAt_jacobiTheta₂'_fst (z τ : ℂ) :
    DifferentiableAt ℂ (jacobiTheta₂' · τ) z := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiTheta₂'_undef _ hτ]
  rw [← deriv_jacobiTheta₂_fst τ]
  exact ((DifferentiableOn.deriv (f := (jacobiTheta₂ · τ))
    (fun w _ => (differentiableAt_jacobiTheta₂_fst w hτ).differentiableWithinAt) isOpen_univ) z
      (Set.mem_univ z)).differentiableAt Filter.univ_mem

/-- The derivative in `τ` of `jacobiTheta₂ (w + bτ) τ`, along the direction `(b, 1)`: it is
`b θ'(w + bτ, τ) + (4πi)⁻¹ θ''(w + bτ, τ)`, with `'` the derivative in the first variable, for
`τ.im ≠ 0` (for `τ.im < 0` both sides are `0`). -/
theorem hasDerivAt_jacobiTheta₂_add_mul_snd (w b : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ => jacobiTheta₂ (w + b * σ) σ)
      (b * jacobiTheta₂' (w + b * τ) τ + (4 * π * I)⁻¹ * deriv (jacobiTheta₂' · τ) (w + b * τ))
      τ := by
  rcases hτ.lt_or_gt with hτ | hτ
  · -- below the real axis both sides vanish
    refine ((hasDerivAt_const τ (0 : ℂ)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp [jacobiTheta₂'_undef _ hτ.le])
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hτ] with σ hσ
    exact jacobiTheta₂_undef _ hσ.le
  have hg : HasDerivAt (fun σ : ℂ => (w + b * σ, σ)) ((b * 1 : ℂ), (1 : ℂ)) τ :=
    HasDerivAt.prodMk (((hasDerivAt_id τ).const_mul b).const_add w) (hasDerivAt_id τ)
  refine ((hasFDerivAt_jacobiTheta₂ (w + b * τ) hτ).comp_hasDerivAt
    (f := fun σ : ℂ => (w + b * σ, σ)) τ hg).congr_deriv ?_
  rw [show ((b * 1 : ℂ), (1 : ℂ)) = b • ((1 : ℂ), (0 : ℂ)) + ((0 : ℂ), (1 : ℂ)) by
    ext <;> simp, map_add, map_smul, jacobiTheta₂_fderiv_apply_one_zero, smul_eq_mul,
    jacobiTheta₂_fderiv_apply_zero_one]

/-- **The heat equation for `jacobiTheta₂`**: for `τ.im ≠ 0`,
`∂θ/∂τ (z, τ) = (4πi)⁻¹ ∂²θ/∂z² (z, τ)`; for `τ.im < 0` both sides are `0`. -/
theorem hasDerivAt_jacobiTheta₂_snd (z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (jacobiTheta₂ z) ((4 * π * I)⁻¹ * deriv^[2] (jacobiTheta₂ · τ) z) τ := by
  simpa using hasDerivAt_jacobiTheta₂_add_mul_snd z 0 hτ

/-- The second `z`-derivative of `e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`. -/
private theorem iterate_deriv_two_cexp_mul_jacobiTheta₂ (b c z τ : ℂ) :
    deriv^[2] (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        jacobiTheta₂ (w / π + c + b * τ) τ) z =
      cexp (2 * I * b * z + π * I * b ^ 2 * τ) *
        ((2 * I * b) ^ 2 * jacobiTheta₂ (z / π + c + b * τ) τ +
          4 * I * b * (π : ℂ)⁻¹ * jacobiTheta₂' (z / π + c + b * τ) τ +
            (π : ℂ)⁻¹ ^ 2 * deriv (jacobiTheta₂' · τ) (z / π + c + b * τ)) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiTheta₂_undef _ hτ, jacobiTheta₂'_undef _ hτ]
  have hE (w : ℂ) : HasDerivAt (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ))
      (2 * I * b * cexp (2 * I * b * w + π * I * b ^ 2 * τ)) w := by
    refine (((hasDerivAt_id w).const_mul (2 * I * b)).add_const (π * I * b ^ 2 * τ)).cexp
      |>.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have hu (w : ℂ) : HasDerivAt (fun w => w / π + c + b * τ) (π : ℂ)⁻¹ w := by
    simpa [one_div] using (((hasDerivAt_id w).div_const (π : ℂ)).add_const c).add_const (b * τ)
  have hθ (w : ℂ) : HasDerivAt (fun w => jacobiTheta₂ (w / π + c + b * τ) τ)
      (jacobiTheta₂' (w / π + c + b * τ) τ * (π : ℂ)⁻¹) w :=
    (hasDerivAt_jacobiTheta₂_fst _ hτ).comp w (hu w)
  have hθ' (w : ℂ) : HasDerivAt (fun w => jacobiTheta₂' (w / π + c + b * τ) τ)
      (deriv (jacobiTheta₂' · τ) (w / π + c + b * τ) * (π : ℂ)⁻¹) w :=
    (differentiableAt_jacobiTheta₂'_fst _ τ).hasDerivAt.comp w (hu w)
  have hD : deriv (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
      jacobiTheta₂ (w / π + c + b * τ) τ) = fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        (2 * I * b * jacobiTheta₂ (w / π + c + b * τ) τ +
          (π : ℂ)⁻¹ * jacobiTheta₂' (w / π + c + b * τ) τ) :=
    funext fun w => by
      refine ((hE w).mul (hθ w)).deriv.trans ?_
      ring
  have hD2 : HasDerivAt (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
      (2 * I * b * jacobiTheta₂ (w / π + c + b * τ) τ +
        (π : ℂ)⁻¹ * jacobiTheta₂' (w / π + c + b * τ) τ)) _ z :=
    (hE z).mul (((hθ z).const_mul (2 * I * b)).add ((hθ' z).const_mul (π : ℂ)⁻¹))
  rw [Function.iterate_succ_apply', Function.iterate_one, hD, hD2.deriv]
  ring

/-- **The heat equation for shifted theta functions.** For complex `b`, `c` and `τ.im ≠ 0`, the
function `F(z, τ) = e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, with `θ = jacobiTheta₂`, satisfies
`∂F/∂τ = -(iπ/4) ∂²F/∂z²`; for `τ.im < 0` both sides are `0`. -/
theorem hasDerivAt_cexp_mul_jacobiTheta₂_snd (b c z : ℂ) {τ : ℂ} (hτ : τ.im ≠ 0) :
    HasDerivAt (fun σ => cexp (2 * I * b * z + π * I * b ^ 2 * σ) *
        jacobiTheta₂ (z / π + c + b * σ) σ)
      (-(I * π / 4) * deriv^[2] (fun w => cexp (2 * I * b * w + π * I * b ^ 2 * τ) *
        jacobiTheta₂ (w / π + c + b * τ) τ) z) τ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hEτ : HasDerivAt (fun σ => cexp (2 * I * b * z + π * I * b ^ 2 * σ))
      (π * I * b ^ 2 * cexp (2 * I * b * z + π * I * b ^ 2 * τ)) τ := by
    refine (((hasDerivAt_id τ).const_mul (π * I * b ^ 2)).const_add (2 * I * b * z)).cexp
      |>.congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  rw [iterate_deriv_two_cexp_mul_jacobiTheta₂ b c z τ]
  refine (hEτ.mul (hasDerivAt_jacobiTheta₂_add_mul_snd (z / π + c) b hτ)).congr_deriv ?_
  generalize jacobiTheta₂ (z / π + c + b * τ) τ = A
  generalize jacobiTheta₂' (z / π + c + b * τ) τ = B
  generalize deriv (jacobiTheta₂' · τ) (z / π + c + b * τ) = C
  generalize cexp (2 * I * b * z + π * I * b ^ 2 * τ) = E
  -- after clearing the denominators `π` and `I`, the identity reduces to `I ^ 2 = -1`
  field_simp
  linear_combination E * (4 * π * I * b * (π * I * b * A + B) + C) * I_sq

end TauCeti
