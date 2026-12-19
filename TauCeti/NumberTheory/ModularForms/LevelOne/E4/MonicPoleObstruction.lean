/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.Analysis.Meromorphic.Order

/-!
# The pole obstruction for the monic first-order equation of `E₄`

The weight-four Eisenstein series vanishes at `ρ`, whereas `E₆` does not. Consequently the
coefficient forced by a monic first-order equation for `E₄` is meromorphic with a simple pole at
`ρ`.
-/

public section

noncomputable section

open UpperHalfPlane
open Filter Set Complex
open Derivative EisensteinSeries
open scoped Manifold

namespace TauCeti

/-- The coefficient forced by the monic first-order equation of `E₄` has a simple pole at `ρ`. -/
theorem meromorphicOrderAt_E₆_div_three_mul_E₄_ρ :
    meromorphicOrderAt
      (fun z : ℂ ↦ (ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) z /
        (3 * (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) z)) (ρ : ℂ) = -1 := by
  have h4 := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₄.holo' ρ.im_pos
  have h6 := UpperHalfPlane.analyticAt_comp_ofComplex ModularForm.E₆.holo' ρ.im_pos
  have h6ord : meromorphicOrderAt
      (ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) (ρ : ℂ) = 0 := by
    rw [h6.meromorphicOrderAt_eq, h6.analyticOrderAt_eq_zero.mpr]
    · simp
    · simpa [ofComplex_apply] using ModularForm.E₆_ρ_ne_zero
  let den : ℂ → ℂ := fun z ↦ 3 * (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) z
  have hden : AnalyticAt ℂ den (ρ : ℂ) := analyticAt_const.mul h4
  have hdenord : meromorphicOrderAt den (ρ : ℂ) = 1 := by
    rw [hden.meromorphicOrderAt_eq]
    simp only [den]
    have hfun :
        (fun z : ℂ ↦ 3 * (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) z) =
          (fun _ : ℂ ↦ (3 : ℂ)) *
            (ModularForm.E₄.toSlashInvariantForm ∘ ofComplex) := rfl
    rw [hfun, analyticOrderAt_const_mul h4 (3 : ℂ)]
    simp [ModularForm.analyticOrderAt_E₄_comp_ofComplex_ρ]
  have hdiv := meromorphicOrderAt_div h6.meromorphicAt hden.meromorphicAt
  -- Unfolding `den` and pointwise function division identifies the displayed quotient
  -- with the function quotient used by `meromorphicOrderAt_div`.
  change meromorphicOrderAt
    ((ModularForm.E₆.toSlashInvariantForm ∘ ofComplex) / den) (ρ : ℂ) = -1
  rw [hdiv, h6ord, hdenord]
  norm_num

/-- A monic equation for `E₄` forces its value to be nonzero, since `E₄` and `E₆`
cannot vanish simultaneously on the upper half-plane. -/
private lemma E₄_ne_zero_of_monic_equation {b : ℍ → ℂ} {z : ℍ}
    (h : serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0) :
    ModularForm.E₄ z ≠ 0 := by
  intro hz
  have hram := congrFun serreDerivative_E₄ z
  simp only [Pi.smul_apply, smul_eq_mul] at hram
  rw [hram, hz, mul_zero, add_zero] at h
  have h6 : ModularForm.E₆ z = 0 := by
    apply (mul_eq_zero.mp h).resolve_left
    norm_num
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  simp [hz, h6, ModularForm.discriminant_ne_zero] at hΔ

/-- A monic first-order equation for `E₄` forces its coefficient to be
`E₆ / (3 E₄)`. -/
theorem coefficient_eq_E₆_div_three_mul_E₄ {b : ℍ → ℂ} {z : ℍ}
    (h : serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0) :
    b z = ModularForm.E₆ z / (3 * ModularForm.E₄ z) := by
  have hz := E₄_ne_zero_of_monic_equation h
  have hram := congrFun serreDerivative_E₄ z
  simp only [Pi.smul_apply, smul_eq_mul] at hram
  rw [hram] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
  linear_combination 3 * h

/-- The forced meromorphic coefficient gives the genuine equation away from the zeros of `E₄`. -/
theorem serreDerivative_E₄_add_E₆_div_three_mul_E₄_mul_E₄_eq_zero
    {z : ℍ} (hz : ModularForm.E₄ z ≠ 0) :
    serreDerivative 4 ModularForm.E₄ z +
      (ModularForm.E₆ z / (3 * ModularForm.E₄ z)) * ModularForm.E₄ z = 0 := by
  rw [congrFun serreDerivative_E₄ z]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- No globally defined coefficient can annihilate `E₄` in a monic first-order equation.
In particular, no holomorphic coefficient can do so. -/
theorem not_exists_global_E₄_monic_coefficient :
    ¬ ∃ b : ℍ → ℂ, ∀ z : ℍ,
      serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0 := by
  rintro ⟨b, hb⟩
  exact E₄_ne_zero_of_monic_equation (hb ρ) ModularForm.E₄_ρ

end TauCeti
