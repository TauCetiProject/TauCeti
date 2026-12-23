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

Every zero of the weight-four Eisenstein series is simple, and `E₆` is nonzero there.
Consequently the coefficient forced by a monic first-order equation for `E₄` is meromorphic
with a simple pole at every zero of `E₄`, including `ρ`.

## References

* J.-P. Serre, *A Course in Arithmetic*, VII.3, pp. 85 and 88: the ordinary order of
  every zero of the weight-four Eisenstein series is one. The derivative proof here uses
  the existing Ramanujan formulas and the canonical elliptic-zero producer in `JInputs`.
-/

public section

noncomputable section

open UpperHalfPlane
open Filter Set Complex
open Derivative EisensteinSeries
open scoped Manifold

namespace TauCeti

/-- The coefficient forced by the monic first-order equation of `E₄` has a simple pole at
every zero of `E₄`. -/
theorem meromorphicOrderAt_E₆_div_three_mul_E₄ {z : ℍ} (hz : ModularForm.E₄ z = 0) :
    meromorphicOrderAt
      (fun w : ℂ ↦ ModularForm.E₆ (ofComplex w) /
        (3 * ModularForm.E₄ (ofComplex w))) (z : ℂ) = -1 := by
  have h4 : AnalyticAt ℂ (fun w : ℂ ↦ ModularForm.E₄ (ofComplex w)) (z : ℂ) :=
    UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo ModularForm.E₄) z.im_pos
  have h6 : AnalyticAt ℂ (fun w : ℂ ↦ ModularForm.E₆ (ofComplex w)) (z : ℂ) :=
    UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo ModularForm.E₆) z.im_pos
  have h6ord : meromorphicOrderAt
      (fun w : ℂ ↦ ModularForm.E₆ (ofComplex w)) (z : ℂ) = 0 := by
    rw [h6.meromorphicOrderAt_eq, h6.analyticOrderAt_eq_zero.mpr]
    · simp
    · simpa [ofComplex_apply] using ModularForm.E₆_ne_zero_of_E₄_eq_zero hz
  let den : ℂ → ℂ := fun w ↦ 3 * ModularForm.E₄ (ofComplex w)
  have hden : AnalyticAt ℂ den (z : ℂ) := analyticAt_const.mul h4
  have hdenord : meromorphicOrderAt den (z : ℂ) = 1 := by
    rw [hden.meromorphicOrderAt_eq]
    simp only [den]
    rw [analyticOrderAt_fun_const_mul h4 (3 : ℂ)]
    have h4ord : analyticOrderAt (fun w : ℂ ↦ ModularForm.E₄ (ofComplex w)) (z : ℂ) = 1 :=
      ModularForm.analyticOrderAt_E₄_comp_ofComplex_of_eq_zero hz
    simp [h4ord]
  rw [fun_meromorphicOrderAt_div h6.meromorphicAt hden.meromorphicAt, h6ord, hdenord]
  norm_num

/-- The coefficient forced by the monic first-order equation of `E₄` has a simple pole at `ρ`. -/
@[simp] theorem meromorphicOrderAt_E₆_div_three_mul_E₄_ρ :
    meromorphicOrderAt
      (fun w : ℂ ↦ ModularForm.E₆ (ofComplex w) /
        (3 * ModularForm.E₄ (ofComplex w))) (ρ : ℂ) = -1 :=
  meromorphicOrderAt_E₆_div_three_mul_E₄ ModularForm.E₄_ρ

/-- A monic equation for `E₄` forces its value to be nonzero, since `E₄` and `E₆`
cannot vanish simultaneously on the upper half-plane. -/
private lemma E₄_ne_zero_of_serreDerivative_E₄_add_mul_E₄_eq_zero {b : ℍ → ℂ} {z : ℍ}
    (h : serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0) :
    ModularForm.E₄ z ≠ 0 := by
  intro hz
  have hram := congrFun serreDerivative_E₄ z
  simp only [Pi.smul_apply, smul_eq_mul] at hram
  rw [hram, hz, mul_zero, add_zero] at h
  have h6 : ModularForm.E₆ z = 0 := by
    apply (mul_eq_zero.mp h).resolve_left
    norm_num
  exact ModularForm.E₆_ne_zero_of_E₄_eq_zero hz h6

/-- A monic first-order equation for `E₄` forces its coefficient to be
`E₆ / (3 E₄)`. -/
theorem eq_E₆_div_three_mul_E₄_of_serreDerivative_E₄_add_mul_E₄_eq_zero {b : ℍ → ℂ} {z : ℍ}
    (h : serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0) :
    b z = ModularForm.E₆ z / (3 * ModularForm.E₄ z) := by
  have hz := E₄_ne_zero_of_serreDerivative_E₄_add_mul_E₄_eq_zero h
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
theorem not_exists_serreDerivative_E₄_add_mul_E₄_eq_zero :
    ¬ ∃ b : ℍ → ℂ, ∀ z : ℍ,
      serreDerivative 4 ModularForm.E₄ z + b z * ModularForm.E₄ z = 0 := by
  rintro ⟨b, hb⟩
  exact E₄_ne_zero_of_serreDerivative_E₄_add_mul_E₄_eq_zero (hb ρ) ModularForm.E₄_ρ

end TauCeti
