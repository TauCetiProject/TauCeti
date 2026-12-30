/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.JacobiForm.FourierIndex

/-!
# Checks for shifts of Fourier indices

Worked values of `TauCeti.JacobiForm.fourierShift` and `TauCeti.JacobiForm.fourierDiscriminant` on
`ℤ²`, with the coordinate quadratic forms `x_i x_j = QuadraticMap.proj i j`.

* For `a = 1`, the zero index shifted along `e₀` is `(c x₀², -2e₀)`, so the lattice parameter `c`
  enters the quadratic form: `c = 8` and `c = 1` give different results.
* For `a = c = 1`, shifting `(x₀x₁, e₀)` along `e₁` gives `(x₁², e₀ - 2e₁)`. The form `x₀x₁` has
  off-diagonal matrix entries `1/2`, so this checks that the shift is computed on native quadratic
  forms rather than on matrices with integral entries.
* The discriminant form is not positive in general: `Δ_{1,8}(0, e₀)(e₀) = -8`.
* The hypothesis that `2a` is regular in the classification of orbits cannot be dropped. Over `ℤ`
  with `a = 0` and `c = 1`, the indices `(x₀², 0)` and `(0, 0)` are distinct but have the same
  vector and discriminant form, but every shift fixes `(0, 0)`, so neither is a shift of the
  other. Over `ZMod 2` with `a = 1` and `c = 0`, the same two indices have the same vector and
  discriminant form, but every shift is the identity because `2a = 0` and `c = 0`.
-/

public section

open Matrix QuadraticMap

namespace TauCeti.JacobiFormFourierIndexExamples

open TauCeti.JacobiForm

/-- For `a = 1`, shifting the zero index along `e₀` gives `(c x₀², -2e₀)`. -/
theorem fourierShift_one_zero (c : ℤ) :
    fourierShift 1 c (Pi.single 0 1) (0 : QuadraticForm ℤ (Fin 2 → ℤ) × (Fin 2 → ℤ)) =
      (c • proj (R := ℤ) 0 0, Pi.single 0 (-2)) := by
  refine Prod.ext (QuadraticMap.ext fun x ↦ ?_) (funext fun i ↦ ?_)
  · simp [_root_.sq]
  · fin_cases i <;> simp

/-- For `a = 1` and `c = 8`, shifting the zero index along `e₀` gives `(8x₀², -2e₀)`. -/
theorem fourierShift_one_eight_zero :
    fourierShift 1 8 (Pi.single 0 1) (0 : QuadraticForm ℤ (Fin 2 → ℤ) × (Fin 2 → ℤ)) =
      ((8 : ℤ) • proj (R := ℤ) 0 0, Pi.single 0 (-2)) :=
  fourierShift_one_zero 8

/-- For `a = c = 1`, shifting the zero index along `e₀` gives `(x₀², -2e₀)`: the lattice
parameter `c` is not fixed. -/
theorem fourierShift_one_one_zero :
    fourierShift 1 1 (Pi.single 0 1) (0 : QuadraticForm ℤ (Fin 2 → ℤ) × (Fin 2 → ℤ)) =
      (proj (R := ℤ) 0 0, Pi.single 0 (-2)) := by
  simpa only [one_smul] using fourierShift_one_zero 1

/-- For `a = c = 1`, shifting `(x₀x₁, e₀)` along `e₁` gives `(x₁², e₀ - 2e₁)`. -/
theorem fourierShift_proj_zero_one :
    fourierShift (1 : ℤ) 1 (Pi.single 1 1) (proj (R := ℤ) (0 : Fin 2) 1, Pi.single 0 1) =
      (proj (R := ℤ) 1 1, ![1, -2]) := by
  refine Prod.ext (QuadraticMap.ext fun x ↦ ?_) (funext fun i ↦ ?_)
  · simp only [fourierShift_fst_apply, proj_apply, single_dotProduct, one_mul]
    ring
  · fin_cases i <;> simp

/-- `Δ_{1,1}(x₀x₁, 0)(e₀ + e₁) = 4`. -/
theorem fourierDiscriminant_proj_zero_one :
    fourierDiscriminant (1 : ℤ) 1 (proj (R := ℤ) (0 : Fin 2) 1, 0) ![1, 1] = 4 := by
  simp

/-- `Δ_{1,8}(0, e₀)(e₀) = -8`: the discriminant form need not be positive. -/
theorem fourierDiscriminant_single :
    fourierDiscriminant (1 : ℤ) 8 ((0 : QuadraticForm ℤ (Fin 2 → ℤ)), Pi.single 0 1)
      (Pi.single 0 1) = -8 := by
  simp

/-- At `a = 0`, the discriminant form does not see the quadratic form: `(x₀², 0)` and `(0, 0)`
have the same discriminant form `Δ_{0,1}`. -/
theorem fourierDiscriminant_zero_left_proj :
    fourierDiscriminant (0 : ℤ) 1 (proj (R := ℤ) (0 : Fin 2) 0, 0) =
      fourierDiscriminant 0 1 (0 : QuadraticForm ℤ (Fin 2 → ℤ) × (Fin 2 → ℤ)) := by
  simp

/-- Over `ZMod 2`, where `4 = 0`, the discriminant form `Δ_{1,0}` does not see the quadratic
form either. -/
theorem fourierDiscriminant_zmod_two_proj :
    fourierDiscriminant (1 : ZMod 2) 0 (proj (R := ZMod 2) (0 : Fin 2) 0, 0) =
      fourierDiscriminant 1 0 (0 : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) := by
  rw [fourierDiscriminant_zero_vector, fourierDiscriminant_zero,
    show (4 : ZMod 2) * 1 = 0 by decide, zero_smul]

/-- The index `(x₀², 0)` is not the zero index, over any nontrivial commutative
semiring. -/
theorem proj_zero_zero_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R] :
    ((proj (R := R) (0 : Fin 2) 0, 0) : QuadraticForm R (Fin 2 → R) × (Fin 2 → R)) ≠ 0 := by
  intro h
  simpa using DFunLike.congr_fun (congrArg Prod.fst h) (Pi.single 0 1)

/-- At `a = 0` and `c = 1`, every shift fixes the zero index. -/
theorem fourierShift_zero_one_zero (ℓ : Fin 2 → ℤ) :
    fourierShift (0 : ℤ) 1 ℓ (0 : QuadraticForm ℤ (Fin 2 → ℤ) × (Fin 2 → ℤ)) = 0 :=
  Prod.ext (QuadraticMap.ext fun x ↦ by simp) (by simp)

/-- At `a = 0` and `c = 1`, no shift takes the zero index to `(x₀², 0)`, although the two indices
have the same vector and discriminant form: the classification of orbits needs `2a` regular. -/
theorem not_exists_fourierShift_zero_one_eq_proj :
    ¬ ∃ ℓ : Fin 2 → ℤ, fourierShift (0 : ℤ) 1 ℓ 0 = (proj (R := ℤ) (0 : Fin 2) 0, 0) := by
  rintro ⟨ℓ, h⟩
  exact proj_zero_zero_ne_zero (h ▸ fourierShift_zero_one_zero ℓ)

/-- Over `ZMod 2`, with `a = 1` and `c = 0`, every shift is the identity. -/
theorem fourierShift_zmod_two (ℓ : Fin 2 → ZMod 2)
    (p : QuadraticForm (ZMod 2) (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :
    fourierShift (1 : ZMod 2) 0 ℓ p = p := by
  refine Prod.ext (QuadraticMap.ext fun x ↦ by simp) ?_
  rw [fourierShift_snd, show (2 : ZMod 2) * 1 = 0 by decide, zero_smul, sub_zero]

/-- Over `ZMod 2`, with `a = 1` and `c = 0`, no shift takes the zero index to `(x₀², 0)`,
although the two indices have the same vector and discriminant form. -/
theorem not_exists_fourierShift_zmod_two_eq_proj :
    ¬ ∃ ℓ : Fin 2 → ZMod 2,
      fourierShift (1 : ZMod 2) 0 ℓ 0 = (proj (R := ZMod 2) (0 : Fin 2) 0, 0) := by
  rintro ⟨ℓ, h⟩
  exact proj_zero_zero_ne_zero (h ▸ fourierShift_zmod_two ℓ 0)

end TauCeti.JacobiFormFourierIndexExamples
