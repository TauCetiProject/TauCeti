/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.FlatnessVector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The flatness polynomials of the quadric `x y = z`

The three flatness vectors of `P = x y - z`, in the coordinates `x = X 0`, `y = X 1`, `z = X 2`, are

`(0, 1, x)`, `(1, 0, y)` and `(x, y, 2 x y)`.

Two of the nine flatness polynomials are the constant `1`. So this quadric, although it is covered
by lines, has no special line, and where `2 ≠ 0` its second fundamental form vanishes at no point.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.Examples.FlatnessVector

variable {R K : Type*} [CommRing R] [Field K]

/-- The gradient of `x y - z` is `(y, x, -1)`. -/
theorem polyGradient_quadric :
    polyGradient (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) = ![X 1, X 0, -1] := by
  ext1 i
  fin_cases i <;> simp [pderiv_X]

/-- The Hessian matrix of `x y - z` has entries `1` at `(0, 1)` and `(1, 0)`, and `0` elsewhere. -/
theorem hessian_quadric :
    hessian pderiv (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [pderiv_X]

/-- The first flatness vector of `x y - z` is `(0, 1, x)`. -/
theorem flatnessVector_quadric_zero :
    flatnessVector (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 0 = ![0, 1, X 0] := by
  rw [flatnessVector_def, polyGradient_quadric, hessian_quadric]
  ext1 i
  fin_cases i <;> simp [cross_apply]

/-- The second flatness vector of `x y - z` is `(1, 0, y)`. -/
theorem flatnessVector_quadric_one :
    flatnessVector (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 1 = ![1, 0, X 1] := by
  rw [flatnessVector_def, polyGradient_quadric, hessian_quadric]
  ext1 i
  fin_cases i <;> simp [cross_apply]

/-- The third flatness vector of `x y - z` is `(x, y, 2 x y)`. -/
theorem flatnessVector_quadric_two :
    flatnessVector (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) R) 2 = ![X 0, X 1, 2 * X 0 * X 1] := by
  rw [flatnessVector_def, polyGradient_quadric, hessian_quadric]
  ext1 i
  fin_cases i <;> simp [cross_apply]
  ring

/-- Where `2 ≠ 0`, the second fundamental form of `x y - z` vanishes at no point. -/
theorem secondFundamentalForm_quadric_ne_zero [NeZero (2 : K)] (p : Fin 3 → K) :
    secondFundamentalForm (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) K) p ≠ 0 := fun h ↦ by
  simpa [flatnessVector_quadric_zero] using forall_eval_flatnessVector_eq_zero_iff.2 (.inr h) 0 1

/-- The quadric `x y = z` has no special line. -/
theorem not_isSpecialLine_quadric (ℓ : AffineSubspace K (Fin 3 → K)) :
    ¬IsSpecialLine (X 0 * X 1 - X 2 : MvPolynomial (Fin 3) K) ℓ := fun h ↦ by
  obtain ⟨p, hp⟩ : (ℓ : Set (Fin 3 → K)).Nonempty := by
    rw [AffineSubspace.nonempty_iff_ne_bot]
    rintro rfl
    have h1 := h.finrank_direction
    rw [AffineSubspace.direction_bot, finrank_bot] at h1
    exact zero_ne_one h1
  simpa [flatnessVector_quadric_zero] using h.eval_flatnessVector p hp 0 1

end TauCeti.Examples.FlatnessVector
