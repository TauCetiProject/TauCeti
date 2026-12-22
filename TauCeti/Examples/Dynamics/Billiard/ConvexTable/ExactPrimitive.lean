/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ExactPrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Examples.Dynamics.Billiard.ConvexTable.ChordLength

/-!
# Exactness of the billiard lift of the circle: checks

Checks for `TauCeti.ConvexTable.isExactForPrimitive_billiardLift` on the circle
`TauCeti.ConvexTable.circle R` of radius `R`, whose lift is `F(s, δ) = (s + 2Rδ, δ)`:

* the lift is exact for `λ = −cos δ ds` in the coordinates `(s, δ)`, and for `λ = y ds` in the
  coordinates `(s, y)`, `y = −cos δ`;
* the function `S = −L ∘ (s, F₁)` is `S(s, δ) = −2R sin δ`, and
  `∂_δ S = −2R cos δ = (−cos δ₁) ∂_δ F₁` with `δ₁ = δ` and `∂_δ F₁ = 2R`.
-/

public section

noncomputable section

open Set TauCeti ConvexTable

namespace TauCeti.Examples.ConvexTableExactPrimitive

variable (R : ℝ) [Fact (0 < 2 * Real.pi * R)]

/-- The lift of the circle is exact for `λ = −cos δ ds`. -/
example : IsExactForPrimitive (2 * Real.pi * R) (Ioo 0 Real.pi) (circle R).billiardLift
    fun p => -Real.cos p.2 :=
  (circle R).isExactForPrimitive_billiardLift le_top

/-- The lift of the circle in the coordinates `(s, y)`, `y = −cos δ`, is exact for `λ = y ds`. -/
example : IsExactForPrimitive (2 * Real.pi * R) (Ioo (-1) 1)
    ((fun p : ℝ × ℝ => (p.1, -Real.cos p.2)) ∘ (circle R).billiardLift ∘
      fun q : ℝ × ℝ => (q.1, Real.arccos (-q.2))) fun q => q.2 :=
  (circle R).isExactForPrimitive_billiardLift_negCos le_top

/-- On the circle `S(s, δ) = −L(s, F₁(s, δ)) = −2R sin δ`. -/
example (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    -(circle R).chordLength s ((circle R).billiardLift (s, δ)).1 = -2 * R * Real.sin δ := by
  rw [ConvexTableChordLength.chordLength_circle_billiardLift R s hδ]
  ring

/-- On the circle `∂_δ S = −2R cos δ`, which is `g(F(s, δ)) ∂_δ F₁ = (−cos δ) (2R)`. -/
example (δ : ℝ) :
    HasDerivAt (fun δ' => -2 * R * Real.sin δ') (-Real.cos δ * (2 * R)) δ := by
  convert (Real.hasDerivAt_sin δ).const_mul (-2 * R) using 1
  ring

end TauCeti.Examples.ConvexTableExactPrimitive
