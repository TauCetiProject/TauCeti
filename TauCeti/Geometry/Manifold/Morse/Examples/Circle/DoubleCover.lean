/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.AddCircle
public import TauCeti.Geometry.Manifold.Morse.Examples.Circle.PseudoGradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.OfFinrankEqOne

/-!
# The double cover of the circle as a Morse–Smale map

On the circle `S¹ = ℝ ⧸ 2πℤ`, let `φ_c` be the double cover `x ↦ 2 • x + c`
(`AddCircle.doubleCover c`). This file proves that `φ_c` is Morse–Smale for the height function on
both sides. Together with its mapping degree `2` (`AddCircle.continuousDegree_doubleCover`), these
are the facts needed to apply the degree formula `φ_* φ_! = deg(φ) · Id` of DG Morse homology to
`φ_c`.

Let `X₀` and `X₁` be pseudo-gradients adapted to the height function `circleCos`, with its maximum
at `0` and its minimum at `π`. When `c ≠ 0`, `φ_c` is a Morse–Smale map for `(X₀, X₁)`
(`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_doubleCover`). When `c ≠ π`, it is one for
`(-X₀, -X₁)` (`TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_doubleCover_neg`).

Both conditions hold for `c = π / 2`. Without a rotation, `φ_0` sends the minimum `π` of the
source to the maximum `0` of the target. There the unstable manifold `{π}` and the stable manifold
`{0}` are points, and the condition fails.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_doubleCover` and
  `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleMap_doubleCover_neg`: the double cover is
  Morse–Smale for the height function on both sides, and for the negated pseudo-gradients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
-/

public section

open Module Real
open scoped Manifold

namespace TauCeti

local instance morseExamplesCircleDoubleCoverTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The double cover sends the minimum `π` of the height function to `c`. -/
private theorem doubleCover_pi (c : AddCircle (2 * π)) :
    AddCircle.doubleCover c ((π : ℝ) : AddCircle (2 * π)) = c :=
  AddCircle.doubleCover_eq_iff.2 (.inr (by rw [mul_div_cancel_left₀ π two_ne_zero]))

namespace IsAdaptedPseudoGradient

variable {X₀ X₁ : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX₀ : IsAdaptedPseudoGradient circleCos X₀) (hX₁ : IsAdaptedPseudoGradient circleCos X₁)

include hX₀ hX₁ in
/-- **The double cover is Morse–Smale for the height function.** For pseudo-gradients `X₀` and `X₁`
adapted to the height function `circleCos` of the circle, the double cover `x ↦ 2 • x + c` is a
Morse–Smale map for `(X₀, X₁)` when `c ≠ 0`: it does not send the minimum `π`, whose unstable
manifold is a point, to the maximum `0`, whose stable manifold is a point. -/
theorem isMorseSmaleMap_doubleCover {c : AddCircle (2 * π)} (hc : c ≠ 0) :
    IsMorseSmaleMap hX₀ hX₁ (AddCircle.doubleCover c) := by
  refine IsMorseSmaleMap.of_finrank_eq_one hX₀ hX₁ isMorse_circleCos (finrank_self ℝ)
    (finrank_self ℝ) (AddCircle.surjective_mfderiv_doubleCover c)
    fun a b ha hai hb hbi hab ↦ ?_
  rcases mfderiv_circleCos_eq_zero_iff.1 ha with rfl | rfl
  · simp [manifoldMorseIndex_circleCos_zero] at hai
  rcases mfderiv_circleCos_eq_zero_iff.1 hb with rfl | rfl
  · exact hc ((doubleCover_pi c).symm.trans hab)
  · simp [manifoldMorseIndex_circleCos_pi] at hbi

include hX₀ hX₁ in
/-- **The double cover is Morse–Smale for the negated pseudo-gradients.** For pseudo-gradients
`X₀` and `X₁` adapted to the height function `circleCos` of the circle, the double cover
`x ↦ 2 • x + c` is a Morse–Smale map for `(-X₀, -X₁)` when `c ≠ π`: it does not send the maximum
`0`, whose stable manifold for `X₀` is a point, to the minimum `π`, whose unstable manifold for `X₁`
is a point. -/
theorem isMorseSmaleMap_doubleCover_neg {c : AddCircle (2 * π)}
    (hc : c ≠ ((π : ℝ) : AddCircle (2 * π))) :
    IsMorseSmaleMap (hX₀.neg isMorse_circleCos) (hX₁.neg isMorse_circleCos)
      (AddCircle.doubleCover c) := by
  refine IsMorseSmaleMap.of_finrank_eq_one _ _ isMorse_circleCos.neg (finrank_self ℝ)
    (finrank_self ℝ) (AddCircle.surjective_mfderiv_doubleCover c)
    fun a b ha hai hb hbi hab ↦ ?_
  rw [mfderiv_neg_eq_zero_iff] at ha hb
  -- The indices of a critical point for `circleCos` and `-circleCos` add up to `1`.
  have hneg (x : AddCircle (2 * π)) (hx : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos x = 0) :=
    (isMorse_circleCos.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      hx).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  rcases mfderiv_circleCos_eq_zero_iff.1 ha with rfl | rfl
  · rcases mfderiv_circleCos_eq_zero_iff.1 hb with rfl | rfl
    · have := hneg _ hb
      rw [hbi, manifoldMorseIndex_circleCos_zero, finrank_self] at this
      omega
    · exact hc (by simpa using hab)
  · have := hneg _ ha
    rw [hai, manifoldMorseIndex_circleCos_pi, finrank_self] at this
    omega

end IsAdaptedPseudoGradient

end TauCeti
