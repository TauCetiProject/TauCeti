/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.Circle
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# Stable and unstable sets of the height function of the circle

Let `Y` be **any** pseudo-gradient field adapted to the height function `circleCos` of the circle
`S¹ = ℝ ⧸ 2πℤ`. The height function has two critical points, the maximum `0` and the minimum `π`.
For the flow of `Y`:

* nothing flows into the maximum: `W^s(0) = {0}`;
* nothing flows out of the minimum: `W^u(π) = {π}`;
* everything except the minimum flows out of the maximum: `W^u(0) = S¹ ∖ {π}`;
* everything except the maximum flows into the minimum: `W^s(π) = S¹ ∖ {0}`.

These are the circle's counterparts of the stable and unstable sets of the height function of the
sphere (`TauCeti.Geometry.Manifold.Morse.Sphere.PseudoGradient`). They do not depend on the choice
of `Y`.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `stableSet_circleCos_zero`, `unstableSet_circleCos_pi`, `unstableSet_circleCos_zero` and
  `stableSet_circleCos_pi`: the four sets.
* `coe_pi_div_two_mem_unstableSet_inter_stableSet_circleCos`: the point `π / 2` lies on a
  trajectory from the maximum to the minimum.
* `span_mtangentConeAt_unstableSet_circleCos_eq_top`: at a regular point, the tangent space of an
  unstable manifold is the whole tangent line.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2.
-/

public section

open Set Real
open scoped Manifold

namespace TauCeti

local instance morseExamplesCirclePseudoGradientTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

namespace IsAdaptedPseudoGradient

variable {Y : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hY : IsAdaptedPseudoGradient circleCos Y)
include hY

/-- **Nothing flows out of the minimum.** The unstable manifold of the minimum `π` of the height
function of the circle is `{π}`. -/
@[simp]
theorem unstableSet_circleCos_pi :
    hY.flow.unstableSet ((π : ℝ) : AddCircle (2 * π)) =
      ({((π : ℝ) : AddCircle (2 * π))} : Set (AddCircle (2 * π))) :=
  hY.unstableSet_eq_singleton_of_lt fun y hy ↦ by
    rw [circleCos_pi]
    exact (neg_one_le_circleCos y).lt_of_ne fun h ↦ hy (circleCos_eq_neg_one_iff.1 h.symm)

/-- **Nothing flows into the maximum.** The stable manifold of the maximum `0` of the height
function of the circle is `{0}`. -/
@[simp]
theorem stableSet_circleCos_zero :
    hY.flow.stableSet (0 : AddCircle (2 * π)) =
      ({(0 : AddCircle (2 * π))} : Set (AddCircle (2 * π))) :=
  hY.stableSet_eq_singleton_of_lt fun y hy ↦ by
    rw [circleCos_zero]
    exact (circleCos_le_one y).lt_of_ne fun h ↦ hy (circleCos_eq_one_iff.1 h)

/-- Every point of the circle but the minimum `π` lies on the unstable manifold of the maximum. -/
@[simp]
theorem unstableSet_circleCos_zero :
    hY.flow.unstableSet (0 : AddCircle (2 * π)) =
      ({((π : ℝ) : AddCircle (2 * π))} : Set (AddCircle (2 * π)))ᶜ :=
  hY.unstableSet_eq_compl_of_critical_eq_or_eq
    (fun _ ↦ eq_zero_or_eq_pi_of_mfderiv_circleCos_eq_zero) Real.Angle.pi_ne_zero.symm
    hY.unstableSet_circleCos_pi

/-- Every point of the circle but the maximum `0` lies on the stable manifold of the minimum. -/
@[simp]
theorem stableSet_circleCos_pi :
    hY.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) =
      ({(0 : AddCircle (2 * π))} : Set (AddCircle (2 * π)))ᶜ :=
  hY.stableSet_eq_compl_of_critical_eq_or_eq
    (fun _ ↦ eq_zero_or_eq_pi_of_mfderiv_circleCos_eq_zero) Real.Angle.pi_ne_zero.symm
    hY.stableSet_circleCos_zero

/-- The point `π / 2` lies on the trajectory from the maximum `0` to the minimum `π`. -/
theorem coe_pi_div_two_mem_unstableSet_inter_stableSet_circleCos :
    ((π / 2 : ℝ) : AddCircle (2 * π)) ∈
      hY.flow.unstableSet 0 ∩ hY.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) := by
  have hc : circleCos ((π / 2 : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [circleCos_coe, cos_pi_div_two]
  rw [hY.unstableSet_circleCos_zero, hY.stableSet_circleCos_pi]
  refine ⟨fun hπ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [mem_singleton_iff.1 hπ, circleCos_pi] at hc
    norm_num at hc
  · rw [mem_singleton_iff.1 h0, circleCos_zero] at hc
    norm_num at hc

/-- At a point of the circle which is not critical, the tangent space of its unstable manifold is
the whole tangent line: that unstable manifold is the open set `S¹ ∖ {π}`. -/
theorem span_mtangentConeAt_unstableSet_circleCos_eq_top {c θ : AddCircle (2 * π)}
    (hθ : θ ∈ hY.flow.unstableSet c) (hcrit : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ ≠ 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ) (hY.flow.unstableSet c) θ) = ⊤ := by
  have hθπ : θ ≠ (π : ℝ) := by rintro rfl; exact hcrit mfderiv_circleCos_pi
  rcases eq_zero_or_eq_pi_of_mfderiv_circleCos_eq_zero (hY.mfderiv_eq_zero_of_mem_unstableSet hθ)
    with rfl | rfl
  · exact span_mtangentConeAt_eq_top_of_mem_nhds
      (hY.unstableSet_circleCos_zero ▸ isOpen_compl_singleton.mem_nhds hθπ)
  · rw [hY.unstableSet_circleCos_pi] at hθ
    exact absurd hθ hθπ

end IsAdaptedPseudoGradient

end TauCeti
