/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The closed-form distance on the unit ball

For `w` and `w'` in `EuclideanSpace 𝕜 q`, with `𝕜` equal to `ℝ` or `ℂ`, this file defines the
closed-form expression
`ballDist w w' = √2 * arcosh (‖1 - ⟪w, w'⟫‖ / √((1 - ‖w‖²) (1 - ‖w'‖²)))`.
Over `ℂ` it is the closed form of the distance of the invariant Kähler metric with potential
`-log (1 - ‖w‖²)` on the unit ball, the bounded model of complex hyperbolic space. This file uses
only the expression: it does not prove the identification with a Riemannian distance.

The formula is a total function on `EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`. Off the open unit
ball the square root and the division give junk values: for instance `ballDist w w' = 0` when
`(1 - ‖w‖²)(1 - ‖w'‖²) ≤ 0`.

## Main definitions

* `TauCeti.ballDist`: the closed-form distance on the unit ball.

## Main statements

* `TauCeti.ballDist_zero_left`: the distance from the origin, `ballDist 0 w = √2 * artanh ‖w‖`.
  This holds for every `w`: for `‖w‖ ≥ 1` both sides are `0`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The **distance on the unit ball** in closed form:
`ballDist w w' = √2 * arcosh (‖1 - ⟪w, w'⟫‖ / √((1 - ‖w‖²) (1 - ‖w'‖²)))`.
The expression is defined on all of `EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`; its values off
the open unit ball are junk values. -/
noncomputable def ballDist (w w' : EuclideanSpace 𝕜 q) : ℝ :=
  √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)))

/-- The unfolding lemma of `ballDist`. -/
theorem ballDist_def (w w' : EuclideanSpace 𝕜 q) :
    ballDist w w' = √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2))) :=
  (rfl)

/-- The **distance from the origin**: `ballDist 0 w = √2 * artanh ‖w‖`. For `‖w‖ ≥ 1` both sides
are `0`. -/
theorem ballDist_zero_left (w : EuclideanSpace 𝕜 q) : ballDist 0 w = √2 * artanh ‖w‖ := by
  rw [ballDist_def, inner_zero_left, sub_zero, norm_one, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_mul]
  rcases lt_or_ge ‖w‖ 1 with hw | hw
  · rw [← cosh_artanh ⟨by linarith [norm_nonneg w], hw⟩,
      arcosh_cosh (artanh_nonneg (norm_nonneg w))]
  · -- Both sides are `0`: `arcosh 0 = log √(-1) = log 0`.
    rw [sqrt_eq_zero_of_nonpos (x := 1 - ‖w‖ ^ 2) (by nlinarith), div_zero,
      artanh_eq_zero_iff.mpr (Or.inr (Or.inr hw))]
    norm_num [arcosh, sqrt_eq_zero_of_nonpos]

end TauCeti
