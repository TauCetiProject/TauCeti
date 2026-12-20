/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# Chord slope from a difference equation

If a function `f : 𝕜 → 𝕜` over a field satisfies `f b - f a = s * (b - a)` at two distinct points
`a ≠ b`, then `s = slope f a b`.

## Main statements

* `TauCeti.eq_slope_of_sub_eq_mul_sub`: if `f b - f a = s * (b - a)` and `a ≠ b`, then
  `s = slope f a b`.

## Provenance

Adapted from `rankineHugoniotSpeed_eq_slope` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit `3109340`, `PDE/Hyperbolic/ConservationLaw/Scalar/ConvexShock.lean`, Apache-2.0. PDEAtlas
states the identity for a Rankine–Hugoniot predicate over `ℝ`; here it is stated for the bare
difference equation over an arbitrary field.
-/

public section

namespace TauCeti

/-- If `f b - f a = s * (b - a)` at two distinct points `a ≠ b` of a field, then `s` is the
chord slope `slope f a b`. -/
theorem eq_slope_of_sub_eq_mul_sub {𝕜 : Type*} [Field 𝕜] {f : 𝕜 → 𝕜} {a b s : 𝕜}
    (h : f b - f a = s * (b - a)) (hab : a ≠ b) :
    s = slope f a b := by
  rw [slope_def_field, h, mul_div_cancel_right₀ _ (sub_ne_zero.2 hab.symm)]

end TauCeti
