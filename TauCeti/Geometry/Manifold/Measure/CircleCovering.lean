/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Measure.Submersion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The covering of the circle by the real line and null sets

The covering `t ↦ e^{2πit}` of the unit circle `S¹` by `ℝ` is a smooth local diffeomorphism
(`TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`), so it pulls null sets of `S¹` back to null
sets of `ℝ` (`TauCeti.isNullSet_preimage_circleExp_two_pi_mul`). In particular every fibre is null,
since a point of the one-dimensional manifold `S¹` is null
(`TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`); the fibre over `1` is `ℤ`.

## Main results

* `TauCeti.isNullSet_preimage_circleExp_two_pi_mul`: the preimages of null sets under
  `t ↦ e^{2πit}` are null.
* `TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`: its fibres are null.
-/

public section

open Real Set
open scoped Manifold

namespace TauCeti

/-- The covering `t ↦ e^{2πit}` pulls null sets of the circle back to null sets of `ℝ`. -/
theorem isNullSet_preimage_circleExp_two_pi_mul {s : Set Circle} (hs : IsNullSet (𝓡 1) s) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' s) :=
  (isLocalDiffeomorph_circleExp_two_pi_mul (n := 1)).isNullSet_preimage le_rfl hs

/-- Every fibre of the covering `t ↦ e^{2πit}` is null: points of the circle are null, and the
covering pulls null sets back to null sets. -/
theorem isNullSet_preimage_circleExp_two_pi_mul_singleton (z : Circle) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {z}) :=
  isNullSet_preimage_circleExp_two_pi_mul (countable_singleton z).isNullSet

end TauCeti
