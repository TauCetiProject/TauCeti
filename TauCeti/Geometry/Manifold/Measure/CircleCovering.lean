/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Measure.Submersion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# The covering of the circle by the real line and null sets

The covering `t ↦ e^{2πit}` of the unit circle `S¹` by `ℝ` is a smooth local diffeomorphism
(`TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`), with surjective differential, so it pulls
null sets of `S¹` back to null sets of `ℝ` (`TauCeti.isNullSet_preimage_circleExp_two_pi_mul`).
In particular every fibre is null, since a point of the one-dimensional manifold `S¹` is null
(`TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`); the fibre over `1` is `ℤ`.

This is the circle Check of `SobolevMapsBetweenManifolds` §3.3 (null sets under `C¹` maps).

## Main results

* `TauCeti.isLocalDiffeomorph_circleExp`: `Circle.exp : ℝ → S¹` is a `C^n` local diffeomorphism.
* `TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`: so is `t ↦ e^{2πit}`.
* `TauCeti.isNullSet_preimage_circleExp_two_pi_mul`: its preimages of null sets are null.
* `TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`: its fibres are null.
-/

public section

open Real Set
open scoped ContDiff Manifold

namespace TauCeti

/-- `Circle.exp : ℝ → S¹` is a `C^n` local diffeomorphism, for every regularity `n`. -/
theorem isLocalDiffeomorph_circleExp {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) n Circle.exp :=
  isLocalDiffeomorphAt_circleExp

/-- The covering `t ↦ e^{2πit}` of the circle by the real line is a `C^n` local diffeomorphism,
for every regularity `n`: it is `Circle.exp` after the linear isomorphism `t ↦ 2πt` of `ℝ`. -/
theorem isLocalDiffeomorph_circleExp_two_pi_mul {n : WithTop ℕ∞} :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) n fun t : ℝ ↦ Circle.exp (2 * π * t) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  -- Multiplication by `2π`, as a partial diffeomorphism of `ℝ` defined everywhere.
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π) hπ)
  intro t
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n L t :=
    isLocalDiffeomorphAt_of_eqOn (Φ := L.toPartialDiffeomorph) (by simp)
      fun s _ ↦ by rw [L.coe_toPartialDiffeomorph]
  exact IsLocalDiffeomorphAt.comp (hf := hL) (hg := isLocalDiffeomorphAt_circleExp (L t))

/-- The covering `t ↦ e^{2πit}` pulls null sets of the circle back to null sets of `ℝ`. -/
theorem isNullSet_preimage_circleExp_two_pi_mul {s : Set Circle} (hs : IsNullSet (𝓡 1) s) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' s) := by
  have h := isLocalDiffeomorph_circleExp_two_pi_mul (n := 1)
  -- A local diffeomorphism has surjective differential everywhere.
  simpa using hs.inter_preimage_of_surjective_mfderiv (U := univ) h.contMDiff.contMDiffOn
    isOpen_univ fun t _ ↦ by
      rw [← (h t).mfderivToContinuousLinearEquiv_coe one_ne_zero]
      exact ContinuousLinearEquiv.surjective _

/-- Every fibre of the covering `t ↦ e^{2πit}` is null: points of the circle are null, and the
covering pulls null sets back to null sets. -/
theorem isNullSet_preimage_circleExp_two_pi_mul_singleton (z : Circle) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {z}) :=
  isNullSet_preimage_circleExp_two_pi_mul (countable_singleton z).isNullSet

end TauCeti
