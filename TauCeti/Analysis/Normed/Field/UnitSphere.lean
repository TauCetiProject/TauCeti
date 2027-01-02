/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The unit sphere of a normed ring

Mathlib makes the unit sphere `sphere (0 : 𝕜) 1` of a seminormed ring with multiplicative norm a
submonoid (`Submonoid.unitSphere`), and for a normed division ring a topological group
(`Metric.sphere.instIsTopologicalGroup`) mapping into the units of `𝕜` (`unitSphereToUnits`).
This file records its inclusion into `𝕜` itself as a continuous monoid homomorphism, so that a
continuous homomorphism into the unit sphere, for example one obtained from a universal property
of profinite groups, can be read as a continuous homomorphism into `𝕜`.

In a normed division ring, the orbits of left multiplication by elements of norm one are the level
sets of the norm.

## Main definitions

* `TauCeti.ContinuousMonoidHom.unitSphereSubtype 𝕜`: the inclusion `sphere (0 : 𝕜) 1 →ₜ* 𝕜`.

## Main results

* `TauCeti.norm_eq_norm_iff_exists_norm_eq_one_mul_eq`: two elements of a normed division ring have
  equal norm if and only if they differ by a left factor of norm one.
-/

public section

open Metric

/-- Two elements of a normed division ring have the same norm if and only if left multiplication by
an element of norm one takes the first to the second. Over `ℝ` and `ℂ`, the case where one of the
elements is the norm of the other is `RCLike.exists_norm_mul_eq_self`. -/
theorem TauCeti.norm_eq_norm_iff_exists_norm_eq_one_mul_eq {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {x y : 𝕜} : ‖x‖ = ‖y‖ ↔ ∃ u : 𝕜, ‖u‖ = 1 ∧ u * x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu, hux⟩ ↦ by rw [← hux, norm_mul, hu, one_mul]⟩
  rcases eq_or_ne x 0 with rfl | hx
  · obtain rfl : y = 0 := by simpa using h.symm
    exact ⟨1, norm_one, mul_zero 1⟩
  · exact ⟨y / x, by rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 hx)], div_mul_cancel₀ y hx⟩

namespace TauCeti.ContinuousMonoidHom

variable (𝕜 : Type*) [SeminormedRing 𝕜] [NormMulClass 𝕜] [NormOneClass 𝕜]

/-- The inclusion of the unit sphere of a seminormed ring with multiplicative norm, as a
continuous monoid homomorphism. -/
def unitSphereSubtype : sphere (0 : 𝕜) 1 →ₜ* 𝕜 where
  __ := (Submonoid.unitSphere 𝕜).subtype
  continuous_toFun := continuous_subtypeVal

@[simp]
theorem unitSphereSubtype_apply (x : sphere (0 : 𝕜) 1) : unitSphereSubtype 𝕜 x = (x : 𝕜) :=
  (rfl)

end TauCeti.ContinuousMonoidHom
