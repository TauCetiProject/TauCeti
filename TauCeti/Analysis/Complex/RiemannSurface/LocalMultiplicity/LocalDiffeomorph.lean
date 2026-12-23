/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-!
# Local biholomorphisms of Riemann surfaces

A locally injective holomorphic map between Riemann surfaces has local multiplicity one
everywhere, so it is a local biholomorphism.

## Main declaration

* `MDifferentiable.isLocalDiffeomorph_of_isLocallyInjective`: the criterion for a
  holomorphic map of Riemann surfaces to be a local biholomorphism.
-/

public section

open Filter TauCeti.RiemannSurface
open scoped Manifold Topology

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] {f : X → Y}

/-- A locally injective holomorphic map between Riemann surfaces is a local biholomorphism. -/
theorem MDifferentiable.isLocalDiffeomorph_of_isLocallyInjective
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hinj : IsLocallyInjective f) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 f := by
  intro x
  have hnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := .of_forall hf
  exact (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt hnear).1
    ((localMultiplicity_eq_one_iff hnear).2 (isLocallyInjective_iff_nhds.1 hinj x))
