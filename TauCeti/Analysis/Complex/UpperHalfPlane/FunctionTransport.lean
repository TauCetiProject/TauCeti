/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.RepresentationTheory.Continuous.FunctionTransport

/-!
# Transport of upper-half-plane functions through continuous intertwiners

Bounded complex-linear intertwiners preserve holomorphy on the upper half-plane and the standard
boundedness and vanishing conditions at `i∞`. Generic covariance and filter-transport results live
in `TauCeti.RepresentationTheory.Continuous.FunctionTransport`.
-/

public section

open Filter UpperHalfPlane
open scoped ContRepresentation Manifold Topology

namespace TauCeti

section UpperHalfPlaneFunctionTransport

variable {G V W : Type*} [Monoid G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {π : ContRepresentation ℂ G V} {ρ : ContRepresentation ℂ G W}

/-- A bounded complex-linear intertwiner preserves holomorphy on the upper half-plane. -/
theorem mdifferentiable_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, W) (fun z => T (F z)) :=
  T.toContinuousLinearMap.differentiable.comp_mdifferentiable hF

/-- Pointwise application of a bounded intertwiner preserves boundedness at `i∞`. -/
theorem isBoundedAtImInfty_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : IsBoundedAtImInfty F) : IsBoundedAtImInfty (fun z => T (F z)) :=
  boundedAtFilter_intertwiner T hF

/-- Pointwise application of a bounded intertwiner preserves vanishing at `i∞`. -/
theorem isZeroAtImInfty_intertwiner (T : π →ⁱL ρ) {F : ℍ → V}
    (hF : IsZeroAtImInfty F) : IsZeroAtImInfty (fun z => T (F z)) :=
  zeroAtFilter_intertwiner T hF

end UpperHalfPlaneFunctionTransport

end TauCeti
