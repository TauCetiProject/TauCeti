/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Topology

/-!
# Finiteness of local isogeny cohomology at every place of a number field

Let `K` be a number field and `v` a place of `K`, finite or infinite, with completion `K_v`. For an
isogeny `ψ` of elliptic curves over `K_v`, the group `H¹(K_v, E₁[ψ])` is finite: at a finite
place since `K_v` is a finite extension of `ℚ_p`
(`TauCeti.Isogeny.finite_H1_kerCoeff_adicCompletion`), and at an infinite place by the
archimedean Euler characteristic (`TauCeti.Isogeny.finite_H1_kerCoeff_completion`). This file
combines the two cases into one instance over `GlobalNumberFields.Place K`, the form used for the
local Tate pairings at all places of `K`. Their pointwise quotient topologies are discrete,
since the finite kernel coefficients make the coboundaries closed.

## Main results

* `TauCeti.Isogeny.finite_H1_kerCoeff_placeCompletion`: `H¹(K_v, E₁[ψ])` is finite at every
  place `v`.
-/

public section

namespace TauCeti.Isogeny

open TauCeti.ContCohomology Hom

/-- **Finiteness of local cohomology at every place**: at a place `v` of `K`, finite or infinite,
`H¹` of the kernel of an isogeny over the completion `K_v` is finite. -/
instance finite_H1_kerCoeff_placeCompletion {K : Type} [Field K] [NumberField K]
    (v : GlobalNumberFields.Place K)
    {E₁ E₂ : WeierstrassCurve v.Completion} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) :
    Finite (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) := by
  cases v with
  | inl v => exact finite_H1_kerCoeff_adicCompletion v ψ
  | inr w => exact finite_H1_kerCoeff_completion ψ

/-- Local isogeny cohomology at every place carries the discrete pointwise quotient topology. -/
instance discreteTopology_H1_kerCoeff_placeCompletion {K : Type} [Field K] [NumberField K]
    (v : GlobalNumberFields.Place K)
    {E₁ E₂ : WeierstrassCurve v.Completion} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) :
    DiscreteTopology (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) := by
  have := ψ.finite_kerCoeff_ofIsogeny
  -- Supplying separation explicitly avoids a search through the quotient defining `H1`.
  have : T1Space (H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny ψ).KerCoeff) :=
    t1Space_H1 _ _
  exact Finite.instDiscreteTopology

end TauCeti.Isogeny
