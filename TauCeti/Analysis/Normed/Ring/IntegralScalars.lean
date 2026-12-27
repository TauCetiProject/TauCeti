/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Analysis.Normed.Ring.CoordinateIntegral

/-!
# The integral scalars of a place of a field

For a ring homomorphism `place : F →+* K` from a field to an ultrametric normed field, the subring
`place.integralScalarSubring` of the `x ∈ F` with `‖place x‖ ≤ 1` is the ring of integers of the
valuation `x ↦ ‖place x‖`. So it is a valuation ring with fraction field `F`; for `F = ℂ` and
`place` an isomorphism of `ℂ` with an algebraic closure of `ℚ_ℓ` followed by its inclusion in
`ℂ_ℓ`, it is a valuation ring of `ℂ` that is not Noetherian. The results on full lattices over a
valuation ring then apply to the lattice `coordinateIntegralSubmodule place b` of the vectors
whose coordinates in a finite basis `b` are integral at `place`; for orthogonal projections see
`TauCeti.Analysis.InnerProductSpace.Projection.FullLattice`.

## Main results

* `RingHom.integers_integralScalarSubring`: the integral scalars are the integers of the
  valuation `x ↦ ‖place x‖`.
* The instances `RingHom.valuationRing_integralScalarSubring` and
  `RingHom.isFractionRing_integralScalarSubring`.
* `RingHom.isUnit_integralScalarSubring_iff`: an integral scalar `x` is a unit if and only if
  `‖place x‖ = 1`.
* `TauCeti.isFullLattice_coordinateIntegralSubmodule`: the coordinate-integral vectors of a finite
  basis form a full lattice.
-/

public section

open Module

variable {F K : Type*} [NormedField K] [IsUltrametricDist K]

namespace RingHom

/-- The integral scalars of `place : F →+* K` are the integers of the valuation `x ↦ ‖place x‖`
of `F`. -/
theorem integers_integralScalarSubring [CommRing F] (place : F →+* K) :
    (NormedField.valuation.comap place).Integers place.integralScalarSubring where
  hom_inj := Subtype.val_injective
  map_le_one x := by
    simpa [← NNReal.coe_le_coe, Algebra.algebraMap_ofSubsemiring_apply] using
      mem_integralScalarSubring.mp x.property
  exists_of_le_one x hx :=
    ⟨⟨x, mem_integralScalarSubring.mpr (by simpa [← NNReal.coe_le_coe] using hx)⟩, rfl⟩

variable [Field F] (place : F →+* K)

/-- The integral scalars of a place of a field form a valuation ring. -/
instance valuationRing_integralScalarSubring : ValuationRing place.integralScalarSubring :=
  ValuationRing.of_integers _ place.integers_integralScalarSubring

/-- A field is the fraction field of the integral scalars of each of its places. -/
instance isFractionRing_integralScalarSubring : IsFractionRing place.integralScalarSubring F :=
  place.integers_integralScalarSubring.isFractionRing

/-- An integral scalar `x` of a place of a field is a unit if and only if `‖place x‖ = 1`. -/
theorem isUnit_integralScalarSubring_iff {x : place.integralScalarSubring} :
    IsUnit x ↔ ‖place (x : F)‖ = 1 := by
  simpa [← NNReal.coe_inj, Algebra.algebraMap_ofSubsemiring_apply] using
    place.integers_integralScalarSubring.isUnit_iff_valuation_eq_one (x := x)

end RingHom

namespace TauCeti

/-- The vectors whose coordinates in a finite basis `b` are integral at `place` form a full
lattice over the integral scalars. -/
instance isFullLattice_coordinateIntegralSubmodule [Field F] {ι E : Type*} [Finite ι]
    [AddCommGroup E] [Module F E] (place : F →+* K) (b : Basis ι F E) :
    (coordinateIntegralSubmodule place b).IsFullLattice F :=
  coordinateIntegralSubmodule_eq_span place b ▸ inferInstance

end TauCeti
