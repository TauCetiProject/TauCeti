/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Analysis.Normed.Ring.CoordinateIntegral
import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# The integral scalars of a place of a field

For a ring homomorphism `place : F →+* K` from a field to an ultrametric normed field, the subring
`place.integralScalarSubring` of the `x ∈ F` with `‖place x‖ ≤ 1` is the ring of integers of the
valuation `x ↦ ‖place x‖`. So it is a valuation ring with fraction field `F`; for `F = ℂ` and
`place` an isomorphism of `ℂ` with an algebraic closure of `ℚ_ℓ` followed by its inclusion in
`ℂ_ℓ`, it is a valuation ring of `ℂ` that is not Noetherian. The results on full lattices over a
valuation ring then apply to the lattice `coordinateIntegralSubmodule place b` of the vectors
whose coordinates in a finite basis `b` are integral at `place`; conversely, every full lattice over
`place.integralScalarSubring` is the coordinate-integral submodule of a finite `F`-basis, and every
nonzero vector can be scaled to valuation `0` in it. For orthogonal projections see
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
* `RingHom.exists_basis_coordinateIntegralSubmodule_eq`: every full lattice over
  `place.integralScalarSubring` is the coordinate-integral submodule of a finite `F`-basis.
* `RingHom.exists_smul_mem_fullLattice_maximal`: every nonzero vector has a nonzero scalar multiple
  in a full lattice over `place.integralScalarSubring` that is maximal at `place`.

## Attribution

`RingHom.exists_smul_mem_fullLattice_maximal` is adapted from
`New.DescentPair.exists_smul_mem_integralForms_maximal` in `src/New/OneLift/LiftVolumeHeight.lean`
of [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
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

/-- Every full lattice over the integral scalars `place.integralScalarSubring` is the
coordinate-integral submodule of a finite `F`-basis of `E`. -/
theorem exists_basis_coordinateIntegralSubmodule_eq {E : Type*} [AddCommGroup E] [Module F E]
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice F] :
    ∃ b : Basis (Fin (finrank F E)) F E, TauCeti.coordinateIntegralSubmodule place b = L := by
  have := Submodule.IsLattice.free_of_valuationRing F L
  have := Module.Finite.of_isFullLattice L (A := F)
  obtain ⟨b, hb⟩ := L.exists_basis_eq_span (Module.finBasis F E)
  exact ⟨b, by rw [TauCeti.coordinateIntegralSubmodule_eq_span, ← hb]⟩

/-- Every nonzero vector `x` in an `F`-vector space with a full
`place.integralScalarSubring`-lattice `L` can be scaled to valuation `0` at `place`: there is
`c ≠ 0` such that `c • x ∈ L`, and `α • c • x ∈ L` implies `‖place α‖ ≤ 1`. -/
theorem exists_smul_mem_fullLattice_maximal {E : Type*} [AddCommGroup E] [Module F E]
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice F] {x : E} (hx : x ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ c • x ∈ L ∧ ∀ α : F, α • c • x ∈ L → ‖place α‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hx)
  have : Nonempty (Fin (finrank F E)) := ⟨i₀⟩
  obtain ⟨i, hmax⟩ := _root_.Finite.exists_max fun j : Fin (finrank F E) ↦ ‖place (b.repr x j)‖
  have hi_pos : 0 < ‖place (b.repr x i)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (map_ne_zero_iff place place.injective |>.mpr hi₀)) (hmax i₀)
  have hi_ne : b.repr x i ≠ 0 := fun h ↦ by simp [h] at hi_pos
  refine ⟨(b.repr x i)⁻¹, inv_ne_zero hi_ne, ?_, fun α hα ↦ ?_⟩
  · rw [← hb, TauCeti.mem_coordinateIntegralSubmodule, TauCeti.isCoordinateIntegralAt_def]
    intro j
    simpa [smul_eq_mul, norm_mul] using (inv_mul_le_one₀ hi_pos).mpr (hmax j)
  · rw [← hb, TauCeti.mem_coordinateIntegralSubmodule, TauCeti.isCoordinateIntegralAt_def] at hα
    simpa [smul_eq_mul, hi_ne] using hα i

end RingHom

namespace TauCeti

/-- The vectors whose coordinates in a finite basis `b` are integral at `place` form a full
lattice over the integral scalars. -/
instance isFullLattice_coordinateIntegralSubmodule [Field F] {ι E : Type*} [Finite ι]
    [AddCommGroup E] [Module F E] (place : F →+* K) (b : Basis ι F E) :
    (coordinateIntegralSubmodule place b).IsFullLattice F :=
  coordinateIntegralSubmodule_eq_span place b ▸ inferInstance

end TauCeti
