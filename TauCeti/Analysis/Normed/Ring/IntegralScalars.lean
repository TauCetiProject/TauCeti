/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.Analysis.Normed.Ring.CoordinateIntegral
import TauCeti.Algebra.Module.Lattice.NormalizedLength
import TauCeti.Algebra.Module.Lattice.ValuationRing

/-!
# The integral scalars of a place of a field

For a ring homomorphism `place : F →+* K` from a field to an ultrametric normed field, the subring
`place.integralScalarSubring` of the `x ∈ F` with `‖place x‖ ≤ 1` is the ring of integers of the
valuation `x ↦ ‖place x‖`. So it is a valuation ring with fraction field `F`; for `F = ℂ` and
`place` an isomorphism of `ℂ` with an algebraic closure of `ℚ_ℓ` followed by its inclusion in
`ℂ_ℓ`, it is a valuation ring of `ℂ` that is not Noetherian. The results on full lattices over a
valuation ring then apply to the lattice `coordinateIntegralSubmodule place b` of the vectors
whose coordinates in a finite basis `b` are integral at `place`, and to any full lattice `L` over
`place.integralScalarSubring`; for orthogonal projections see
`TauCeti.Analysis.InnerProductSpace.Projection.FullLattice`.

## Main results

* `RingHom.integers_integralScalarSubring`: the integral scalars are the integers of the
  valuation `x ↦ ‖place x‖`.
* The instances `RingHom.valuationRing_integralScalarSubring` and
  `RingHom.isFractionRing_integralScalarSubring`.
* `RingHom.isUnit_integralScalarSubring_iff`: an integral scalar `x` is a unit if and only if
  `‖place x‖ = 1`.
* `RingHom.exists_smul_mem_isFullLattice_maximal`: every nonzero vector in a space with a full
  lattice over the integral scalars scales to a maximal integral vector.
* `RingHom.norm_det_le_inv_of_comp_preserves_isFullLattice`: if `Λ ∘ T` preserves a full lattice
  `M` and `0 < c ≤ ‖place (det Λ)‖`, then `‖place (det T)‖ ≤ c⁻¹`.
* `TauCeti.isFullLattice_coordinateIntegralSubmodule`: the coordinate-integral vectors of a finite
  basis form a full lattice.

## Provenance

`RingHom.exists_smul_mem_isFullLattice_maximal` and
`RingHom.norm_det_le_inv_of_comp_preserves_isFullLattice` are adapted from
`New.DescentPair.exists_smul_mem_integralForms_maximal` and
`New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC),
generalized to arbitrary full lattices over `place.integralScalarSubring`.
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

/-- Every nonzero vector `v` in a vector space with a full lattice `L` over the integral scalars
of `place : F →+* K` can be scaled to a maximal integral vector: there is `c ≠ 0` such that
`c • v ∈ L`, and `α • c • v ∈ L` implies `‖place α‖ ≤ 1`. -/
theorem exists_smul_mem_isFullLattice_maximal {V : Type*} [AddCommGroup V] [Module F V]
    (L : Submodule place.integralScalarSubring V) [L.IsFullLattice F] {v : V} (hv : v ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ c • v ∈ L ∧ ∀ α : F, α • c • v ∈ L → ‖place α‖ ≤ 1 := by
  have := Submodule.IsLattice.free_of_valuationRing F L
  let b := (Module.Free.chooseBasis place.integralScalarSubring L).extendOfIsFullLattice F
  have hL : TauCeti.coordinateIntegralSubmodule place b = L :=
    (TauCeti.coordinateIntegralSubmodule_eq_span place b).trans
      (Module.Basis.span_range_extendOfIsFullLattice _)
  have hmem (x : V) : x ∈ L ↔ ∀ i, ‖place (b.repr x i)‖ ≤ 1 :=
    (SetLike.ext_iff.mp hL x).symm.trans
      (TauCeti.mem_coordinateIntegralSubmodule.trans TauCeti.isCoordinateIntegralAt_def)
  have hne : (b.repr v).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hv)
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image _ (fun i ↦ ‖place (b.repr v i)‖) hne
  have hv₀ : b.repr v i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hpos : 0 < ‖place (b.repr v i₀)‖ := norm_pos_iff.mpr ((map_ne_zero place).mpr hv₀)
  refine ⟨(b.repr v i₀)⁻¹, inv_ne_zero hv₀, (hmem _).mpr fun i ↦ ?_, fun α hα ↦ ?_⟩
  · rw [map_smul, smul_apply, smul_eq_mul, map_mul, map_inv₀, norm_mul, norm_inv,
      inv_mul_le_iff₀ hpos, mul_one]
    by_cases hi : i ∈ (b.repr v).support
    · exact hmax i hi
    · simp [Finsupp.notMem_support_iff.mp hi, hpos.le]
  · have h := (hmem _).mp hα i₀
    simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀] using h

/-- If an auxiliary endomorphism `Λ` of `V` with `0 < c ≤ ‖place (det Λ)‖` satisfies
`Λ (T x) ∈ M` for every `x` in a full lattice `M` over the integral scalars of `place`,
then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_isFullLattice {V : Type*} [AddCommGroup V] [Module F V]
    (M : Submodule place.integralScalarSubring V) [M.IsFullLattice F]
    (T Λ : Module.End F V) {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ x ∈ M, Λ (T x) ∈ M) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  have := Submodule.IsLattice.free_of_valuationRing F M
  have hle : ‖place (LinearMap.det (Λ ∘ₗ T))‖ ≤ 1 := by
    simpa only [Submodule.latticeDetNorm_self] using
      Submodule.norm_det_le_latticeDetNorm (place := place) (N := M) (M := M) (Λ := Λ ∘ₗ T)
        (fun x hx ↦ hcomp x hx)
  rw [LinearMap.det_comp, map_mul, norm_mul] at hle
  have hmul := (mul_le_mul_of_nonneg_right hdet (norm_nonneg _)).trans hle
  rwa [← le_div_iff₀' hc, one_div] at hmul

end RingHom

namespace TauCeti

/-- The vectors whose coordinates in a finite basis `b` are integral at `place` form a full
lattice over the integral scalars. -/
instance isFullLattice_coordinateIntegralSubmodule [Field F] {ι E : Type*} [Finite ι]
    [AddCommGroup E] [Module F E] (place : F →+* K) (b : Basis ι F E) :
    (coordinateIntegralSubmodule place b).IsFullLattice F :=
  coordinateIntegralSubmodule_eq_span place b ▸ inferInstance

end TauCeti
