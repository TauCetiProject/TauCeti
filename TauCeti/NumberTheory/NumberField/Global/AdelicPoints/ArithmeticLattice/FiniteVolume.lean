/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic.RealPoints
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SpecialLinear
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.MeasureTheory.Group.Lattice.Commensurable
import TauCeti.MeasureTheory.Group.Lattice.Map
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.FiniteVolume
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Arithmetic subgroups of `SLₙ` are lattices in the real points

Let `Γ` be an arithmetic subgroup of `SLₙ(ℚ)`. Then `Γ` is commensurable with `SLₙ(ℤ)`, which is a
lattice in `SLₙ(ℝ)`, so the image of `Γ` in `SLₙ(ℝ)` is a lattice as well: it is discrete and the
quotient has finite volume. Here `SLₙ(ℝ)` is the group of real points of the algebraic group `SLₙ`
over `ℚ`, with an arbitrary Haar measure. Since `SLₙ` has no nontrivial rational characters, this is
the theorem of Borel and Harish-Chandra for the group `SLₙ`.

## Main results

* `TauCeti.AdelicPoints.IsSArithmetic.isLattice_map_rationalToReal_specialLinear`: the image in
  `SLₙ(ℝ)` of an arithmetic subgroup of `SLₙ(ℚ)` is a lattice.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Section 5.
-/

public section

open IsDedekindDomain MeasureTheory

namespace TauCeti.AdelicPoints

open IntegralModel (SIntegerModel)

/-- **Arithmetic subgroups of `SLₙ(ℚ)` are lattices in `SLₙ(ℝ)`.** -/
theorem IsSArithmetic.isLattice_map_rationalToReal_specialLinear {n : ℕ}
    {Γ : Subgroup (WithConv (SpecialLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℚ))}
    (hΓ : IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) Γ)
    [MeasurableSpace (WithConv (SpecialLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ))]
    [BorelSpace (WithConv (SpecialLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ))]
    (μ : Measure (WithConv (SpecialLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ))) [μ.IsHaarMeasure] :
    (Γ.map (rationalToReal ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n))).IsLattice μ := by
  have hcomm := hΓ.commensurable <| (SIntegerModel.specialLinear ℚ n
    (∅ : Set (HeightOneSpectrum ℤ))).isSArithmetic_globalPoints subset_rfl
  -- `SpecialLinear.coe_pointsContinuousMulEquiv` is about the coercion to `≃*`. Here the coercion
  -- goes directly to homomorphisms.
  have h : (SpecialLinear.pointsContinuousMulEquiv ℚ ℝ n :
        WithConv (SpecialLinear.coordinateHopfAlgebra ℚ n →ₐ[ℚ] ℝ) →*
          Matrix.SpecialLinearGroup (Fin n) ℝ) = SpecialLinear.pointsMulEquiv (A := ℝ) ℚ n := by
    ext1 g
    exact SpecialLinear.pointsContinuousMulEquiv_apply n g
  rw [(hcomm.map (rationalToReal ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n))).isLattice_iff,
    ← (SpecialLinear.pointsContinuousMulEquiv ℚ ℝ n).isLattice_map_iff (ν := Measure.haar), h,
    map_map_rationalToReal_globalPoints_specialLinear_empty,
    RingHom.ext_int ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℝ)]
  exact Matrix.SpecialLinearGroup.isLattice_range_map_intCast Measure.haar

end TauCeti.AdelicPoints
