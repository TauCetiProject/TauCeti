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

/-- The integral points of the standard model of `SLₙ` have image `SLₙ(ℤ)` in `SLₙ(ℝ)`. -/
private theorem map_map_globalPoints_specialLinear (n : ℕ) :
    (((SIntegerModel.specialLinear ℚ n (∅ : Set (HeightOneSpectrum ℤ))).globalPoints ∅
      subset_rfl).map (rationalToReal ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n))).map
        (SpecialLinear.pointsContinuousMulEquiv ℚ ℝ n : _ →* Matrix.SpecialLinearGroup (Fin n) ℝ) =
      (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)).range := by
  have h : (SpecialLinear.pointsContinuousMulEquiv ℚ ℝ n :
        _ →* Matrix.SpecialLinearGroup (Fin n) ℝ).comp
          (rationalToReal ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n)) =
      (Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ)).comp
        (SpecialLinear.pointsMulEquiv (A := ℚ) ℚ n : _ →* Matrix.SpecialLinearGroup (Fin n) ℚ) :=
    MonoidHom.ext fun g ↦ (SpecialLinear.pointsContinuousMulEquiv_apply n _).trans
      (pointsMulEquiv_rationalToReal ℚ n g)
  rw [Subgroup.map_map, h, ← Subgroup.map_map, SIntegerModel.map_globalPoints_specialLinear_empty,
    ← MonoidHom.range_comp, Matrix.SpecialLinearGroup.map_comp_map,
    RingHom.ext_int (RingHom.comp _ _)]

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
  rw [(hcomm.map (rationalToReal ℚ (SpecialLinear.coordinateHopfAlgebra ℚ n))).isLattice_iff,
    ← (SpecialLinear.pointsContinuousMulEquiv ℚ ℝ n).isLattice_map_iff (ν := Measure.haar),
    map_map_globalPoints_specialLinear]
  exact Matrix.SpecialLinearGroup.isLattice_range_map_intCast Measure.haar

end TauCeti.AdelicPoints
