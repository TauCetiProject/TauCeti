/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.LocalDiffeomorph
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Manifold

/-!
# The Lie algebra of compact Spin is `so(n)`

The native compact Spin group `Spin(n)`, with the Lie-group structure pulled back from its
embedded range in the Clifford units (`TauCeti.CliffordAlgebra.instLieGroupRealSpin`), has Lie
algebra `so(n)`, the real skew-symmetric `n × n` matrices
(`TauCeti.CliffordAlgebra.realSpinLieEquivSo`). The equivalence is the differential of the
projection `Spin(n) → SO(n)`, read in skew-matrix coordinates: it factors through
`TauCeti.CliffordAlgebra.realSpinToSpecialOrthogonalLieEquiv` followed by
`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo`, and as a whole is the
composite of

* `TauCeti.CliffordAlgebra.realSpinLieEquivUnitsRange`, the `ContinuousMulEquiv.lieEquiv` of the
  topological isomorphism `TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange` of
  `Spin(n)` with its range in the Clifford units (whose smooth homomorphism
  `TauCeti.CliffordAlgebra.realSpinContMDiffMonoidMorphismUnitsRange` comes from automatic
  smoothness);
* the differential of the projection of that range onto the range of `SO(n)` in the matrix
  units, bijective by `TauCeti.CliffordAlgebra.realCliffordSpinToSpecialOrthogonalRangeLieEquiv`
  (which together with the first step forms
  `TauCeti.CliffordAlgebra.realSpinToSpecialOrthogonalLieEquiv`);
* the skew-matrix coordinates of the Lie algebra of that range,
  `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo`.

Since `Spin(3)` is simply connected, Lie-algebra homomorphisms out of `so(3)` integrate along
this equivalence to smooth homomorphisms out of `Spin(3)`.

## Main definitions

* `TauCeti.CliffordAlgebra.realSpinContMDiffMonoidMorphismUnitsRange`: the isomorphism of compact
  `Spin(n)` with its range in the Clifford units, as a smooth homomorphism.
* `TauCeti.CliffordAlgebra.realSpinToSpecialOrthogonalLieEquiv`: the Lie-algebra isomorphism
  `Lie(Spin(n)) ≃ₗ⁅ℝ⁆ Lie(SO(n))` from native compact `Spin(n)` to the closed `SO(n)`
  matrix-units carrier.
* `TauCeti.CliffordAlgebra.realSpinLieEquivSo`: the Lie algebra of compact `Spin(n)` is `so(n)`.

## Main results

* `TauCeti.CliffordAlgebra.lieMap_realSpinContMDiffMonoidMorphismUnitsRange`: the Lie map of
  `realSpinContMDiffMonoidMorphismUnitsRange` agrees with `realSpinLieEquivUnitsRange`.
* `TauCeti.CliffordAlgebra.realSpinLieEquivSo_apply`: it is the differential of the projection
  `Spin(n) → SO(n)`.
* `TauCeti.CliffordAlgebra.realSpinLieEquivQuadratic_eq_matrixSoEquivQuadratic_realSpinLieEquivSo`:
  compatibility of the quadratic-Clifford and skew-matrix Lie coordinates on native `Spin(n)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §2.
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace TauCeti.CliffordAlgebra

open _root_.CliffordAlgebra TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

/-- The isomorphism `TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange` of
compact `Spin(n)` with its range in the Clifford units, as a smooth homomorphism obtained from
automatic smoothness. -/
def realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, realSpinLieModel n) 𝓘(ℝ, realSpinLieModel n) ∞
      (spinGroup (realCliffordForm n 0))
      (MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))) :=
  (realCliffordSpinContinuousMulEquivUnitsRange n :
      spinGroup (realCliffordForm n 0) →ₜ*
        MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))).toContMDiffMonoidMorphism
      𝓘(ℝ, realSpinLieModel n) 𝓘(ℝ, realSpinLieModel n)

@[simp]
theorem coe_realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    ⇑(realSpinContMDiffMonoidMorphismUnitsRange n) =
      realCliffordSpinContinuousMulEquivUnitsRange n := by
  simp [realSpinContMDiffMonoidMorphismUnitsRange]

/-- The Lie map of `realSpinContMDiffMonoidMorphismUnitsRange` agrees with
`realSpinLieEquivUnitsRange`. -/
@[simp]
theorem lieMap_realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    lieMap (realSpinContMDiffMonoidMorphismUnitsRange n) X =
      realSpinLieEquivUnitsRange n X := by
  rw [realSpinLieEquivUnitsRange_apply, ContinuousMonoidHom.lieMap_def,
    realSpinContMDiffMonoidMorphismUnitsRange]

/-- The isomorphism of compact `Spin(n)` with its range in the Clifford units is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, realSpinLieModel n) 𝓘(ℝ, realSpinLieModel n) ∞
      (realSpinContMDiffMonoidMorphismUnitsRange n) := by
  convert (realSpinDiffeomorphUnitsRange n).isLocalDiffeomorph using 1
  funext s
  rw [coe_realSpinContMDiffMonoidMorphismUnitsRange, realSpinDiffeomorphUnitsRange_apply]

/-- The Lie-algebra isomorphism `Lie(Spin(n)) ≃ₗ⁅ℝ⁆ Lie(SO(n))` from native compact Spin to the
closed `SO(n)` matrix-units carrier. -/
def realSpinToSpecialOrthogonalLieEquiv (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0)) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
        (SpecialOrthogonalUnitsRange(n)) :=
  (realSpinLieEquivUnitsRange n).trans (realCliffordSpinToSpecialOrthogonalRangeLieEquiv n)

/-- Evaluation of `realSpinToSpecialOrthogonalLieEquiv`. -/
@[simp]
theorem realSpinToSpecialOrthogonalLieEquiv_apply (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    realSpinToSpecialOrthogonalLieEquiv n X =
      realCliffordSpinToSpecialOrthogonalRangeLieEquiv n (realSpinLieEquivUnitsRange n X) :=
  (rfl)

/-- **The Lie algebra of compact `Spin(n)` is `so(n)`.** The differential of the projection
`Spin(n) → SO(n)`, in skew-symmetric-matrix coordinates
(`TauCeti.CliffordAlgebra.realSpinLieEquivSo_apply`). -/
def realSpinLieEquivSo (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  (realSpinToSpecialOrthogonalLieEquiv n).trans (realCliffordSpecialOrthogonalLieEquivSo n)

/-- `TauCeti.CliffordAlgebra.realSpinLieEquivSo` is the Lie map of the projection of compact
`Spin(n)` onto the range of `SO(n)` in the matrix units, read in skew-symmetric-matrix
coordinates. -/
theorem realSpinLieEquivSo_apply (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    realSpinLieEquivSo n X = realCliffordSpecialOrthogonalLieEquivSo n
      (lieMap ((realCliffordSpinToSpecialOrthogonalSmoothRange n).comp
        (realSpinContMDiffMonoidMorphismUnitsRange n)) X) := by
  simp [realSpinLieEquivSo, lieMap_comp, realCliffordSpinToSpecialOrthogonalRangeLieMap_eq_lieMap]

/-- In quadratic Clifford coordinates on native compact `Spin(n)`, the coordinate differential
recovers `realSpinLieEquivSo`. -/
theorem realCliffordSpinToSpecialOrthogonalCoordinateLieHom_realSpinLieEquivQuadratic (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    realCliffordSpinToSpecialOrthogonalCoordinateLieHom n (realSpinLieEquivQuadratic n X) =
      realSpinLieEquivSo n X := by
  rw [realCliffordSpinToSpecialOrthogonalCoordinateLieHom_apply, realSpinLieEquivQuadratic_apply,
    LieEquiv.symm_apply_apply, realSpinLieEquivSo, LieEquiv.trans_apply,
    realSpinToSpecialOrthogonalLieEquiv_apply,
    realCliffordSpinToSpecialOrthogonalRangeLieEquiv_apply]

/-- Compatibility of the quadratic-Clifford and skew-matrix Lie coordinates on native compact
`Spin(n)`. -/
theorem realSpinLieEquivQuadratic_eq_matrixSoEquivQuadratic_realSpinLieEquivSo (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    realSpinLieEquivQuadratic n X =
      matrixSoEquivQuadratic (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0)
        (realCliffordFormZeroIsometryWeightedSumSquares n) (realSpinLieEquivSo n X) := by
  apply EquivLike.injective (matrixSoEquivQuadratic (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0) (realCliffordFormZeroIsometryWeightedSumSquares n)).symm
  rw [LieEquiv.symm_apply_apply,
    symm_matrixSoEquivQuadratic_realCliffordFormZeroIsometryWeightedSumSquares,
    realCliffordSpinToSpecialOrthogonalCoordinateLieHom_realSpinLieEquivQuadratic]

/-- Compatibility between the `SO(n)`-coordinate inverse and the quadratic-Clifford inverse on
native compact `Spin(n)`. -/
theorem realSpinToSpecialOrthogonalLieEquiv_symm_realCliffordSpecialOrthogonalLieEquivSo_symm
    (n : ℕ) (A : LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    (realSpinToSpecialOrthogonalLieEquiv n).symm
        ((realCliffordSpecialOrthogonalLieEquivSo n).symm A) =
      (realSpinLieEquivQuadratic n).symm
        (matrixSoEquivQuadratic (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0)
          (realCliffordFormZeroIsometryWeightedSumSquares n) A) := by
  apply EquivLike.injective (realSpinLieEquivSo n)
  have h :
      realSpinLieEquivSo n
          ((realSpinToSpecialOrthogonalLieEquiv n).symm
            ((realCliffordSpecialOrthogonalLieEquivSo n).symm A)) = A := by
    rw [realSpinLieEquivSo, LieEquiv.trans_apply, LieEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
  rw [h]
  apply EquivLike.injective (matrixSoEquivQuadratic (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0) (realCliffordFormZeroIsometryWeightedSumSquares n))
  rw [← realSpinLieEquivQuadratic_eq_matrixSoEquivQuadratic_realSpinLieEquivSo,
    LieEquiv.apply_symm_apply]

end TauCeti.CliffordAlgebra
