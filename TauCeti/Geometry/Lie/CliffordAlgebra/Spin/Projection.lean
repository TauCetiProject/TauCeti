/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.ContinuousFunctor
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.LieAlgebra
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitsRange
import TauCeti.LinearAlgebra.QuadraticForm.Standard

/-!
# The Lie map of the real Spin projection

The compact real Spin group and its special-orthogonal target are realized as closed subgroups of
the units of a Clifford algebra and a matrix algebra. This file equips those two range carriers
with the Lie-group structures supplied by the closed-subgroup theorem and applies the Lie functor
to the existing continuous projection between them.

The abstract Lie algebras of the two carriers are then put in concrete coordinates. On the Spin
side, the canonical units coordinates identify the subgroup Lie algebra with the quadratic
Clifford elements. On the special-orthogonal side, they identify it with the skew-symmetric
matrices. Transporting the differential of the projection through these equivalences produces a
Lie homomorphism from quadratic Clifford elements to skew-symmetric matrices.

## Main definitions

* `TauCeti.Lie.forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_realCliffordForm_iff_mem_so`
  and `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so`
  specialize the `SO(Q)` Lie algebra characterizations to `realCliffordForm n 0` and
  `LieAlgebra.Orthogonal.so (Fin n) ℝ`.
* `TauCeti.CliffordAlgebra.realCliffordSpinEmbeddedLieSubgroupData` and
  `realCliffordSpecialOrthogonalEmbeddedLieSubgroupData` select the closed-subgroup Lie structures.
* `TauCeti.CliffordAlgebra.realCliffordSpinLieEquivQuadratic` identifies the source Lie algebra
  with the quadratic Lie subalgebra.
* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo` identifies the target Lie
  algebra with real skew-symmetric matrices.
* `TauCeti.CliffordAlgebra.realCliffordSpinToSpecialOrthogonalSmoothRange` is the smooth carrier
  projection.
* `TauCeti.CliffordAlgebra.realCliffordSpinToSpecialOrthogonalCoordinateLieHom` is its
  differential in quadratic-Clifford and skew-matrix coordinates.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, Section 2.
* A. Kirillov Jr., *An Introduction to Lie Groups and Lie Algebras* (2008), Chapter 3.
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem skewAdjointMatricesLieSubalgebra_toMatrix'_polarBilin_realCliffordForm (n : ℕ) :
    skewAdjointMatricesLieSubalgebra
        (LinearMap.BilinForm.toMatrix' (realCliffordFormZero n).polarBilin) =
      LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  have hgram : LinearMap.BilinForm.toMatrix' (realCliffordFormZero n).polarBilin =
        unitOfInvertible (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp only [realCliffordFormZero]
    rw [realCliffordForm_zero_eq_weightedSumSquares_one,
      TauCeti.QuadraticForm.polarBilin_weightedSumSquares_one, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, Units.smul_def, val_unitOfInvertible, Nat.cast_ofNat]
    exact congrArg ((2 : ℝ) • ·) (LinearMap.toMatrix'_toLinearMap₂' (1 : Matrix (Fin n) (Fin n) ℝ))
  ext A
  rw [hgram, LieAlgebra.Orthogonal.so]
  exact mem_skewAdjointMatricesLieSubalgebra_unit_smul (unitOfInvertible (2 : ℝ)) 1 A

/-- In the canonical matrix coordinates of the general linear Lie algebra, an element generates a
one-parameter subgroup in the range of the positive-definite `realCliffordForm n 0`
special-orthogonal carrier exactly when it is skew-symmetric. -/
-- Normalize the whole exponential-line predicate before range membership expands.
@[simp↓]
theorem forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_realCliffordForm_iff_mem_so
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv
        (R := Matrix (Fin n) (Fin n) ℝ)).symm (t • A)) ∈
      MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
        (realCliffordFormZero n))) ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  rw [← skewAdjointMatricesLieSubalgebra_toMatrix'_polarBilin_realCliffordForm n]
  exact forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_iff
    (realCliffordFormZero n) (nondegenerate_realCliffordForm n 0) A

/-- A matrix belongs to the real orthogonal Lie algebra exactly when its inverse image under the
canonical units Lie equivalence belongs to the Lie subalgebra of the positive-definite
`realCliffordForm n 0` special-orthogonal carrier. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup
          (MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
            (realCliffordFormZero n)) :
              Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  rw [← skewAdjointMatricesLieSubalgebra_toMatrix'_polarBilin_realCliffordForm n]
  exact unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_specialOrthogonal_iff
    (realCliffordFormZero n) (nondegenerate_realCliffordForm n 0) A

end TauCeti.Lie

namespace TauCeti.CliffordAlgebra

open _root_.CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpinUnitsRange(" n ")" =>
  MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero n))

local notation "SpinLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))) (SpinUnitsRange(n)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
    (SpecialOrthogonalUnitsRange(n)))

/-- The closed-subgroup Lie structure on the range of the compact real Spin group in the
Clifford units. Its model is the ambient one-parameter-subgroup Lie algebra of that range. -/
noncomputable def realCliffordSpinEmbeddedLieSubgroupData (n : ℕ) :
    TauCeti.Lie.EmbeddedLieSubgroupData
      𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))
      (SpinUnitsRange(n)) (SpinLieModel(n)) :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (by
    simpa only [MonoidHom.coe_range] using
      isClosed_range_spinGroup_toUnits (realCliffordForm n 0)
        (nondegenerate_realCliffordForm n 0))

/-- The closed-subgroup Lie structure on the range of the positive-definite real special
orthogonal group in the matrix units. Its model is the ambient one-parameter-subgroup Lie algebra
of that range. -/
noncomputable def realCliffordSpecialOrthogonalEmbeddedLieSubgroupData (n : ℕ) :
    TauCeti.Lie.EmbeddedLieSubgroupData
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (SpecialOrthogonalUnitsRange(n)) (SpecialOrthogonalLieModel(n)) :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (by
    rw [MonoidHom.coe_range]
    exact (realCliffordFormZero n).isClosed_range_specialOrthogonalToGeneralLinear)

private noncomputable def spinAmbientCoordinateLieEquiv (n : ℕ) :
    TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))) (SpinUnitsRange(n)) ≃ₗ⁅ℝ⁆
      quadraticLieSubalgebra (realCliffordForm n 0) := by
  apply LieEquiv.ofSubalgebras _ _
    (TauCeti.Lie.unitsLieAlgebraLieEquiv
      (R := CliffordAlgebra (realCliffordForm n 0)))
  ext x
  simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
  exact
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_quadraticLieSubalgebra
      n 0 x

private theorem coe_spinAmbientCoordinateLieEquiv_apply
    (n : ℕ) (x : TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))) (SpinUnitsRange(n))) :
    ((spinAmbientCoordinateLieEquiv n x : quadraticLieSubalgebra (realCliffordForm n 0)) :
      CliffordAlgebra (realCliffordForm n 0)) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv x := by
  unfold spinAmbientCoordinateLieEquiv
  rfl

private noncomputable def specialOrthogonalAmbientCoordinateLieEquiv (n : ℕ) :
    TauCeti.Lie.lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  apply LieEquiv.ofSubalgebras _ _
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ))
  ext x
  simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
  exact
    TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so n x

private theorem coe_specialOrthogonalAmbientCoordinateLieEquiv_apply
    (n : ℕ) (x : TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n))) :
    ((specialOrthogonalAmbientCoordinateLieEquiv n x :
        LieAlgebra.Orthogonal.so (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv x := by
  unfold specialOrthogonalAmbientCoordinateLieEquiv
  rfl

/-- The charted-space structure on the closed real Spin carrier selected by Cartan's theorem. -/
noncomputable instance realCliffordSpinUnitsRangeChartedSpace (n : ℕ) :
    ChartedSpace (SpinLieModel(n)) (SpinUnitsRange(n)) :=
  (realCliffordSpinEmbeddedLieSubgroupData n).chartedSpace

/-- The Lie-group structure on the closed real Spin carrier selected by Cartan's theorem. -/
noncomputable instance realCliffordSpinUnitsRangeLieGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, SpinLieModel(n)) ∞ (SpinUnitsRange(n)) :=
  (realCliffordSpinEmbeddedLieSubgroupData n).lieGroup

/-- The charted-space structure on the closed real special-orthogonal carrier selected by
Cartan's theorem. -/
noncomputable instance realCliffordSpecialOrthogonalUnitsRangeChartedSpace (n : ℕ) :
    ChartedSpace (SpecialOrthogonalLieModel(n)) (SpecialOrthogonalUnitsRange(n)) :=
  (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n).chartedSpace

/-- The Lie-group structure on the closed real special-orthogonal carrier selected by Cartan's
theorem. -/
noncomputable instance realCliffordSpecialOrthogonalUnitsRangeLieGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, SpecialOrthogonalLieModel(n)) ∞ (SpecialOrthogonalUnitsRange(n)) :=
  (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n).lieGroup

/-- The Lie algebra of the compact real Spin carrier, in quadratic Clifford coordinates. -/
noncomputable def realCliffordSpinLieEquivQuadratic (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SpinLieModel(n)) (SpinUnitsRange(n)) ≃ₗ⁅ℝ⁆
      quadraticLieSubalgebra (realCliffordForm n 0) :=
  (realCliffordSpinEmbeddedLieSubgroupData n).lieEquivLieSubalgebraOfSubgroup.trans
    (spinAmbientCoordinateLieEquiv n)

/-- In ambient Clifford coordinates, the source Lie equivalence is the units Lie equivalence
applied after differentiating the subgroup inclusion. -/
theorem coe_realCliffordSpinLieEquivQuadratic_apply
    (n : ℕ) (X : LeftInvariantDerivation 𝓘(ℝ, SpinLieModel(n)) (SpinUnitsRange(n))) :
    ((realCliffordSpinLieEquivQuadratic n X :
        quadraticLieSubalgebra (realCliffordForm n 0)) :
      CliffordAlgebra (realCliffordForm n 0)) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((realCliffordSpinEmbeddedLieSubgroupData n).lieMapSubtypeVal X) := by
  have h := congrArg
    (fun Y : LeftInvariantDerivation
      𝓘(ℝ, CliffordAlgebra (realCliffordForm n 0))
      (CliffordAlgebra (realCliffordForm n 0))ˣ ↦
        TauCeti.Lie.unitsLieAlgebraLieEquiv Y)
    ((realCliffordSpinEmbeddedLieSubgroupData n)
      |>.lieEquivLieSubalgebraOfSubgroup_apply X)
  simp only [realCliffordSpinLieEquivQuadratic, LieEquiv.trans_apply,
    coe_spinAmbientCoordinateLieEquiv_apply]
  exact h

/-- The units coordinates of the differentiated Spin-carrier inclusion normalize to the concrete
quadratic coordinates. -/
@[simp↓ high]
theorem unitsLieAlgebraLieEquiv_lieMapSubtypeVal_eq_coe_realCliffordSpinLieEquivQuadratic
    (n : ℕ) (X : LeftInvariantDerivation 𝓘(ℝ, SpinLieModel(n)) (SpinUnitsRange(n))) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((realCliffordSpinEmbeddedLieSubgroupData n).lieMapSubtypeVal X) =
      ((realCliffordSpinLieEquivQuadratic n X :
          quadraticLieSubalgebra (realCliffordForm n 0)) :
        CliffordAlgebra (realCliffordForm n 0)) :=
  (coe_realCliffordSpinLieEquivQuadratic_apply n X).symm

/-- The Lie algebra of the positive-definite real special-orthogonal carrier, in
skew-symmetric-matrix coordinates. -/
noncomputable def realCliffordSpecialOrthogonalLieEquivSo (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
        (SpecialOrthogonalUnitsRange(n)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n)
    |>.lieEquivLieSubalgebraOfSubgroup.trans (specialOrthogonalAmbientCoordinateLieEquiv n)

/-- In ambient matrix coordinates, the target Lie equivalence is the units Lie equivalence
applied after differentiating the subgroup inclusion. -/
theorem coe_realCliffordSpecialOrthogonalLieEquivSo_apply
    (n : ℕ) (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n))) :
    ((realCliffordSpecialOrthogonalLieEquivSo n X :
        LieAlgebra.Orthogonal.so (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n).lieMapSubtypeVal X) := by
  have h := congrArg
    (fun Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ)ˣ ↦ TauCeti.Lie.unitsLieAlgebraLieEquiv Y)
    ((realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n)
      |>.lieEquivLieSubalgebraOfSubgroup_apply X)
  simp only [realCliffordSpecialOrthogonalLieEquivSo, LieEquiv.trans_apply,
    coe_specialOrthogonalAmbientCoordinateLieEquiv_apply]
  exact h

/-- The units coordinates of the differentiated special-orthogonal-carrier inclusion normalize to
the concrete skew-matrix coordinates. -/
@[simp↓ high]
theorem
    unitsLieAlgebraLieEquiv_lieMapSubtypeVal_eq_coe_realCliffordSpecialOrthogonalLieEquivSo
    (n : ℕ) (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n))) :
    TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((realCliffordSpecialOrthogonalEmbeddedLieSubgroupData n).lieMapSubtypeVal X) =
      ((realCliffordSpecialOrthogonalLieEquivSo n X :
          LieAlgebra.Orthogonal.so (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  (coe_realCliffordSpecialOrthogonalLieEquivSo_apply n X).symm

/-- The continuous projection between the closed real Spin and special-orthogonal carriers,
regarded as a smooth homomorphism by automatic smoothness. -/
noncomputable def realCliffordSpinToSpecialOrthogonalSmoothRange (n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, SpinLieModel(n))
      𝓘(ℝ, SpecialOrthogonalLieModel(n)) ∞
      (SpinUnitsRange(n)) (SpecialOrthogonalUnitsRange(n)) :=
  -- `realCliffordFormZero n` is indexed by `Fin n` while `SpinUnitsRange(n)` uses
  -- `realCliffordForm n 0` on `Fin (n + 0)`; the `show` aligns the source carrier before upgrade.
  ContinuousMonoidHom.toContMDiffMonoidMorphism
    𝓘(ℝ, SpinLieModel(n)) 𝓘(ℝ, SpecialOrthogonalLieModel(n))
    (show SpinUnitsRange(n) →ₜ* SpecialOrthogonalUnitsRange(n) from
      spinToSpecialOrthogonalUnitsRange (realCliffordFormZero n))

/-- The smooth carrier projection has the same underlying map as the continuous projection. -/
@[simp]
theorem realCliffordSpinToSpecialOrthogonalSmoothRange_apply (n : ℕ) (x : SpinUnitsRange(n)) :
    realCliffordSpinToSpecialOrthogonalSmoothRange n x =
      spinToSpecialOrthogonalUnitsRange (realCliffordFormZero n) x :=
  congrFun (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism
    (I := 𝓘(ℝ, SpinLieModel(n))) (I' := 𝓘(ℝ, SpecialOrthogonalLieModel(n))) _) x

/-- The differential of the compact real Spin projection in quadratic-Clifford source
coordinates and skew-symmetric-matrix target coordinates. -/
noncomputable def realCliffordSpinToSpecialOrthogonalCoordinateLieHom (n : ℕ) :
    quadraticLieSubalgebra (realCliffordForm n 0) →ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  (realCliffordSpecialOrthogonalLieEquivSo n).toLieHom.comp
    ((lieMap (realCliffordSpinToSpecialOrthogonalSmoothRange n)).comp
      (realCliffordSpinLieEquivQuadratic n).symm.toLieHom)

/-- The coordinate Lie map is the abstract differential conjugated by the source and target
coordinate equivalences. -/
@[simp]
theorem realCliffordSpinToSpecialOrthogonalCoordinateLieHom_apply (n : ℕ)
    (x : quadraticLieSubalgebra (realCliffordForm n 0)) :
    realCliffordSpinToSpecialOrthogonalCoordinateLieHom n x =
      realCliffordSpecialOrthogonalLieEquivSo n
        (lieMap (realCliffordSpinToSpecialOrthogonalSmoothRange n)
          ((realCliffordSpinLieEquivQuadratic n).symm x)) := by
  simp only [realCliffordSpinToSpecialOrthogonalCoordinateLieHom, LieHom.comp_apply,
    LieEquiv.coe_toLieHom]

end TauCeti.CliffordAlgebra
