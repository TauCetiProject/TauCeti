/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal.Real
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.LieAlgebra
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitsRange

/-!
# The Lie map of the real Spin projection

The compact real Spin group and its special-orthogonal target are realized as closed subgroups of
the units of a Clifford algebra and a matrix algebra. This file equips the Spin range carrier
with the Lie-group structure supplied by the closed-subgroup theorem and applies the Lie functor
to the existing continuous projection onto the special-orthogonal range carrier (whose real
Lie-group structure and skew-symmetric matrix coordinates live in
`TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal.Real`).

On the Spin side, the canonical units coordinates identify the subgroup Lie algebra with the
quadratic Clifford elements. Transporting the differential of the projection through these
coordinates and `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo` produces a Lie
homomorphism from quadratic Clifford elements to skew-symmetric matrices.

## Main definitions

* `TauCeti.CliffordAlgebra.realCliffordSpinEmbeddedLieSubgroupData` selects the closed-subgroup Lie
  structure on the compact real Spin range.
* `TauCeti.CliffordAlgebra.realCliffordSpinLieEquivQuadratic` identifies the source Lie algebra
  with the quadratic Lie subalgebra.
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
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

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

/-- The charted-space structure on the closed real Spin carrier selected by Cartan's theorem. -/
noncomputable instance realCliffordSpinUnitsRangeChartedSpace (n : ℕ) :
    ChartedSpace (SpinLieModel(n)) (SpinUnitsRange(n)) :=
  (realCliffordSpinEmbeddedLieSubgroupData n).chartedSpace

/-- The Lie-group structure on the closed real Spin carrier selected by Cartan's theorem. -/
noncomputable instance realCliffordSpinUnitsRangeLieGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, SpinLieModel(n)) ∞ (SpinUnitsRange(n)) :=
  (realCliffordSpinEmbeddedLieSubgroupData n).lieGroup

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
