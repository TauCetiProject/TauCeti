/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Standard

/-!
# Lie algebra coordinates of positive-definite real special orthogonal carriers

For the positive-definite real Clifford form `realCliffordFormZero n` on `Fin n → ℝ`, the polar
Gram matrix is `2 • 1`, so its skew-adjoint matrix Lie subalgebra coincides with
`LieAlgebra.Orthogonal.so (Fin n) ℝ`. Specializing the general `SO(Q)` Lie-algebra coordinates
from `TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal.Basic` gives the real Lie equivalence
`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo` from the closed `SO(Q)` range
carrier in `(Matrix (Fin n) (Fin n) ℝ)ˣ` to `LieAlgebra.Orthogonal.so (Fin n) ℝ`, without
importing the Spin group.

## Main definitions and results

* `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_realCliffordForm_lieSubalgebra_iff_mem_so`:
  identifies the closed-subgroup Lie algebra of the `realCliffordFormZero n` special-orthogonal
  carrier with `LieAlgebra.Orthogonal.so (Fin n) ℝ`.
* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo`: the Lie algebra of the
  positive-definite real special-orthogonal carrier in skew-symmetric matrix coordinates.
* `TauCeti.CliffordAlgebra.coe_realCliffordSpecialOrthogonalLieEquivSo_apply` and
  `unitsLieAlgebraLieEquiv_lieMapSubtypeVal_eq_coe_realCliffordSpecialOrthogonalLieEquivSo`:
  ambient matrix coordinate formulas for the differential of the subgroup inclusion.
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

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

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero n))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
    (SpecialOrthogonalUnitsRange(n)))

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

/-- The Lie algebra of the positive-definite real special-orthogonal carrier, in
skew-symmetric-matrix coordinates. -/
noncomputable def realCliffordSpecialOrthogonalLieEquivSo (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
        (SpecialOrthogonalUnitsRange(n)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  (TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData (realCliffordFormZero n))
    |>.lieEquivLieSubalgebraOfSubgroup.trans (specialOrthogonalAmbientCoordinateLieEquiv n)

/-- In ambient matrix coordinates, the target Lie equivalence is the units Lie equivalence
applied after differentiating the subgroup inclusion. -/
theorem coe_realCliffordSpecialOrthogonalLieEquivSo_apply
    (n : ℕ) (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (SpecialOrthogonalUnitsRange(n))) :
    ((realCliffordSpecialOrthogonalLieEquivSo n X :
        LieAlgebra.Orthogonal.so (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData
          (realCliffordFormZero n)).lieMapSubtypeVal X) := by
  have h := congrArg
    (fun Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)
      (Matrix (Fin n) (Fin n) ℝ)ˣ ↦ TauCeti.Lie.unitsLieAlgebraLieEquiv Y)
    ((TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData (realCliffordFormZero n))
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
        ((TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData
          (realCliffordFormZero n)).lieMapSubtypeVal X) =
      ((realCliffordSpecialOrthogonalLieEquivSo n X :
          LieAlgebra.Orthogonal.so (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
  (coe_realCliffordSpecialOrthogonalLieEquivSo_apply n X).symm

end TauCeti.CliffordAlgebra
