/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.ClosedOrbit
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.Examples.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Examples of real reductive linear groups

* The group `GL(V)` is a real reductive linear group. Its only minimal vector is `0`, and the orbit
  of `v` is closed only for `v = 0`.
* The special orthogonal group `SO(V)` is a real reductive linear group. Its symmetric part is
  `0`, every vector is minimal, and every orbit is closed.
* The upper unitriangular subgroup of `GL₂(ℝ)`, acting on the Euclidean plane, is closed but is not
  a real reductive linear group.
-/

public section

open Set

namespace TauCeti.Examples.KempfNess

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V]

/-- `GL(V)` is a real reductive linear group. -/
theorem isRealReductiveLinearGroup_top :
    (⊤ : Subgroup (V →L[ℝ] V)ˣ).IsRealReductiveLinearGroup := by
  rw [Subgroup.isRealReductiveLinearGroup_iff_isSelfAdjointLinearGroup (stdOrthonormalBasis ℝ V),
    Subgroup.toMatrixOrthonormal_top]
  exact Subgroup.isSelfAdjointLinearGroup_top _

/-- The orbit of `v` under `GL(V)` is closed only for `v = 0`. -/
theorem isClosed_orbit_top_iff (v : V) :
    IsClosed (MulAction.orbit (⊤ : Subgroup (V →L[ℝ] V)ˣ) v) ↔ v = 0 := by
  rw [isRealReductiveLinearGroup_top.isClosed_orbit_iff, Subgroup.minimalVectors_top,
    inter_singleton_nonempty]
  constructor
  · rintro ⟨g, hg⟩
    exact (smul_eq_zero_iff_eq g).1 hg
  · rintro rfl
    exact MulAction.mem_orbit_self 0

/-- The special orthogonal group `SO(V)`, as a subgroup of `GL(V)`. -/
noncomputable def specialOrthogonal (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] : Subgroup (V →L[ℝ] V)ˣ :=
  (specialOrthogonalGroup V).map Unitary.toUnits

omit [FiniteDimensional ℝ V] in
/-- The elements of `SO(V)` are the isometries of determinant `1`. -/
theorem mem_specialOrthogonal {g : (V →L[ℝ] V)ˣ} :
    g ∈ specialOrthogonal V ↔
      (∀ v, ‖(g : V →L[ℝ] V) v‖ = ‖v‖) ∧ (g : V →L[ℝ] V).det = 1 := by
  rw [← ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq, mem_unitarySubgroup_iff,
    mem_unitary_units_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, mem_specialOrthogonalGroup_iff.1 hu⟩
  · rintro ⟨hg, hd⟩
    exact ⟨⟨g, hg⟩, mem_specialOrthogonalGroup_iff.2 hd, Units.ext rfl⟩

omit [FiniteDimensional ℝ V] in
/-- The special orthogonal group is a real reductive linear group. -/
theorem isRealReductiveLinearGroup_specialOrthogonal :
    (specialOrthogonal V).IsRealReductiveLinearGroup := by
  refine Subgroup.isRealReductiveLinearGroup_of_forall_norm_apply_eq ?_ fun _ hg ↦
    (mem_specialOrthogonal.1 hg).1
  have h : (specialOrthogonal V : Set (V →L[ℝ] V)ˣ) =
      (unitarySubgroup (V →L[ℝ] V)ˣ : Set (V →L[ℝ] V)ˣ) ∩
        {g : (V →L[ℝ] V)ˣ | (g : V →L[ℝ] V).det = 1} := by
    ext g
    rw [SetLike.mem_coe, mem_specialOrthogonal,
      ← ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq]
    exact Iff.rfl
  rw [h]
  exact (isClosed_unitarySubgroup_units (V →L[ℝ] V)).inter
    (isClosed_eq (ContinuousLinearMap.continuous_det.comp Units.continuous_val) continuous_const)

omit [FiniteDimensional ℝ V] in
/-- The symmetric part of the special orthogonal group is `0`. -/
theorem symmetricPart_specialOrthogonal : (specialOrthogonal V).symmetricPart = {0} :=
  Subgroup.symmetricPart_eq_zero_of_forall_norm_apply_eq fun _ hg ↦ (mem_specialOrthogonal.1 hg).1

omit [FiniteDimensional ℝ V] in
/-- Every vector is minimal for the special orthogonal group. -/
theorem minimalVectors_specialOrthogonal : (specialOrthogonal V).minimalVectors = univ :=
  Subgroup.minimalVectors_eq_univ_iff.2 symmetricPart_specialOrthogonal

/-- Every orbit of the special orthogonal group is closed. -/
theorem isClosed_orbit_specialOrthogonal (v : V) :
    IsClosed (MulAction.orbit (specialOrthogonal V) v) :=
  isRealReductiveLinearGroup_specialOrthogonal.isClosed_orbit_of_mem_minimalVectors
    (by rw [minimalVectors_specialOrthogonal]; exact mem_univ v)

/-- The upper unitriangular subgroup of `GL₂(ℝ)`, acting on the Euclidean plane. -/
noncomputable def upperUnitriangular :
    Subgroup (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ :=
  (upperUnitriangularGroup (Fin 2) ℝ).comap
    (ContinuousLinearMap.unitsToMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) :
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ →* GL (Fin 2) ℝ)

/-- The matrix group of `upperUnitriangular` in the standard basis. -/
theorem toMatrixOrthonormal_upperUnitriangular :
    upperUnitriangular.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) =
      upperUnitriangularGroup (Fin 2) ℝ := by
  rw [Subgroup.toMatrixOrthonormal_def]
  exact Subgroup.map_comap_eq_self_of_surjective
    (f := (ContinuousLinearMap.unitsToMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ) :
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ →* GL (Fin 2) ℝ))
    (ContinuousLinearMap.unitsToMatrixOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)).surjective _

/-- The upper unitriangular group is closed but is not a real reductive linear group. -/
theorem isClosed_and_not_isRealReductiveLinearGroup_upperUnitriangular :
    IsClosed (upperUnitriangular :
      Set (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) ∧
      ¬ upperUnitriangular.IsRealReductiveLinearGroup := by
  rw [Subgroup.isRealReductiveLinearGroup_iff_isSelfAdjointLinearGroup
      (EuclideanSpace.basisFun (Fin 2) ℝ),
    ← Subgroup.isClosed_toMatrixOrthonormal_iff (EuclideanSpace.basisFun (Fin 2) ℝ),
    toMatrixOrthonormal_upperUnitriangular]
  exact ⟨SelfAdjointLinearGroup.isClosed_and_finite_connectedComponents_upperUnitriangularGroup.1,
    SelfAdjointLinearGroup.not_isSelfAdjointLinearGroup_upperUnitriangularGroup⟩

end TauCeti.Examples.KempfNess
