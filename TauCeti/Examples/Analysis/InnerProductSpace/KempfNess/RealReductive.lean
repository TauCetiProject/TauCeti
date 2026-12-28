/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.ClosedOrbit
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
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
* The group `ℝ_{>0}` of positive dilations of the line `ℝ` is a real reductive linear group. Its
  symmetric part is the whole of `ℝ →L[ℝ] ℝ`, its only minimal vector is `0`, and the orbit of `v`
  is closed only for `v = 0`; `exp (-t) v` tends to `0` as `t → ∞`.
-/

public section

open Set NormedSpace Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal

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

/-! ### Positive dilations of the line -/

private theorem apply_eq_mul_apply_one (g : ℝ →L[ℝ] ℝ) (x : ℝ) : g x = x * g 1 := by
  simpa using g.map_smul x 1

/-- The group `ℝ_{>0}` of the dilations `x ↦ c * x`, `0 < c`, of the line. -/
noncomputable def positiveDilations : Subgroup (ℝ →L[ℝ] ℝ)ˣ where
  carrier := {g | 0 < (g : ℝ →L[ℝ] ℝ) 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rw [mem_ofPred_eq, Units.val_mul, mul_apply_eq_comp, apply_eq_mul_apply_one]
    exact mul_pos hh hg
  inv_mem' {g} hg := by
    have h : ((g⁻¹ : (ℝ →L[ℝ] ℝ)ˣ) : ℝ →L[ℝ] ℝ) 1 * (g : ℝ →L[ℝ] ℝ) 1 = 1 := by
      rw [← apply_eq_mul_apply_one, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    exact (pos_iff_pos_of_mul_pos (h ▸ one_pos)).2 hg

theorem mem_positiveDilations {g : (ℝ →L[ℝ] ℝ)ˣ} :
    g ∈ positiveDilations ↔ 0 < (g : ℝ →L[ℝ] ℝ) 1 :=
  Iff.rfl

/-- The symmetric part of the group of positive dilations consists of all endomorphisms of the
line. -/
theorem symmetricPart_positiveDilations : positiveDilations.symmetricPart = univ := by
  refine eq_univ_of_forall fun A ↦ Subgroup.mem_symmetricPart_iff.2 ⟨fun x y ↦ ?_, fun t ↦
    ⟨expUnit (t • A), ?_, expUnit_coe _⟩⟩
  · simp only [ContinuousLinearMap.coe_coe, apply_eq_mul_apply_one A x,
      apply_eq_mul_apply_one A y, Real.inner_apply]
    ring
  · have h : (t • A) (1 : ℝ) = (t * A 1) • (1 : ℝ) := by simp
    rw [mem_positiveDilations, expUnit_coe, (t • A).exp_apply_of_apply_eq_smul h,
      ← Real.exp_eq_exp_ℝ, smul_eq_mul, mul_one]
    exact Real.exp_pos _

/-- The group of positive dilations of the line is a real reductive linear group. -/
theorem isRealReductiveLinearGroup_positiveDilations :
    positiveDilations.IsRealReductiveLinearGroup := by
  constructor
  · have h : (positiveDilations : Set (ℝ →L[ℝ] ℝ)ˣ) =
        {g : (ℝ →L[ℝ] ℝ)ˣ | 0 ≤ (g : ℝ →L[ℝ] ℝ) 1} := by
      refine Set.ext fun g ↦ ⟨fun hg ↦ (mem_positiveDilations.1 hg).le, fun hg ↦
        mem_positiveDilations.2 (lt_of_le_of_ne' hg fun h0 ↦ ?_)⟩
      have h1 := congr($(Units.inv_mul g) (1 : ℝ))
      rw [mul_apply_eq_comp, h0, map_zero, one_apply_eq_self] at h1
      exact zero_ne_one h1
    rw [h]
    exact isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp Units.continuous_val)
  · refine Subgroup.hasPolarDecomposition_iff.2 fun g hg ↦ ⟨1, one_mem _, fun v ↦ by simp,
      Real.log ((g : ℝ →L[ℝ] ℝ) 1) • 1, symmetricPart_positiveDilations ▸ mem_univ _,
      ContinuousLinearMap.ext_ring ?_⟩
    have h : (Real.log ((g : ℝ →L[ℝ] ℝ) 1) • (1 : ℝ →L[ℝ] ℝ)) (1 : ℝ) =
        Real.log ((g : ℝ →L[ℝ] ℝ) 1) • (1 : ℝ) := by simp
    rw [Units.val_one, one_mul, ContinuousLinearMap.exp_apply_of_apply_eq_smul _ h,
      ← Real.exp_eq_exp_ℝ, Real.exp_log (mem_positiveDilations.1 hg), smul_eq_mul, mul_one]

/-- The only minimal vector for the group of positive dilations of the line is `0`. -/
theorem minimalVectors_positiveDilations : positiveDilations.minimalVectors = {0} := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (singleton_subset_iff.2 Subgroup.zero_mem_minimalVectors)
  have h := Subgroup.mem_minimalVectors.1 hv 1 (symmetricPart_positiveDilations ▸ mem_univ _)
  rwa [one_apply_eq_self, inner_self_eq_zero] at h

/-- The orbit of `v` under the group of positive dilations of the line is closed only for `v = 0`:
the other orbits are open half-lines. -/
theorem isClosed_orbit_positiveDilations_iff (v : ℝ) :
    IsClosed (MulAction.orbit positiveDilations v) ↔ v = 0 := by
  rw [isRealReductiveLinearGroup_positiveDilations.isClosed_orbit_iff,
    minimalVectors_positiveDilations, inter_singleton_nonempty]
  constructor
  · rintro ⟨g, hg⟩
    exact (smul_eq_zero_iff_eq g).1 hg
  · rintro rfl
    exact MulAction.mem_orbit_self 0

/-- The one-parameter subgroup `t ↦ exp (-t)` of dilations carries every `v` to the closed orbit
`{0}`. -/
theorem tendsto_exp_smul_neg_one_apply (v : ℝ) :
    Tendsto (fun t : ℝ ↦ exp (t • (-1 : ℝ →L[ℝ] ℝ)) v) atTop (𝓝 0) := by
  have h (t : ℝ) : Real.exp (-t) * v = exp (t • (-1 : ℝ →L[ℝ] ℝ)) v := by
    have ht : (t • (-1 : ℝ →L[ℝ] ℝ)) v = (-t) • v := by simp
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ ht, ← Real.exp_eq_exp_ℝ, smul_eq_mul]
  simpa only [zero_mul, h] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const v

end TauCeti.Examples.KempfNess

