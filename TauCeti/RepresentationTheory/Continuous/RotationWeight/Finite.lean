/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
public import TauCeti.RepresentationTheory.Continuous.RotationWeight.Basic
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal.FinTwo
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Vectors of representations of `SL(2, ℝ)` that are finite under the rotations

Let `π` be a strongly continuous complex representation of `SL(2, ℝ)` on a Hausdorff topological
vector space. The vectors whose orbit under the rotations
`k_θ = rotation θ = !![cos θ, sin θ; -sin θ, cos θ]` spans a finite-dimensional space are the finite
sums of weight vectors (`ContRepresentation.gFiniteSubmodule_restrict_rotationHom`). Indeed the
rotations act on such a span through the circle group, as a sum of characters `z ↦ z ^ m`: the
vectors of weight `m` are those on which `z ∈ S¹` acts by `z ^ m`
(`ContRepresentation.weightSpace_restrict_circleRotationSL`).

The weight spaces are independent (`ContRepresentation.iSupIndep_rotationWeightSpace`).

For a representation of `GL(2, ℝ)`, a vector that is finite under `O(2)` is therefore a finite sum
of weight vectors of its restriction to `SL(2, ℝ)`
(`ContRepresentation.mem_iSup_rotationWeightSpace_of_isGFinite_orthogonalGroupToGL`).

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Matrix TauCeti
open Matrix.SpecialLinearGroup (mapGL rotation rotationHom rotationHom_ofAdd)
open scoped MatrixGroups

namespace ContRepresentation

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module ℂ V]

/-- The vectors of weight `m` are those on which the circle group, acting through the rotations,
acts by the character `z ↦ z ^ m`. -/
theorem weightSpace_restrict_circleRotationSL (π : ContRepresentation ℂ SL(2, ℝ) V) (m : ℤ) :
    (π.restrict circleRotationSL).toRepresentation.weightSpace
      (Circle.coeHom.comp (zpowGroupHom m)) = π.rotationWeightSpace m := by
  have h (θ : ℝ) : exp (θ * I) ^ m = exp (m * θ * I) := by
    rw [← exp_intCast_mul, mul_assoc]
  ext v
  rw [mem_rotationWeightSpace, Representation.mem_weightSpace_coeHom_comp_zpowGroupHom,
    Circle.exp_surjective.forall]
  simp [h]

/-- A vector of weight `m` is finite under the rotations: they preserve its line. -/
theorem rotationWeightSpace_le_gFiniteSubmodule (π : ContRepresentation ℂ SL(2, ℝ) V) (m : ℤ) :
    π.rotationWeightSpace m ≤ (π.restrict rotationHom).toRepresentation.gFiniteSubmodule :=
  fun v hv ↦ (Representation.mem_gFiniteSubmodule _).2 <|
    .of_forall_apply_mem (W := ℂ ∙ v) fun θ ↦ by
      have h := mem_rotationWeightSpace.1 hv θ.toAdd
      rw [← rotationHom_ofAdd, ofAdd_toAdd] at h
      exact Submodule.mem_span_singleton.2 ⟨_, h.symm⟩

/-- The weight spaces under the rotations are independent. -/
theorem iSupIndep_rotationWeightSpace (π : ContRepresentation ℂ SL(2, ℝ) V) :
    iSupIndep π.rotationWeightSpace := by
  have h (m : ℤ) : π.rotationWeightSpace m = ⨅ θ : ℝ,
      Module.End.eigenspace (π (rotation θ)).toLinearMap (exp (m * θ * I)) := by
    ext v
    simp [Submodule.mem_iInf]
  rw [funext h]
  exact (iSupIndep_iInf_eigenspace fun θ : ℝ ↦ (π (rotation θ)).toLinearMap).comp
    injective_exp_intCast_mul_mul_I

variable [ContinuousSMul ℂ V] [T2Space V]

/-- **The vectors finite under the rotations are the finite sums of weight vectors**, for a strongly
continuous representation of `SL(2, ℝ)`. -/
theorem gFiniteSubmodule_restrict_rotationHom {π : ContRepresentation ℂ SL(2, ℝ) V}
    (hπ : ∀ v, Continuous fun g ↦ π g v) :
    (π.restrict rotationHom).toRepresentation.gFiniteSubmodule = ⨆ m, π.rotationWeightSpace m := by
  refine le_antisymm (fun v hv ↦ ?_) (iSup_le π.rotationWeightSpace_le_gFiniteSubmodule)
  obtain ⟨σ, _, hv⟩ := (Representation.isGFinite_iff_exists_subrepresentation _ _).1
    ((Representation.mem_gFiniteSubmodule _).1 hv)
  -- the circle group acts on the finite-dimensional space `σ`
  let ρ : Representation ℂ Circle V := (π.restrict circleRotationSL).toRepresentation
  have hstable (z : Circle) : σ.toSubmodule ≤ σ.toSubmodule.comap (ρ z) := fun w hw ↦ by
    rw [← Circle.exp_arg z, Submodule.mem_comap, toRepresentation_apply, restrict_apply,
      circleRotationSL_exp, ← rotationHom_ofAdd]
    exact σ.apply_mem_toSubmodule _ hw
  simp only [← weightSpace_restrict_circleRotationSL]
  refine ρ.le_iSup_weightSpace_zpow_of_continuous hstable (fun f w ↦
    (LinearMap.continuous_of_finiteDimensional f).comp <| continuous_induced_rng.2 ?_) hv
  refine ((hπ w).comp continuous_circleRotationSL).congr fun z ↦ ?_
  simp only [ρ, Function.comp_apply, Representation.subrepresentation_apply,
    LinearMap.coe_restrict_apply, toRepresentation_apply, restrict_apply]

/-- **An `O(2)`-finite vector of a representation of `GL(2, ℝ)` is a finite sum of weight vectors**
for the rotations. -/
theorem mem_iSup_rotationWeightSpace_of_isGFinite_orthogonalGroupToGL
    {π : ContRepresentation ℂ (GL (Fin 2) ℝ) V} (hπ : ∀ v, Continuous fun g ↦ π g v) {v : V}
    (hv : (π.restrict (orthogonalGroupToGL ℝ 2)).toRepresentation.IsGFinite v) :
    v ∈ ⨆ m, (π.restrict (mapGL ℝ)).rotationWeightSpace m := by
  rw [← gFiniteSubmodule_restrict_rotationHom (π := π.restrict (mapGL ℝ))
    fun w ↦ (hπ w).comp SpecialLinearGroup.continuous_mapGL, Representation.mem_gFiniteSubmodule]
  obtain ⟨σ, _, hv⟩ := (Representation.isGFinite_iff_exists_subrepresentation _ _).1 hv
  refine .of_forall_apply_mem (W := σ.toSubmodule) fun θ ↦ ?_
  obtain ⟨θ, rfl⟩ := Multiplicative.ofAdd.surjective θ
  have hmem := σ.apply_mem_toSubmodule (orthogonalRotation θ) hv
  rw [toRepresentation_apply, restrict_apply, orthogonalGroupToGL_orthogonalRotation,
    ← rotationHom_ofAdd] at hmem
  rwa [toRepresentation_apply, restrict_apply, restrict_apply]

end ContRepresentation
