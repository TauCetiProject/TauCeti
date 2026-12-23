/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.SpecialLinear
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.Exponential
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# `SL(n, ℝ)` as a real reductive group

The group `SL(m, ℝ)` is real reductive, for any finite index type `m` and any Lie group structure on
the topological group (`TauCeti.Lie.isRealReductive_specialLinearGroup`). For the datum
`TauCeti.Lie.CartanInvolution.specialLinear` of `SL(n, ℝ)`, given by the inclusion into `GL(n, ℝ)`
(`TauCeti.FiniteCartanMatrixModel.specialLinear`), the Cartan involution is `θ g = (gᵀ)⁻¹`, the
differential of the inclusion is an isomorphism from the Lie algebra of `SL(n, ℝ)` to the trace-zero
matrices (`TauCeti.Lie.realSpecialLinearLieEquiv`), and `𝔨` and `𝔭` are the skew-symmetric and
symmetric trace-zero matrices.

## Main definitions

* `TauCeti.Lie.CartanInvolution.specialLinear`: the Cartan involution datum of `SL(n, ℝ)`.

## Main results

* `TauCeti.Lie.isRealReductive_specialLinearGroup`: `SL(m, ℝ)` is real reductive.
* `TauCeti.Lie.range_lieHom_specialLinear`: the differential of the inclusion into `GL(n, ℝ)` has
  the trace-zero matrices as its range.
* `TauCeti.Lie.coe_realSpecialLinearLieEquiv_apply`: `TauCeti.Lie.realSpecialLinearLieEquiv` is this
  differential.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI.
-/

public noncomputable section

open Matrix
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open Matrix.SpecialLinearGroup

namespace Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE) (n : ℕ)
  [ChartedSpace HE (SpecialLinearGroup (Fin n) ℝ)] [LieGroup I ∞ (SpecialLinearGroup (Fin n) ℝ)]

namespace CartanInvolution

/-- The Cartan involution datum of `SL(n, ℝ)`, with `θ g = (gᵀ)⁻¹`, for any Lie group structure on
it. -/
def specialLinear : CartanInvolution I (SpecialLinearGroup (Fin n) ℝ) :=
  ofModel I (FiniteCartanMatrixModel.specialLinear n)

/-- The model of the Cartan involution datum of `SL(n, ℝ)` is its inclusion into `GL(n, ℝ)`. -/
@[simp]
theorem specialLinear_model :
    (specialLinear I n).model = FiniteCartanMatrixModel.specialLinear n :=
  ofModel_model _

/-- The Cartan involution of `SL(n, ℝ)` is the transpose-inverse. -/
@[simp]
theorem specialLinear_θ_apply (g : SpecialLinearGroup (Fin n) ℝ) :
    (specialLinear I n).θ g = g.transpose⁻¹ := by
  refine toGL_injective ?_
  rw [specialLinear, ofModel_θ_apply, ← FiniteCartanMatrixModel.coe_specialLinear_π,
    (FiniteCartanMatrixModel.specialLinear n).map_cartanInvolution,
    Subgroup.coe_restrictStarInv_apply, FiniteCartanMatrixModel.coe_specialLinear_π, map_inv]
  exact congrArg _ (Units.ext (by simp [star_eq_conjTranspose]))

/-- The fixed subgroup of the Cartan involution of `SL(n, ℝ)` is `SO(n)`: it consists of the
matrices of determinant one which are orthogonal. -/
@[simp high]
theorem mem_fixedSubgroup_specialLinear_iff {g : SpecialLinearGroup (Fin n) ℝ} :
    g ∈ (specialLinear I n).fixedSubgroup ↔
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [fixedSubgroup_eq_compactSubgroup, specialLinear_model,
    FiniteCartanMatrixModel.mem_compactSubgroup_iff, FiniteCartanMatrixModel.coe_specialLinear_π,
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_GL_coe_matrix]

end CartanInvolution

/-- **`SL(m, ℝ)` is real reductive**, for any finite index type `m` and any Lie group structure on
it. -/
theorem isRealReductive_specialLinearGroup (m : Type*) [Fintype m] [DecidableEq m]
    [ChartedSpace HE (SpecialLinearGroup m ℝ)] [LieGroup I ∞ (SpecialLinearGroup m ℝ)] :
    IsRealReductive I (SpecialLinearGroup m ℝ) := by
  let e := GeneralLinearGroup.reindexContinuousMulEquiv ℝ (Fintype.equivFin m)
  let f := (ContinuousMonoidHom.ofClass e).comp toGLContinuousMonoidHom
  have hf : ⇑f = (Fintype.equivFin m).reindexGL ℝ ∘ toGL := by
    rw [← GeneralLinearGroup.coe_reindexContinuousMulEquiv, ← coe_toGLContinuousMonoidHom]
    exact ContinuousMonoidHom.coe_comp _ _
  have hemb : Topology.IsEmbedding f := by
    rw [hf, ← GeneralLinearGroup.coe_reindexContinuousMulEquiv]
    exact e.toHomeomorph.isEmbedding.comp isEmbedding_toGL
  have h : (f : SpecialLinearGroup m ℝ →* GL (Fin (Fintype.card m)) ℝ).range
      |>.IsSelfAdjointLinearGroup := by
    convert (Subgroup.isSelfAdjointLinearGroup_range_toGL m).map_reindexGL (Fintype.equivFin m)
    rw [MonoidHom.map_range]
    exact congrArg MonoidHom.range (DFunLike.coe_injective hf)
  exact isRealReductive_iff_nonempty_finiteCartanMatrixModel.2
    ⟨.ofContinuousMulEquiv (f.equivRangeOfIsEmbedding hemb) h.isClosed h.star_mem
      h.finite_connectedComponents⟩

section LieAlgebra

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [FiniteDimensional ℝ E]

/-- The matrix of an element of the Lie algebra of `SL(n, ℝ)` is its image under the differential
of the inclusion into `GL(n, ℝ)`. -/
theorem coe_realSpecialLinearLieEquiv_apply
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (realSpecialLinearLieEquiv I (Fin n) X : Matrix (Fin n) (Fin n) ℝ) =
      (FiniteCartanMatrixModel.specialLinear n).lieHom I X := by
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  have h := exp_realSpecialLinearLieEquiv I (t • X)
  rw [map_smul] at h
  rw [FiniteCartanMatrixModel.exp_smul_lieHom, FiniteCartanMatrixModel.coe_specialLinear_π,
    coe_GL_coe_matrix]
  exact h

/-- The differential of the inclusion of `SL(n, ℝ)` into `GL(n, ℝ)` has the trace-zero matrices as
its range. -/
theorem range_lieHom_specialLinear :
    ((FiniteCartanMatrixModel.specialLinear n).lieHom I).range =
      LieAlgebra.SpecialLinear.sl (Fin n) ℝ := by
  ext A
  rw [LieHom.mem_range]
  refine ⟨?_, fun hA ↦ ⟨(realSpecialLinearLieEquiv I (Fin n)).symm ⟨A, hA⟩, ?_⟩⟩
  · rintro ⟨X, rfl⟩
    rw [← coe_realSpecialLinearLieEquiv_apply]
    exact (realSpecialLinearLieEquiv I (Fin n) X).property
  · rw [← coe_realSpecialLinearLieEquiv_apply, LieEquiv.apply_symm_apply]

variable {n}

namespace CartanInvolution

/-- For `SL(n, ℝ)`, `𝔭 = ker (dθ + 1)` consists of the symmetric trace-zero matrices. -/
theorem mem_cartanP_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.cartanP ↔
      (realSpecialLinearLieEquiv I (Fin n) X : Matrix (Fin n) (Fin n) ℝ).IsSymm := by
  rw [mem_cartanP_differential_iff_isSelfAdjoint, specialLinear_model,
    ← Matrix.isHermitian_iff_isSymm, ← Matrix.isHermitian_iff_isSelfAdjoint,
    coe_realSpecialLinearLieEquiv_apply]

/-- For `SL(n, ℝ)`, `dθ X = -Xᵀ`. -/
@[simp]
theorem coe_realSpecialLinearLieEquiv_differential
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (realSpecialLinearLieEquiv I (Fin n) ((specialLinear I n).differential X) :
      Matrix (Fin n) (Fin n) ℝ) =
      -(realSpecialLinearLieEquiv I (Fin n) X : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [coe_realSpecialLinearLieEquiv_apply, coe_realSpecialLinearLieEquiv_apply,
    ← conjTranspose_eq_transpose_of_trivial]
  have h := FiniteCartanMatrixModel.lieHom_lieEquiv (specialLinear I n).map_θ X
  rwa [specialLinear_model] at h

/-- For `SL(n, ℝ)`, `𝔨 = ker (dθ - 1)` consists of the skew-symmetric matrices. -/
theorem mem_fixedSubalgebra_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.toLieHom.fixedSubalgebra ↔
      (realSpecialLinearLieEquiv I (Fin n) X : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        -(realSpecialLinearLieEquiv I (Fin n) X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom,
    ← EmbeddingLike.apply_eq_iff_eq (realSpecialLinearLieEquiv I (Fin n)), ← Subtype.val_inj,
    coe_realSpecialLinearLieEquiv_differential, neg_eq_iff_eq_neg]

end CartanInvolution

end LieAlgebra

end Lie

end TauCeti
