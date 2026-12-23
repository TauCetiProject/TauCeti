/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.Basic
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Classical
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Geometry.Lie.ContinuousFunctor
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# `SL(n, ℝ)` as a real reductive group

The group `SL(n, ℝ)` is real reductive, for any Lie group structure on the topological group
(`TauCeti.Lie.isRealReductive_specialLinearGroup`). For the datum
`TauCeti.Lie.CartanInvolution.specialLinear`, given by the inclusion of `SL(n, ℝ)` into `GL(n, ℝ)`,
the Cartan involution is `θ g = (gᵀ)⁻¹`, the differential of the inclusion is an isomorphism from
the Lie algebra of `SL(n, ℝ)` to the trace-zero matrices
(`TauCeti.Lie.specialLinearLieEquiv`), and `𝔨` and `𝔭` are the skew-symmetric and symmetric
trace-zero matrices.

## Main definitions

* `TauCeti.FiniteCartanMatrixModel.specialLinear`: the matrix model of `SL(n, ℝ)` in `GL(n, ℝ)`.
* `TauCeti.Lie.CartanInvolution.specialLinear`: the Cartan involution datum of `SL(n, ℝ)`.
* `TauCeti.Lie.specialLinearLieEquiv`: the Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`.

## Main results

* `TauCeti.Lie.isRealReductive_specialLinearGroup`: `SL(n, ℝ)` is real reductive.
* `TauCeti.Lie.range_lieHom_specialLinear`: the differential of the inclusion into `GL(n, ℝ)` has
  the trace-zero matrices as its range.
* `TauCeti.Lie.coe_specialLinearLieEquiv`: `TauCeti.Lie.specialLinearLieEquiv` is this differential.
* `TauCeti.Lie.exp_specialLinearLieEquiv`: the exponential of `SL(n, ℝ)` is the matrix exponential;
  `TauCeti.Lie.exp_realLieAlgebraLieEquiv` is the case of the native Lie group structure.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI.
-/

public noncomputable section

open Matrix
open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open Matrix.SpecialLinearGroup

/-- **The matrix model of `SL(n, ℝ)`** given by its inclusion into `GL(n, ℝ)`. It is reducible so
that `(specialLinear n).N` is `n` for instance search and coercions. -/
@[expose, reducible]
def FiniteCartanMatrixModel.specialLinear (n : ℕ) :
    FiniteCartanMatrixModel (SpecialLinearGroup (Fin n) ℝ) :=
  have h := Subgroup.isSelfAdjointLinearGroup_range_toGL (Fin n)
  ofContinuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding
      ⟨(SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) ℝ →* GL (Fin n) ℝ), continuous_toGL⟩
      isEmbedding_toGL)
    h.isClosed h.star_mem h.finite_connectedComponents

/-- The covering homomorphism of the model of `SL(n, ℝ)` is the inclusion into `GL(n, ℝ)`. -/
theorem FiniteCartanMatrixModel.coe_specialLinear_π (n : ℕ) (g : SpecialLinearGroup (Fin n) ℝ) :
    ((specialLinear n).π g : GL (Fin n) ℝ) = SpecialLinearGroup.toGL g :=
  congrArg Subtype.val (ContinuousMonoidHom.equivRangeOfIsEmbedding_apply _ _ g)

namespace Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HE : Type*} [TopologicalSpace HE] (I : ModelWithCorners ℝ E HE) (n : ℕ)
  [ChartedSpace HE (SpecialLinearGroup (Fin n) ℝ)] [LieGroup I ∞ (SpecialLinearGroup (Fin n) ℝ)]

namespace CartanInvolution

/-- The Cartan involution datum of `SL(n, ℝ)`, with `θ g = (gᵀ)⁻¹`, for any Lie group structure on
it. -/
def specialLinear : CartanInvolution I (SpecialLinearGroup (Fin n) ℝ) :=
  ofModel I (FiniteCartanMatrixModel.specialLinear n)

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
theorem mem_fixedSubgroup_specialLinear {g : SpecialLinearGroup (Fin n) ℝ} :
    g ∈ (specialLinear I n).fixedSubgroup ↔
      (g : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [fixedSubgroup_eq_compactSubgroup, specialLinear, ofModel_model,
    FiniteCartanMatrixModel.mem_compactSubgroup_iff, FiniteCartanMatrixModel.coe_specialLinear_π,
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup, coe_GL_coe_matrix]

end CartanInvolution

/-- **`SL(n, ℝ)` is real reductive**, for any Lie group structure on it. -/
theorem isRealReductive_specialLinearGroup :
    IsRealReductive I (SpecialLinearGroup (Fin n) ℝ) :=
  isRealReductive_iff_nonempty_cartanInvolution.2 ⟨.specialLinear I n⟩

section Native

open scoped Matrix.Norms.Operator

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- For the native Lie group structure of `SL(n, ℝ)`, the exponential is the matrix exponential. -/
theorem exp_realLieAlgebraLieEquiv
    (X : LeftInvariantDerivation 𝓘(ℝ, Model (Fin n) ℝ) (SpecialLinearGroup (Fin n) ℝ)) :
    NormedSpace.exp (realLieAlgebraLieEquiv (Fin n) X : Matrix (Fin n) (Fin n) ℝ) = lieExp X := by
  have h : toGLRealSmoothHom (Fin n) ℝ (lieExp X) = lieExp _ :=
    map_lieExp (toGLRealSmoothHom (Fin n) ℝ) X
  rw [toGLRealSmoothHom_apply, lieExp_eq_expUnit, ← unitsLieAlgebraLieEquiv_apply] at h
  rw [coe_realLieAlgebraLieEquiv_apply, ← expUnit_coe, ← h]
  exact coe_GL_coe_matrix _

variable [FiniteDimensional ℝ E]

/-- **The Lie algebra of `SL(n, ℝ)` is `𝔰𝔩(n, ℝ)`**, for any Lie group structure on `SL(n, ℝ)`: the
isomorphism is `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`, transported along the identity
to the native Lie group structure. It is the differential of the inclusion into `GL(n, ℝ)`
(`TauCeti.Lie.coe_specialLinearLieEquiv`), and is determined by
`TauCeti.Lie.exp_specialLinearLieEquiv`. -/
def specialLinearLieEquiv : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ) ≃ₗ⁅ℝ⁆
    LieAlgebra.SpecialLinear.sl (Fin n) ℝ :=
  ((ContinuousMulEquiv.refl _).lieEquiv I 𝓘(ℝ, Model (Fin n) ℝ)).trans
    (realLieAlgebraLieEquiv (Fin n))

/-- For the native Lie group structure of `SL(n, ℝ)`, `TauCeti.Lie.specialLinearLieEquiv` is the
isomorphism `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`. -/
theorem specialLinearLieEquiv_eq_realLieAlgebraLieEquiv :
    specialLinearLieEquiv 𝓘(ℝ, Model (Fin n) ℝ) n = realLieAlgebraLieEquiv (Fin n) := by
  refine LieEquiv.ext fun X ↦ ?_
  rw [specialLinearLieEquiv, ContinuousMulEquiv.lieEquiv_refl, LieEquiv.trans_apply,
    LieEquiv.refl_apply]

end Native

section LieAlgebra

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance] ContMDiffMul.boundarylessManifold

variable [FiniteDimensional ℝ E]

variable {n} in
/-- The exponential of `SL(n, ℝ)` is the matrix exponential. -/
theorem exp_specialLinearLieEquiv
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    NormedSpace.exp (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) = lieExp X := by
  rw [specialLinearLieEquiv, LieEquiv.trans_apply]
  -- `exp_realLieAlgebraLieEquiv` is stated for another norm on matrices, with the same topology
  refine (exp_realLieAlgebraLieEquiv n _).trans ?_
  rw [ContinuousMulEquiv.lieEquiv_apply, ← ContinuousMonoidHom.map_lieExp]
  -- the homomorphism is the identity of `SL(n, ℝ)`
  rfl

/-- The matrix of an element of the Lie algebra of `SL(n, ℝ)` is its image under the differential
of the inclusion into `GL(n, ℝ)`. -/
theorem coe_specialLinearLieEquiv
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) =
      (FiniteCartanMatrixModel.specialLinear n).lieHom I X := by
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  have h := exp_specialLinearLieEquiv I (t • X)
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
  refine ⟨?_, fun hA ↦ ⟨(specialLinearLieEquiv I n).symm ⟨A, hA⟩, ?_⟩⟩
  · rintro ⟨X, rfl⟩
    rw [← coe_specialLinearLieEquiv]
    exact (specialLinearLieEquiv I n X).property
  · rw [← coe_specialLinearLieEquiv, LieEquiv.apply_symm_apply]

variable {n}

/-- The matrix of `exp X` in `SL(n, ℝ)`, for a trace-zero matrix `X`. -/
@[simp]
theorem coe_lieExp_specialLinearLieEquiv_symm
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    ((lieExp ((specialLinearLieEquiv I n).symm X) : SpecialLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← exp_specialLinearLieEquiv, LieEquiv.apply_symm_apply]

namespace CartanInvolution

/-- For `SL(n, ℝ)`, `𝔭 = ker (dθ + 1)` consists of the symmetric trace-zero matrices. -/
theorem mem_cartanP_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.cartanP ↔
      (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ).IsSymm := by
  rw [mem_cartanP_differential_iff_isSelfAdjoint, specialLinear, ofModel_model,
    ← Matrix.isHermitian_iff_isSymm, ← Matrix.isHermitian_iff_isSelfAdjoint,
    coe_specialLinearLieEquiv]

/-- For `SL(n, ℝ)`, `dθ X = -Xᵀ`. -/
@[simp]
theorem coe_specialLinearLieEquiv_differential
    (X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)) :
    (specialLinearLieEquiv I n ((specialLinear I n).differential X) :
      Matrix (Fin n) (Fin n) ℝ) = -(specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  rw [coe_specialLinearLieEquiv, coe_specialLinearLieEquiv, ← conjTranspose_eq_transpose_of_trivial]
  exact FiniteCartanMatrixModel.lieHom_lieEquiv (M := FiniteCartanMatrixModel.specialLinear n)
    (θ := (specialLinear I n).θ) (fun g ↦ by
      rw [specialLinear, ofModel_θ_apply, FiniteCartanMatrixModel.map_cartanInvolution]) X

/-- For `SL(n, ℝ)`, `𝔨 = ker (dθ - 1)` consists of the skew-symmetric matrices. -/
theorem mem_fixedSubalgebra_differential_specialLinear_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin n) ℝ)} :
    X ∈ (specialLinear I n).differential.toLieHom.fixedSubalgebra ↔
      (specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        -(specialLinearLieEquiv I n X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom,
    ← EmbeddingLike.apply_eq_iff_eq (specialLinearLieEquiv I n), ← Subtype.val_inj,
    coe_specialLinearLieEquiv_differential, neg_eq_iff_eq_neg]

end CartanInvolution

end LieAlgebra

end Lie

end TauCeti
