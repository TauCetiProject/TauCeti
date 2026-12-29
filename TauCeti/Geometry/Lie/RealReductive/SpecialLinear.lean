/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic
public import TauCeti.Analysis.Matrix.Cartan.Closed.SpecialLinear
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.Geometry.Lie.SpecialLinear.Exponential
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Equiv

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
* `TauCeti.Lie.realSpecialLinearDiagonal`: the trace-zero diagonal matrices, in the Lie algebra of
  `SL(r + 1, ℝ)`.

## Main results

* `TauCeti.Lie.isRealReductive_specialLinearGroup`: `SL(m, ℝ)` is real reductive.
* `TauCeti.Lie.range_lieHom_specialLinear`: the differential of the inclusion into `GL(n, ℝ)` has
  the trace-zero matrices as its range.
* `TauCeti.Lie.coe_realSpecialLinearLieEquiv_apply`: `TauCeti.Lie.realSpecialLinearLieEquiv` is this
  differential.
* `TauCeti.Lie.mem_realSpecialLinearDiagonal_iff`: membership in `realSpecialLinearDiagonal` is
  diagonality of the matrix.
* `TauCeti.Lie.CartanInvolution.isMaximalAbelianInP_realSpecialLinearDiagonal`: the trace-zero
  diagonal matrices form a maximal abelian subspace of `𝔭`.
* `TauCeti.Lie.mem_restrictedRoots_realSpecialLinearDiagonal_iff`: the restricted roots are the
  functionals `e_i - e_j` with `i ≠ j`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI.
-/

public noncomputable section

open Matrix Module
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
    IsRealReductive I (SpecialLinearGroup m ℝ) :=
  isRealReductive_iff_nonempty_finiteCartanMatrixModel.2
    ⟨.specialLinearOfEquiv (Fintype.equivFin m)⟩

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
  rw [map_smul, SetLike.val_smul] at h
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

section Diagonal

variable (r : ℕ) [ChartedSpace HE (SpecialLinearGroup (Fin (r + 1)) ℝ)]
  [LieGroup I ∞ (SpecialLinearGroup (Fin (r + 1)) ℝ)]

/-- The space `𝔞` of the trace-zero diagonal matrices, in the Lie algebra of `SL(r + 1, ℝ)`. -/
def realSpecialLinearDiagonal :
    Submodule ℝ (LeftInvariantDerivation I (SpecialLinearGroup (Fin (r + 1)) ℝ)) :=
  (specialLinearDiagonal r ℝ).comap
    (realSpecialLinearLieEquiv I (Fin (r + 1))).toLinearEquiv.toLinearMap

variable {I r} in
/-- An element of the Lie algebra of `SL(r + 1, ℝ)` lies in `𝔞` exactly when its matrix is
diagonal. -/
@[simp]
theorem mem_realSpecialLinearDiagonal_iff
    {X : LeftInvariantDerivation I (SpecialLinearGroup (Fin (r + 1)) ℝ)} :
    X ∈ realSpecialLinearDiagonal I r ↔
      (realSpecialLinearLieEquiv I (Fin (r + 1)) X :
        Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ).IsDiag := by
  rw [realSpecialLinearDiagonal, Submodule.mem_comap, mem_specialLinearDiagonal_iff,
    LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]

/-- `𝔞` is the space of the trace-zero diagonal matrices. -/
def realSpecialLinearDiagonalEquiv :
    realSpecialLinearDiagonal I r ≃ₗ[ℝ] specialLinearDiagonal r ℝ :=
  (realSpecialLinearLieEquiv I (Fin (r + 1))).toLinearEquiv.ofSubmodule' _

/-- `realSpecialLinearDiagonalEquiv` is the restriction of `realSpecialLinearLieEquiv` to `𝔞`. -/
@[simp]
theorem coe_realSpecialLinearDiagonalEquiv (X : realSpecialLinearDiagonal I r) :
    (realSpecialLinearDiagonalEquiv I r X : LieAlgebra.SpecialLinear.sl (Fin (r + 1)) ℝ) =
      realSpecialLinearLieEquiv I (Fin (r + 1)) X := (rfl)

variable {I r}

/-- **The restricted roots of `SL(r + 1, ℝ)`** are the functionals `e_i - e_j` with `i ≠ j`. -/
theorem mem_restrictedRoots_realSpecialLinearDiagonal_iff
    {μ : Dual ℝ (realSpecialLinearDiagonal I r)} :
    μ ∈ (realSpecialLinearDiagonal I r).restrictedRoots ↔ ∃ i j, i ≠ j ∧
      μ = specialLinearRestrictedRoot r ℝ i j ∘ₗ
        (realSpecialLinearDiagonalEquiv I r).toLinearMap := by
  obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν ∘ₗ (realSpecialLinearDiagonalEquiv I r).toLinearMap :=
    ⟨μ ∘ₗ (realSpecialLinearDiagonalEquiv I r).symm.toLinearMap, by ext X; simp⟩
  rw [Submodule.comp_mem_restrictedRoots_iff (coe_realSpecialLinearDiagonalEquiv I r),
    mem_restrictedRoots_specialLinearDiagonal_iff]
  exact exists₂_congr fun i j ↦ and_congr_right fun _ ↦
    (LinearMap.cancel_right (realSpecialLinearDiagonalEquiv I r).surjective).symm

end Diagonal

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

/-- In matrices, the differential of the Cartan involution of `SL(n, ℝ)` is the Cartan involution
`X ↦ -Xᵀ` of `𝔰𝔩(n, ℝ)`. -/
theorem conj_realSpecialLinearLieEquiv_differential_specialLinear :
    (realSpecialLinearLieEquiv I (Fin n)).conj (specialLinear I n).differential =
      LieAlgebra.SpecialLinear.cartanInvolution (Fin n) ℝ :=
  LieEquiv.ext fun X ↦ Subtype.ext <| by
    rw [LieEquiv.conj_apply, coe_realSpecialLinearLieEquiv_differential, LieEquiv.apply_symm_apply,
      LieAlgebra.SpecialLinear.coe_cartanInvolution]

/-- **The trace-zero diagonal matrices are a maximal abelian subspace of `𝔭`** for the Cartan
involution of `SL(r + 1, ℝ)`. -/
theorem isMaximalAbelianInP_realSpecialLinearDiagonal (r : ℕ)
    [ChartedSpace HE (SpecialLinearGroup (Fin (r + 1)) ℝ)]
    [LieGroup I ∞ (SpecialLinearGroup (Fin (r + 1)) ℝ)] :
    (specialLinear I (r + 1)).differential.IsMaximalAbelianInP
      (realSpecialLinearDiagonal I r) := by
  have h := (isMaximalAbelianInP_specialLinearDiagonal (r := r)).map
    (realSpecialLinearLieEquiv I (Fin (r + 1))).symm
  rw [← conj_realSpecialLinearLieEquiv_differential_specialLinear I, LieEquiv.symm_conj_conj] at h
  rwa [LieEquiv.toLinearEquiv_symm, ← Submodule.comap_equiv_eq_map_symm] at h

end CartanInvolution

end LieAlgebra

end Lie

end TauCeti
