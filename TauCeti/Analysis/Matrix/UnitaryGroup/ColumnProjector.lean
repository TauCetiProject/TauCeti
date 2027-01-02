/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The rank-one projections onto the columns of a unitary matrix

The columns `uᵢ` of a unitary matrix `U` over `ℝ` or `ℂ`, with any finite index type `ι`, are an
orthonormal basis, and `Matrix.UnitaryGroup.columnProjector U i` is the orthogonal projection
`uᵢ uᵢ⋆` onto the line spanned by `uᵢ`, as an element of the real space of self-adjoint matrices.
It is the Hermitian projector `TauCeti.rankOneHermitianProjector uᵢ` of the column, and the
conjugate `U Eᵢᵢ U⋆` of a diagonal matrix unit. The family `columnProjector U` consists of
the spectral projections of every matrix `U diag(d) U⋆` with distinct `dᵢ`, and
`∑ᵢ dᵢ uᵢ uᵢ⋆ = U diag(d) U⋆` for every real vector `d`.

The projections do not change when the columns are multiplied by scalars of modulus one, and this
is their only redundancy: two unitary matrices have the same column projections exactly when
they differ by a diagonal unitary matrix on the right
(`Matrix.UnitaryGroup.columnProjector_eq_iff`). The projections therefore embed the flag manifold
`U(ι) ⧸ T`, for the group `T` of diagonal unitary matrices, as a closed subset of the families of
self-adjoint matrices indexed by `ι` (`Matrix.UnitaryGroup.isClosedEmbedding_flagProjector`).

## Main definitions

* `Matrix.UnitaryGroup.columnProjector`: the projection onto the line of the `i`-th column.
* `Matrix.UnitaryGroup.flagProjector`: the same projections, for a class in `U(ι) ⧸ T`.

## Main results

* `Matrix.UnitaryGroup.coe_columnProjector`,
  `Matrix.UnitaryGroup.coe_columnProjector_eq_mul_single_mul`: the projection is the matrix
  `uᵢ uᵢ⋆ = U Eᵢᵢ U⋆`.
* `Matrix.UnitaryGroup.coe_columnProjector_eq_rankOneHermitianProjector`: it is the Hermitian
  projector of the `i`-th column.
* `Matrix.UnitaryGroup.isStarProjection_columnProjector`,
  `Matrix.UnitaryGroup.rank_columnProjector`: it is an orthogonal projection of rank one.
* `Matrix.UnitaryGroup.columnProjector_mul`: the projections of `W U` are the conjugates by `W` of
  the projections of `U`.
* `Matrix.UnitaryGroup.sum_smul_columnProjector`, `Matrix.UnitaryGroup.sum_coe_columnProjector`:
  `∑ᵢ dᵢ uᵢ uᵢ⋆ = U diag(d) U⋆` and the resolution of the identity.
* `Matrix.UnitaryGroup.columnProjector_eq_iff`: the projections determine the columns up to phases.
* `Matrix.UnitaryGroup.isClosedEmbedding_flagProjector`: the projections embed the flag manifold.
-/

public section

noncomputable section

open Matrix
open scoped TauCeti.SelfAdjointMatrix

namespace Matrix.UnitaryGroup

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix ι ι 𝕜)
local notation "Frames" => unitaryGroup ι 𝕜

section Column

variable [DecidableEq ι]

/-- The orthogonal projection `u u⋆` onto the line spanned by the `i`-th column `u` of a unitary
matrix `U`, as a self-adjoint matrix. -/
def columnProjector (U : Frames) (i : ι) : Herm :=
  ⟨vecMulVec ((U : Matrix ι ι 𝕜).col i) (star ((U : Matrix ι ι 𝕜).col i)),
    selfAdjoint.mem_iff.2 (by simp [star_eq_conjTranspose, conjTranspose_vecMulVec])⟩

/-- The projection onto the `i`-th column `u` of a unitary matrix is the matrix `u u⋆`. -/
theorem coe_columnProjector (U : Frames) (i : ι) :
    (columnProjector U i : Matrix ι ι 𝕜) =
      vecMulVec ((U : Matrix ι ι 𝕜).col i) (star ((U : Matrix ι ι 𝕜).col i)) := (rfl)

/-- The entries of the projection onto the `i`-th column of a unitary matrix. -/
@[simp]
theorem coe_columnProjector_apply (U : Frames) (i a b : ι) :
    (columnProjector U i : Matrix ι ι 𝕜) a b =
      (U : Matrix ι ι 𝕜) a i * star ((U : Matrix ι ι 𝕜) b i) := by
  rw [coe_columnProjector, vecMulVec_apply, Pi.star_apply, col_apply, col_apply]

/-- The projection onto the `i`-th column of `U` is the conjugate by `U` of the `i`-th diagonal
matrix unit. -/
theorem coe_columnProjector_eq_mul_single_mul (U : Frames) (i : ι) :
    (columnProjector U i : Matrix ι ι 𝕜) =
      (U : Matrix ι ι 𝕜) * single i i 1 * (U : Matrix ι ι 𝕜)ᴴ := by
  ext a b
  rw [coe_columnProjector_apply, mul_single_mul_apply, mul_one, conjTranspose_apply]

/-- The columns of a unitary matrix are unit vectors. -/
private theorem star_col_dotProduct_col (U : Frames) (i : ι) :
    star ((U : Matrix ι ι 𝕜).col i) ⬝ᵥ (U : Matrix ι ι 𝕜).col i = 1 := by
  simpa [Matrix.mul_apply, dotProduct] using congrFun₂ (Unitary.coe_star_mul_self U) i i

/-- The projection onto the `i`-th column of a unitary matrix is the Hermitian projector of this
column. -/
theorem coe_columnProjector_eq_rankOneHermitianProjector (U : Frames) (i : ι) :
    (columnProjector U i : Matrix ι ι 𝕜) =
      TauCeti.rankOneHermitianProjector ((U : Matrix ι ι 𝕜).col i) := by
  rw [coe_columnProjector, TauCeti.rankOneHermitianProjector_def, star_col_dotProduct_col, inv_one,
    one_smul]

/-- The projection onto a column of a unitary matrix is self-adjoint and idempotent. -/
theorem isStarProjection_columnProjector (U : Frames) (i : ι) :
    IsStarProjection (columnProjector U i : Matrix ι ι 𝕜) := by
  rw [coe_columnProjector_eq_rankOneHermitianProjector]
  exact TauCeti.isStarProjection_rankOneHermitianProjector _

/-- The projection onto a column of a unitary matrix has rank one. -/
@[simp]
theorem rank_columnProjector (U : Frames) (i : ι) :
    (columnProjector U i : Matrix ι ι 𝕜).rank = 1 := by
  rw [coe_columnProjector_eq_rankOneHermitianProjector]
  exact TauCeti.rank_rankOneHermitianProjector (by simp [star_col_dotProduct_col])

/-- Left multiplication of a unitary matrix by `W` conjugates its column projections by `W`. -/
theorem columnProjector_mul (W U : Frames) (i : ι) :
    columnProjector (W * U) i = selfAdjointConj W (columnProjector U i) := by
  ext1
  simp only [coe_columnProjector_eq_mul_single_mul, coe_selfAdjointConj_apply, Submonoid.coe_mul,
    conjTranspose_mul, Matrix.mul_assoc]

/-- Right multiplication of a unitary matrix by a permutation matrix permutes its column
projections. -/
@[simp]
theorem columnProjector_mul_permutationUnitary (U : Frames) (σ : Equiv.Perm ι) (i : ι) :
    columnProjector (U * permutationUnitary σ) i = columnProjector U (σ i) := by
  ext a b
  simp only [coe_columnProjector_apply, Submonoid.coe_mul, coe_permutationUnitary,
    ← permMatrixHom_apply, mul_permMatrixHom_apply]

/-- The combination of the column projections of `U` with real coefficients `d` is
`U diag(d) U⋆`. -/
theorem sum_smul_coe_columnProjector (U : Frames) (d : ι → ℝ) :
    ∑ i, d i • (columnProjector U i : Matrix ι ι 𝕜) =
      (U : Matrix ι ι 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * (U : Matrix ι ι 𝕜)ᴴ := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, coe_columnProjector_apply, Matrix.mul_apply
    (M := (U : Matrix ι ι 𝕜) * _), mul_diagonal, conjTranspose_apply, RCLike.real_smul_eq_coe_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Resolution of the identity**: the column projections of a unitary matrix sum to `1`. -/
theorem sum_coe_columnProjector (U : Frames) :
    ∑ i, (columnProjector U i : Matrix ι ι 𝕜) = 1 := by
  simpa [← star_eq_conjTranspose] using sum_smul_coe_columnProjector U 1

/-- The column projections depend continuously on the unitary matrix. -/
theorem continuous_columnProjector :
    Continuous (columnProjector : Frames → ι → Herm) := by
  refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
  fun_prop

/-- **The column projections determine the columns up to phases.** Two unitary matrices have the
same column projections exactly when their relative unitary matrix is diagonal. -/
theorem columnProjector_eq_iff (U V : Frames) :
    columnProjector U = columnProjector V ↔
      IsDiag ((star V * U : Frames) : Matrix ι ι 𝕜) := by
  refine ⟨fun h a i hai ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · -- The columns of `V⋆ U` have the same projections as those of `V⋆ V = 1`.
    have hi : columnProjector (star V * U) i = columnProjector 1 i := by
      rw [columnProjector_mul, h, ← columnProjector_mul, Unitary.star_mul_self]
    have haa := congrFun₂ (congrArg Subtype.val hi) a a
    simpa [hai] using haa
  · have hT : columnProjector (star V * U) i = columnProjector 1 i := by
      ext1
      have := conjStarAlgAut_diagonal_eq_of_isDiag (Pi.single i 1) _ h
      rw [Unitary.conjStarAlgAut_apply, diagonal_single, star_eq_conjTranspose] at this
      rw [coe_columnProjector_eq_mul_single_mul, coe_columnProjector_eq_mul_single_mul, this]
      simp
    calc columnProjector U i = columnProjector (V * (star V * U)) i := by
          rw [← mul_assoc, Unitary.mul_star_self, one_mul]
      _ = columnProjector V i := by rw [columnProjector_mul, hT, ← columnProjector_mul, mul_one]

end Column

section Diagonal

variable {n : ℕ}

/-- The projection onto the `i`-th column of `U` is the conjugate by `U` of the self-adjoint matrix
of the `i`-th diagonal matrix unit. -/
theorem columnProjector_eq_selfAdjointConj (U : unitaryGroup (Fin n) 𝕜) (i : Fin n) :
    columnProjector U i = selfAdjointConj U (TauCeti.selfAdjointDiagonal (Pi.single i 1)) := by
  ext1
  rw [coe_columnProjector_eq_mul_single_mul, coe_selfAdjointConj_apply,
    TauCeti.coe_selfAdjointDiagonal, ← diagonal_single]
  simp only [Pi.apply_single (fun _ ↦ ((↑) : ℝ → 𝕜)) (fun _ ↦ RCLike.ofReal_zero),
    RCLike.ofReal_one]

/-- The combination of the column projections of `U` with real coefficients `d` is
`U diag(d) U⋆`, as an identity of self-adjoint matrices. -/
theorem sum_smul_columnProjector (U : unitaryGroup (Fin n) 𝕜) (d : Fin n → ℝ) :
    ∑ i, d i • columnProjector U i = selfAdjointConj U (TauCeti.selfAdjointDiagonal d) := by
  ext1
  rw [coe_selfAdjointConj_apply, TauCeti.coe_selfAdjointDiagonal, ← sum_smul_coe_columnProjector,
    AddSubmonoidClass.coe_finsetSum]
  simp only [Submodule.coe_smul]

end Diagonal

section Flag

variable [LinearOrder ι]

local notation "Diag" =>
  Subgroup.comap Unitary.toUnits (TauCeti.upperTriangularGroup ι 𝕜)

/-- The rank-one projections onto the lines of a complete flag. A class in the flag manifold
`U(ι) ⧸ T`, for the group `T` of diagonal unitary matrices, is a unitary matrix up to the phases of
its columns, and it is sent to the projections onto these columns. The group `T` is written as the
group of upper triangular unitary matrices, as in `TauCeti.unitaryQuotientHomeomorph`. -/
def flagProjector (q : Frames ⧸ Diag) : ι → Herm :=
  Quotient.liftOn' q columnProjector fun U V h ↦ by
    rw [eq_comm, columnProjector_eq_iff, ← TauCeti.mem_comap_toUnits_upperTriangularGroup_iff,
      Unitary.star_eq_inv]
    exact QuotientGroup.leftRel_apply.1 h

/-- The projections of the class of `U` are the projections onto the columns of `U`. -/
@[simp]
theorem flagProjector_mk (U : Frames) :
    flagProjector (U : Frames ⧸ Diag) = columnProjector U := (rfl)

/-- The flag manifold `U(ι) ⧸ T` is embedded as a closed subset of the families of self-adjoint
matrices indexed by `ι` by the projections onto the lines of a flag. -/
theorem isClosedEmbedding_flagProjector :
    Topology.IsClosedEmbedding (flagProjector : Frames ⧸ Diag → ι → Herm) := by
  refine Continuous.isClosedEmbedding (continuous_columnProjector.quotient_liftOn' _) ?_
  intro q r h
  induction q using QuotientGroup.induction_on with | H U =>
  induction r using QuotientGroup.induction_on with | H V =>
  rw [flagProjector_mk, flagProjector_mk, eq_comm, columnProjector_eq_iff,
    ← TauCeti.mem_comap_toUnits_upperTriangularGroup_iff, Unitary.star_eq_inv] at h
  exact QuotientGroup.eq.2 h

end Flag

end Matrix.UnitaryGroup
