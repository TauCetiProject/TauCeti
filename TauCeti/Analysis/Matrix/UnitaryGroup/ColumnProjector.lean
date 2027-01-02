/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The rank-one projections onto the columns of a unitary matrix

The columns `u₁, …, uₙ` of a unitary matrix `U` over `ℝ` or `ℂ` are an orthonormal basis, and
`Matrix.UnitaryGroup.columnProjector U i` is the orthogonal projection `uᵢ uᵢ⋆` onto the line
spanned by `uᵢ`, as an element of the real space of self-adjoint matrices. It is the conjugate
`U Eᵢᵢ U⋆` of a diagonal matrix unit. The family `columnProjector U` consists of the spectral
projections of every matrix `U diag(d) U⋆` with distinct `dᵢ`, and
`∑ᵢ dᵢ uᵢ uᵢ⋆ = U diag(d) U⋆` for every real vector `d`.

The projections do not change when the columns are multiplied by scalars of modulus one, and this
is their only redundancy: two unitary matrices have the same column projections exactly when
they differ by a diagonal unitary matrix on the right
(`Matrix.UnitaryGroup.columnProjector_eq_iff`). The projections therefore embed the flag manifold
`U(n) ⧸ T`, for the group `T` of diagonal unitary matrices, as a closed subset of the families of
`n` self-adjoint matrices (`Matrix.UnitaryGroup.isClosedEmbedding_flagProjector`).

## Main definitions

* `Matrix.UnitaryGroup.columnProjector`: the projection onto the line of the `i`-th column.
* `Matrix.UnitaryGroup.flagProjector`: the same projections, for a class in `U(n) ⧸ T`.

## Main results

* `Matrix.UnitaryGroup.coe_columnProjector`: the projection is the matrix `uᵢ uᵢ⋆`.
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

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

local notation "Herm" => selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)
local notation "Frames" => unitaryGroup (Fin n) 𝕜

/-- The orthogonal projection onto the line spanned by the `i`-th column of a unitary matrix `U`,
as a self-adjoint matrix. It is the conjugate by `U` of the `i`-th diagonal matrix unit. -/
def columnProjector (U : Frames) (i : Fin n) : Herm :=
  selfAdjointConj U (TauCeti.selfAdjointDiagonal (Pi.single i 1))

/-- The projection onto the `i`-th column is the conjugate of the `i`-th diagonal matrix unit. -/
theorem columnProjector_def (U : Frames) (i : Fin n) :
    columnProjector U i = selfAdjointConj U (TauCeti.selfAdjointDiagonal (Pi.single i 1)) := (rfl)

/-- The projection onto the `i`-th column `u` of a unitary matrix is the matrix `u u⋆`. -/
theorem coe_columnProjector (U : Frames) (i : Fin n) :
    (columnProjector U i : Matrix (Fin n) (Fin n) 𝕜) =
      vecMulVec ((U : Matrix (Fin n) (Fin n) 𝕜).col i)
        (star ((U : Matrix (Fin n) (Fin n) 𝕜).col i)) := by
  ext a b
  rw [columnProjector_def, coe_selfAdjointConj_apply, TauCeti.coe_selfAdjointDiagonal,
    Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, vecMulVec_apply, Pi.star_apply, col_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by simp [hj]]
  simp

/-- The entries of the projection onto the `i`-th column of a unitary matrix. -/
@[simp]
theorem coe_columnProjector_apply (U : Frames) (i a b : Fin n) :
    (columnProjector U i : Matrix (Fin n) (Fin n) 𝕜) a b =
      (U : Matrix (Fin n) (Fin n) 𝕜) a i * star ((U : Matrix (Fin n) (Fin n) 𝕜) b i) := by
  rw [coe_columnProjector, vecMulVec_apply, Pi.star_apply, col_apply, col_apply]

/-- Left multiplication of a unitary matrix by `W` conjugates its column projections by `W`. -/
theorem columnProjector_mul (W U : Frames) (i : Fin n) :
    columnProjector (W * U) i = selfAdjointConj W (columnProjector U i) :=
  selfAdjointConj_mul_apply W U _

/-- Right multiplication of a unitary matrix by a permutation matrix permutes its column
projections. -/
theorem columnProjector_mul_permutationUnitary (U : Frames) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    columnProjector (U * permutationUnitary σ) i = columnProjector U (σ i) := by
  have h (a : Fin n) : ((U * permutationUnitary σ : Frames) : Matrix (Fin n) (Fin n) 𝕜) a i =
      (U : Matrix (Fin n) (Fin n) 𝕜) a (σ i) := by
    rw [Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _) fun j _ hj ↦ ?_]
    · simp [coe_permutationUnitary_apply]
    · rw [coe_permutationUnitary_apply, ite_eq_right, mul_zero]
      rintro rfl
      simp at hj
  ext a b
  rw [coe_columnProjector_apply, coe_columnProjector_apply, h, h]

/-- The combination of the column projections of `U` with real coefficients `d` is
`U diag(d) U⋆`. -/
theorem sum_smul_columnProjector (U : Frames) (d : Fin n → ℝ) :
    ∑ i, d i • columnProjector U i = selfAdjointConj U (TauCeti.selfAdjointDiagonal d) := by
  simp_rw [columnProjector_def, ← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

/-- **Resolution of the identity**: the column projections of a unitary matrix sum to `1`. -/
theorem sum_coe_columnProjector (U : Frames) :
    ∑ i, (columnProjector U i : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  have h := congrArg Subtype.val (sum_smul_columnProjector U 1)
  simpa [← star_eq_conjTranspose] using h

/-- The column projections depend continuously on the unitary matrix. -/
theorem continuous_columnProjector :
    Continuous (columnProjector : Frames → Fin n → Herm) :=
  continuous_pi fun _ ↦ continuous_selfAdjointConj.comp (continuous_const.prodMk continuous_id)

/-- **The column projections determine the columns up to phases.** Two unitary matrices have the
same column projections exactly when their relative unitary matrix is diagonal. -/
theorem columnProjector_eq_iff (U V : Frames) :
    columnProjector U = columnProjector V ↔
      IsDiag ((star V * U : Frames) : Matrix (Fin n) (Fin n) 𝕜) := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hd : Function.Injective fun i : Fin n ↦ ((i : ℕ) : ℝ) :=
      Nat.cast_injective.comp Fin.val_injective
    rw [← selfAdjointConj_diagonal_eq_iff hd, ← sum_smul_columnProjector,
      ← sum_smul_columnProjector, h]
  · have hT : columnProjector (star V * U) i = TauCeti.selfAdjointDiagonal (Pi.single i 1) := by
      ext1
      rw [columnProjector_def, coe_selfAdjointConj_apply, TauCeti.coe_selfAdjointDiagonal,
        ← star_eq_conjTranspose, ← Unitary.conjStarAlgAut_apply (S := ℕ)]
      exact conjStarAlgAut_diagonal_eq_of_isDiag _ _ h
    calc columnProjector U i = columnProjector (V * (star V * U)) i := by
          rw [← mul_assoc, Unitary.mul_star_self, one_mul]
      _ = columnProjector V i := by rw [columnProjector_mul, hT, columnProjector_def]

section Flag

local notation "Diag" =>
  Subgroup.comap Unitary.toUnits (TauCeti.upperTriangularGroup (Fin n) 𝕜)

/-- The rank-one projections onto the lines of a complete flag. A class in the flag manifold
`U(n) ⧸ T`, for the group `T` of diagonal unitary matrices, is a unitary matrix up to the phases of
its columns, and it is sent to the projections onto these columns. The group `T` is written as the
group of upper triangular unitary matrices, as in `TauCeti.unitaryQuotientHomeomorph`. -/
def flagProjector (q : Frames ⧸ Diag) : Fin n → Herm :=
  Quotient.liftOn' q columnProjector fun U V h ↦ by
    rw [eq_comm, columnProjector_eq_iff, ← TauCeti.mem_comap_toUnits_upperTriangularGroup_iff,
      Unitary.star_eq_inv]
    exact QuotientGroup.leftRel_apply.1 h

/-- The projections of the class of `U` are the projections onto the columns of `U`. -/
@[simp]
theorem flagProjector_mk (U : Frames) :
    flagProjector (U : Frames ⧸ Diag) = columnProjector U := (rfl)

/-- The flag manifold `U(n) ⧸ T` is embedded as a closed subset of the families of `n`
self-adjoint matrices by the projections onto the lines of a flag. -/
theorem isClosedEmbedding_flagProjector :
    Topology.IsClosedEmbedding (flagProjector : Frames ⧸ Diag → Fin n → Herm) := by
  refine Continuous.isClosedEmbedding (continuous_columnProjector.quotient_liftOn' _) ?_
  intro q r h
  induction q using QuotientGroup.induction_on with | H U =>
  induction r using QuotientGroup.induction_on with | H V =>
  rw [flagProjector_mk, flagProjector_mk, eq_comm, columnProjector_eq_iff,
    ← TauCeti.mem_comap_toUnits_upperTriangularGroup_iff, Unitary.star_eq_inv] at h
  exact QuotientGroup.eq.2 h

end Flag

end Matrix.UnitaryGroup
