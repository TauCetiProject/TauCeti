/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Matrix.Compression
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scalar C⋆-matrices as operators on `EuclideanSpace`

`CStarMatrix.toEuclideanCLM` is the star algebra isomorphism between `CStarMatrix n n ℂ` and the
operators on `EuclideanSpace ℂ n`, through Mathlib's `Matrix.toEuclideanCLM`. It preserves norms
(`CStarMatrix.norm_toEuclideanCLM`), traces (`CStarMatrix.trace_toEuclideanCLM`), operator-range
dimensions (`CStarMatrix.finrank_range_toEuclideanCLM`), and the order
(`CStarMatrix.toEuclideanCLM_le_toEuclideanCLM_iff`), and sends the matrix product `x⋆y` to the
composition `x† ∘L y` of operators (`CStarMatrix.toEuclideanCLM_symm_adjoint_comp`), together with
the rank-one Gram identity `CStarMatrix.star_toEuclideanCLM_symm_rankOne_mul_self`.

For rectangular scalar matrices, `CStarMatrix.norm_ofMatrix_eq_l2_opNorm` identifies the norm of
`CStarMatrix` with the operator norm between Euclidean spaces, and
`CStarMatrix.norm_ofMatrix_le_iff_forall_sum_norm_sq_le` and
`CStarMatrix.norm_ofMatrix_le_iff_forall_norm_sum_le` test it on vectors. A scalar row or column
has its Euclidean norm (`CStarMatrix.norm_ofMatrix_replicateRow_ofLp`,
`CStarMatrix.norm_ofMatrix_replicateCol_ofLp`). The same bound as for vectors holds
when a scalar matrix acts on families of vectors of an inner product space
(`CStarMatrix.sum_norm_sum_smul_sq_le`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace CStarMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The star algebra isomorphism between `CStarMatrix n n ℂ` and the operators on
`EuclideanSpace ℂ n`, through `Matrix.toEuclideanCLM`. -/
def toEuclideanCLM : CStarMatrix n n ℂ ≃⋆ₐ[ℂ]
    (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  (ofMatrixStarAlgEquiv (n := n) (A := ℂ)).symm.trans Matrix.toEuclideanCLM

/-- `toEuclideanCLM` is `Matrix.toEuclideanCLM` on the underlying matrix. -/
theorem toEuclideanCLM_apply (x : CStarMatrix n n ℂ) :
    toEuclideanCLM x = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (ofMatrix.symm x) :=
  (rfl)

/-- `toEuclideanCLM.symm` is `Matrix.toEuclideanCLM.symm`, as a `CStarMatrix`. -/
theorem toEuclideanCLM_symm_apply (Z : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    toEuclideanCLM.symm Z = ofMatrix ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm Z) :=
  (rfl)

/-- The linear map underlying `CStarMatrix.toEuclideanCLM x` is
`Matrix.toEuclideanLin (ofMatrix.symm x)`. -/
theorem coe_toEuclideanCLM_eq_toEuclideanLin (x : CStarMatrix n n ℂ) :
    (toEuclideanCLM x).toLinearMap = Matrix.toEuclideanLin (ofMatrix.symm x) := by
  rw [toEuclideanCLM_apply, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]

/-- The dimension of the range of `CStarMatrix.toEuclideanCLM x` equals
`Matrix.rank (ofMatrix.symm x)`. -/
theorem finrank_range_toEuclideanCLM (x : CStarMatrix n n ℂ) :
    Module.finrank ℂ (LinearMap.range (toEuclideanCLM x).toLinearMap) =
      Matrix.rank (ofMatrix.symm x) := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- The entries of a matrix are the matrix coefficients of its operator in the standard basis. -/
theorem inner_single_toEuclideanCLM_single (x : CStarMatrix n n ℂ) (i j : n) :
    ⟪EuclideanSpace.single i 1, toEuclideanCLM x (EuclideanSpace.single j 1)⟫_ℂ = x i j := by
  simp [toEuclideanCLM_apply, EuclideanSpace.inner_single_left]

/-- The trace of the operator of a matrix is the trace of the matrix. -/
@[simp]
theorem trace_toEuclideanCLM (x : CStarMatrix n n ℂ) :
    LinearMap.trace ℂ _ (toEuclideanCLM x).toLinearMap = (ofMatrix.symm x).trace := by
  rw [toEuclideanCLM_apply, Matrix.trace_toEuclideanCLM]

/-- `toEuclideanCLM` preserves norms. -/
@[simp]
theorem norm_toEuclideanCLM (x : CStarMatrix n n ℂ) : ‖toEuclideanCLM x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map toEuclideanCLM toEuclideanCLM.injective x

/-- `toEuclideanCLM` preserves and reflects the order. -/
@[simp]
theorem toEuclideanCLM_le_toEuclideanCLM_iff {x y : CStarMatrix n n ℂ} :
    toEuclideanCLM x ≤ toEuclideanCLM y ↔ x ≤ y :=
  NonUnitalStarAlgHom.map_le_map_iff toEuclideanCLM toEuclideanCLM.injective

/-- `toEuclideanCLM` turns adjoints of operators into adjoints of matrices. -/
theorem toEuclideanCLM_symm_adjoint_comp (U W : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    toEuclideanCLM.symm (U.adjoint ∘L W) =
      star (toEuclideanCLM.symm U) * toEuclideanCLM.symm W := by
  rw [StarAlgEquiv.symm_apply_eq, map_mul, map_star, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]

/-- **Rank-one Gram identity** in `CStarMatrix`:
`star (rankOne ℂ η ξ) * rankOne ℂ η ξ = (‖η‖ ^ 2) • rankOne ℂ ξ ξ` under `toEuclideanCLM`. -/
theorem star_toEuclideanCLM_symm_rankOne_mul_self (η ξ : EuclideanSpace ℂ n) :
    star (toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ η ξ)) *
      toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ η ξ) =
      (‖η‖ ^ 2) • toEuclideanCLM.symm (InnerProductSpace.rankOne ℂ ξ ξ) := by
  refine EquivLike.injective toEuclideanCLM ?_
  rw [map_mul, map_star, ← algebraMap_smul ℂ (‖η‖ ^ 2), map_smul]
  simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne]

section Rectangular

variable {l m : Type*} [Fintype l] [Fintype m]

open scoped Matrix Matrix.Norms.L2Operator in
/-- The norm of a rectangular scalar matrix in `CStarMatrix` is its operator norm between Euclidean
spaces. -/
theorem norm_ofMatrix_eq_l2_opNorm [DecidableEq m] (α : Matrix l m ℂ) : ‖ofMatrix α‖ = ‖α‖ := by
  refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : (ofMatrix α).conjTranspose * ofMatrix α = ofMatrix (αᴴ * α) := by
    ext i j
    simp [mul_apply, Matrix.mul_apply]
  rw [← norm_conjTranspose_mul_self, h, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    ← Matrix.l2_opNorm_toEuclideanCLM, ← norm_toEuclideanCLM, toEuclideanCLM_apply,
    Equiv.symm_apply_apply]

/-- A rectangular scalar matrix `α` has norm at most `c` in `CStarMatrix` exactly when
`∑ i, |∑ j, α i j v j|² ≤ c² ∑ j, |v j|²` for every vector `v`. -/
theorem norm_ofMatrix_le_iff_forall_sum_norm_sq_le {α : Matrix l m ℂ} {c : ℝ} (hc : 0 ≤ c) :
    ‖ofMatrix α‖ ≤ c ↔
      ∀ v : m → ℂ, ∑ i, ‖∑ j, α i j * v j‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  classical
  rw [norm_ofMatrix_eq_l2_opNorm, Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hc,
    (WithLp.equiv 2 (m → ℂ)).forall_congr_left]
  refine forall_congr' fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- A rectangular scalar matrix `α` has norm at most `c` in `CStarMatrix` exactly when
`|∑ i j, w i α i j v j| ≤ c ‖w‖ ‖v‖` for all vectors `w` and `v`. -/
theorem norm_ofMatrix_le_iff_forall_norm_sum_le {α : Matrix l m ℂ} {c : ℝ} (hc : 0 ≤ c) :
    ‖ofMatrix α‖ ≤ c ↔ ∀ (w : EuclideanSpace ℂ l) (v : EuclideanSpace ℂ m),
      ‖∑ i, ∑ j, w i * v j * α i j‖ ≤ c * ‖w‖ * ‖v‖ := by
  rw [norm_ofMatrix_le_iff_forall_sum_norm_sq_le hc]
  let T (v : EuclideanSpace ℂ m) : EuclideanSpace ℂ l := WithLp.toLp 2 fun i => ∑ j, α i j * v j
  let S (w : EuclideanSpace ℂ l) : EuclideanSpace ℂ l := WithLp.toLp 2 fun i => star (w i)
  have hS (w : EuclideanSpace ℂ l) : ‖S w‖ = ‖w‖ := by simp [S, EuclideanSpace.norm_eq]
  have hT (w : EuclideanSpace ℂ l) (v : EuclideanSpace ℂ m) :
      ∑ i, ∑ j, w i * v j * α i j = ⟪S w, T v⟫_ℂ := by
    simp only [S, T, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply, star_star]
    ring
  refine ⟨fun h w v => ?_, fun h v => ?_⟩
  · have hv : ‖T v‖ ≤ c * ‖v‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      simpa [T, PiLp.norm_sq_eq_of_L2] using h v
    rw [hT]
    calc _ ≤ ‖S w‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (c * ‖v‖) := by rw [hS]; gcongr
      _ = _ := by ring
  · let v' : EuclideanSpace ℂ m := WithLp.toLp 2 v
    have hv : ‖T v'‖ ≤ c * ‖v'‖ := by
      rcases (norm_nonneg (T v')).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      have hSS : S (S (T v')) = T v' := by ext i; simp [S]
      have key := h (S (T v')) v'
      rw [hT, hSS, hS, inner_self_eq_norm_sq_to_K] at key
      refine le_of_mul_le_mul_left ?_ h0
      calc _ = ‖((‖T v'‖ : ℂ)) ^ 2‖ := by simp [sq]
        _ ≤ c * ‖T v'‖ * ‖v'‖ := key
        _ = _ := by ring
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow] at hv
    simpa [T, v', PiLp.norm_sq_eq_of_L2] using hv

/-- A scalar matrix with one row has the Euclidean norm of the row. This is
`CStarMatrix.norm_ofMatrix_replicateRow` for vectors of `EuclideanSpace`. -/
theorem norm_ofMatrix_replicateRow_ofLp {ι : Type*} [Unique ι] (w : EuclideanSpace ℂ m) :
    ‖ofMatrix (Matrix.replicateRow ι w.ofLp)‖ = ‖w‖ := by
  let v := (WithCStarModule.equiv ℂ (m → ℂ)).symm w.ofLp
  have h := norm_ofMatrix_replicateRow (ι := ι) v
  refine h.trans ?_
  rw [EuclideanSpace.norm_eq, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) ((norm_nonneg _).trans_eq h),
    WithCStarModule.norm_sq_eq_sum]
  simp [v]

/-- A scalar matrix with one column has the Euclidean norm of the column. -/
theorem norm_ofMatrix_replicateCol_ofLp {ι : Type*} [Unique ι] (v : EuclideanSpace ℂ m) :
    ‖ofMatrix (Matrix.replicateCol ι v.ofLp)‖ = ‖v‖ := by
  have h := norm_ofMatrix_replicateRow_ofLp (ι := ι)
    (WithLp.toLp 2 fun i => star (v i) : EuclideanSpace ℂ m)
  have hv : ‖(WithLp.toLp 2 fun i => star (v i) : EuclideanSpace ℂ m)‖ = ‖v‖ := by
    simp [EuclideanSpace.norm_eq]
  rw [← norm_conjTranspose, ← hv, ← h]
  congr 1

/-- A scalar matrix `α` acts on families `ξ` of vectors of an inner product space with norm at most
`‖α‖`: `∑ i, ‖∑ j, α i j • ξ j‖² ≤ ‖α‖² ∑ j, ‖ξ j‖²`. -/
theorem sum_norm_sum_smul_sq_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (α : Matrix l m ℂ) (ξ : m → K) :
    ∑ i, ‖∑ j, α i j • ξ j‖ ^ 2 ≤ ‖ofMatrix α‖ ^ 2 * ∑ j, ‖ξ j‖ ^ 2 := by
  -- Expand the vectors in an orthonormal basis `b` of their span and apply `α` to each coordinate.
  let V := Submodule.span ℂ (Set.range ξ)
  have : FiniteDimensional ℂ V := .span_of_finite ℂ (Set.finite_range ξ)
  let b := stdOrthonormalBasis ℂ V
  let η (j : m) : V := ⟨ξ j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hη (j : m) : ‖ξ j‖ = ‖η j‖ := rfl
  have hα (i : l) : ‖∑ j, α i j • ξ j‖ = ‖∑ j, α i j • η j‖ := by
    rw [← Submodule.norm_coe]
    simp [η]
  simp only [hη, hα, ← b.sum_sq_norm_inner_right, inner_sum, inner_smul_right]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := m)), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    (norm_ofMatrix_le_iff_forall_sum_norm_sq_le (norm_nonneg _)).1 le_rfl fun j => ⟪b a, η j⟫_ℂ

end Rectangular

end CStarMatrix
