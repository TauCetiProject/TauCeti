/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The map of a matrix on Euclidean space

Two ingredients of a linear change of variables on `EuclideanSpace 𝕜 ι`.

Pulling the quadratic form `x ↦ ⟪x, B x⟫` of a square matrix `B` back along the linear map of a
rectangular matrix `A` gives the quadratic form of the congruent matrix `Aᴴ * B * A`. This is
the change-of-variables identity behind every computation of a quadratic statistic after a linear
transformation of the underlying vector.

The rank of a matrix is the rank of the linear map it induces, in both the `ℕ`-valued and the
`Cardinal`-valued sense; this is what lets a matrix-rank statement be read off an operator-rank
one. The kernel of the map of the conjugate transpose is the orthogonal complement of the span of
the columns.

Normal square matrices induce normal operators on Euclidean space.
The instance `Matrix.isStarNormal_toEuclideanLin` supplies this normality automatically
from `IsStarNormal A`.

An invertible square matrix induces not just a map but a continuous linear equivalence, whose
inverse is the map of the inverse matrix. That is the form a substitution needs: it supplies the
inverse substitution and, through `LinearMap.det_toLpLin`, the Jacobian.

Conversely, every continuous linear automorphism of Euclidean space is the map of an invertible
matrix. This correspondence is a group isomorphism, and the matrix depends continuously on the
automorphism.

A square matrix is unitary exactly when its continuous linear map preserves the inner product,
and a unitary matrix acts as a linear isometry equivalence of Euclidean space; every linear
isometry equivalence arises in this way.
The rows of a unitary matrix form an orthonormal basis, so the values of the quadratic form of a
matrix `A` on an orthonormal basis are the diagonal entries of a unitary conjugate of `A`; for a
diagonal matrix `diag(w)` the quadratic form `x ↦ ⟪x, diag(w) x⟫` is `x ↦ ∑ᵢ |xᵢ|² wᵢ`.

## Main results

* `Matrix.toEuclideanLin_symm_apply` — the entries of the matrix of a linear map between Euclidean
  spaces are its coordinates on the standard basis vectors;
* `Matrix.inner_toEuclideanLin_toEuclideanLin` — the quadratic form of `B` at `A x` is the
  quadratic form of `Aᴴ * B * A` at `x`;
* `Matrix.toEuclideanLinearIsometry` — a matrix with orthonormal columns as a linear isometry;
* `Matrix.inner_toEuclideanLin_toEuclideanLin_eq_star_dotProduct_mulVec` — the inner product
  `⟪A x, A y⟫` is the form of the column Gram matrix `Aᴴ * A` at `x` and `y`;
* `Matrix.toEuclideanLin_toLp_mem_span_image` — a vector supported on `s` is sent into the span of
  the columns indexed by `s`;
* `Matrix.inner_toEuclideanLin_toEuclideanLinearIsometry` — the form `y ↦ ⟪A y, y⟫` along that
  isometry is the same form of the compression `Sᴴ * A * S`;
* `Matrix.inner_toEuclideanLin_eq_sum` — for a real matrix, `⟪r, X d⟫ = ∑ⱼ (Xᵀ r)ⱼ dⱼ`;
* `Matrix.inner_toEuclideanLin_eq_sum_prod` — for a real matrix,
  `⟪v, A u⟫ = ∑_{(i, j)} vᵢ uⱼ Aᵢⱼ`;
* `Matrix.inner_toEuclideanLin_piLpExtendByZero` — the form `y ↦ ⟪A y, y⟫` (the conjugate of the
  quadratic form `⟪y, A y⟫`) at a vector extended by zero is the same form of the principal
  submatrix at the original vector;
* `TauCeti.inner_self_toEuclideanLin_diagonal_apply` — the quadratic form `⟪x, diag(w) x⟫` of
  `diag(w)` is `∑ᵢ |xᵢ|² wᵢ`; for real weights the real part of `⟪diag(w) x, x⟫` is the same sum
  (`Matrix.re_inner_toEuclideanLin_diagonal_apply_self`);
* `Matrix.mul_norm_sq_le_inner_toEuclideanCLM_diagonal`,
  `Matrix.inner_toEuclideanCLM_diagonal_le_mul_norm_sq` — a real diagonal operator whose entries
  lie in `[μ, K]` has quadratic form between `μ ‖v‖²` and `K ‖v‖²`;
* `Matrix.inner_toEuclideanLin_smul_one_inv` — the quadratic form of `(c I)⁻¹` is `‖x‖² / c`;
* `Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec` — for a real matrix `A`, the form
  `⟪A x, x⟫` on Euclidean space is the coordinate dot product `xᵀAx`;
* `Matrix.innerSL_toLp_row_apply` — the inner product with the row `W j` of a real matrix is the
  `j`-th coordinate of `W *ᵥ y`;
* `Matrix.exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner` — the values of the quadratic
  form of `A` on an orthonormal basis are the diagonal entries of a unitary conjugate `U A Uᴴ`;
* `Matrix.mulVec_injective_of_mul_sum_norm_sq_le` — a matrix with `c ‖v‖² ≤ a ‖Av‖²` for every
  `v`, where `c > 0`, is injective;
* `Matrix.toEuclideanLin_submatrix_apply`, `Matrix.toEuclideanLin_eq_toEuclideanLin_submatrix` —
  the coordinates of a product with a matrix of selected rows, and `Xb = X_s b_s` for `b`
  vanishing outside `s`, with `X_s` the restriction of `X` to the columns in `s`;
* `Matrix.rank_eq_finrank_range_toEuclideanLin`, `Matrix.rank_coe_toEuclideanCLM` — the matrix
  rank is the dimension of the range of the induced map, and the `LinearMap.rank` of the induced
  continuous linear map;
* `Matrix.toEuclideanLin_conjTranspose_mul`, `Matrix.toEuclideanLin_mul_conjTranspose` —
  adjoint-composition bridges for `toEuclideanLin`;
* `Matrix.trace_adjoint_comp_toEuclideanLin` — operator trace of
  `A.toEuclideanLin† ∘ₗ B.toEuclideanLin` equals `(Aᴴ * B).trace`;
* `Matrix.ker_toEuclideanLin_conjTranspose` — the kernel of the map of `Aᴴ` is the orthogonal
  complement of the span of the columns of `A`;
* `Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM` — a matrix is unitary exactly when its
  Euclidean operator preserves the inner product;
* `Matrix.adjoint_toEuclideanCLM`, `Matrix.det_toEuclideanCLM`, `Matrix.trace_toEuclideanCLM`:
  the adjoint, the determinant and the trace of the induced continuous linear map are those of
  the conjugate transpose and of the matrix;
* `Matrix.isSymmetric_toEuclideanCLM_diagonal` — a real diagonal operator is symmetric;
* `Matrix.adjoint_toContinuousLinearMap_toEuclideanLin` — the same adjoint for a rectangular `A`,
  and `Matrix.smul_one_add_adjoint_comp_eq_toEuclideanCLM` — `α • 1 + A† A` as a matrix map;
* `Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose` — the sesquilinear form of `A * B * Aᴴ`
  at `x, y` is that of `B` at `Aᴴ x, Aᴴ y`;
* `Matrix.inner_toEuclideanCLM_left_of_conjTranspose_eq_neg`,
  `Matrix.re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg` — a skew-Hermitian matrix
  acts by a skew-adjoint operator, whose quadratic form has zero real part;
* `Matrix.UnitaryGroup.toLinearIsometryEquiv` — the group isomorphism from the unitary group to
  the linear isometry group of Euclidean space, acting as the matrix does
  (`Matrix.UnitaryGroup.toLinearIsometryEquiv_apply`); it preserves determinants
  (`Matrix.UnitaryGroup.det_toLinearIsometryEquiv`) and is continuous, with continuous inverse
  isometries, for the operator-norm topology
  (`Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv`,
  `Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_symm`), hence at each fixed vector
  (`Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_apply`), and its action on the unit
  sphere is jointly continuous
  (`Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere`);
* `Matrix.UnitaryGroup.ofLinearIsometryEquiv` — the inverse group isomorphism, taking a linear
  isometry of Euclidean space to its unitary matrix
  (`Matrix.UnitaryGroup.symm_toLinearIsometryEquiv`), with entries
  `Matrix.UnitaryGroup.ofLinearIsometryEquiv_apply`, continuous in families
  (`Matrix.UnitaryGroup.continuous_ofLinearIsometryEquiv`);
* the actions of the unitary and special unitary groups on the unit sphere of Euclidean space by
  matrix-vector multiplication (`Matrix.UnitaryGroup.coe_smul_unitSphere`,
  `Matrix.coe_specialUnitaryGroup_smul_unitSphere`), which are jointly continuous;
* `Matrix.toEuclideanCLM_symm_rankOne` — the matrix of the rank-one operator
  `z ↦ ⟪y, z⟫ • x` is the outer product `x yᴴ`;
* `Matrix.toEuclideanCLM_apply_apply`, `Matrix.toEuclideanLin_single_basisFun`,
  `Matrix.toEuclideanCLM_single_basisFun` — the coordinate and matrix-unit formulas for the
  continuous linear map of a matrix, whose columns have squared norms
  `Matrix.norm_toEuclideanCLM_single_sq`, and which depends continuously on the matrix
  (`Matrix.continuous_toEuclideanCLM`) and conversely (`Matrix.continuous_toEuclideanCLM_symm`);
* `Matrix.iInf_norm_toEuclideanLin_smul`, `Matrix.iSup_norm_toEuclideanLin_smul` — scaling a
  matrix by `c` scales its smallest and largest stretch `inf_{u ∈ K} ‖A u‖` and
  `sup_{u ∈ K} ‖A u‖` on a set `K` by `‖c‖`;
* `Matrix.applyEuclideanCLM` — evaluation `A ↦ A v` of matrices at a fixed vector, as a
  continuous linear map to Euclidean space;
* `TauCeti.euclideanEntryCLM` — the entry `(T e_j)_i` of an operator `T` on Euclidean space, as
  a continuous linear functional of `T`, which reads off the matrix entries of
  `Matrix.toEuclideanCLM` (`TauCeti.euclideanEntryCLM_toEuclideanCLM`,
  `TauCeti.euclideanEntryCLM_comp_toEuclideanCLM`);
* `Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply` — the map of an invertible
  matrix undoes the map of its inverse;
* `Matrix.toEuclideanCLE` — the continuous linear equivalence of an invertible matrix, with its
  `apply`, `symm_apply`, coercion and determinant lemmas;
* `Matrix.GeneralLinearGroup.ofEuclideanCLE` — the group isomorphism taking a continuous linear
  automorphism to its invertible matrix, inverse to `Matrix.toEuclideanCLE`; both directions are
  continuous in families
  (`Matrix.GeneralLinearGroup.continuous_ofEuclideanCLE`,
  `Matrix.GeneralLinearGroup.continuous_toEuclideanCLE`);
* `TauCeti.matrixUnitaryContinuousMulEquivEuclidean` — topological group isomorphism induced by
  `Matrix.toEuclideanCLM` identifying unitary matrices with unitary operators on
  `EuclideanSpace 𝕜 ι`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- The inverse Euclidean matrix equivalence gives the coordinate matrix in the standard
orthonormal basis. -/
theorem toEuclideanCLM_symm_eq_toMatrix {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (f : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm f =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι 𝕜).toBasis
        (EuclideanSpace.basisFun ι 𝕜).toBasis f.toLinearMap := by
  apply Matrix.toEuclideanLin.injective
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, StarAlgEquiv.apply_symm_apply,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- The matrix of a continuous linear map has entries given by its action on coordinate units. -/
@[simp] theorem toEuclideanCLM_symm_apply_single {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (T : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (i j : ι) :
    (Matrix.toEuclideanCLM (𝕜 := 𝕜)).symm T i j = T (EuclideanSpace.single j 1) i := by
  rw [toEuclideanCLM_symm_eq_toMatrix, LinearMap.toMatrix_apply]
  simp

end ContinuousLinearMap

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (𝕜) in
/-- The `(i, j)` entry `(T e_j)_i` of an operator `T` on `EuclideanSpace 𝕜 ι`, as a continuous
linear functional of `T`. -/
noncomputable def euclideanEntryCLM (i j : ι) :
    (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →L[𝕜] 𝕜 :=
  (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace.single j 1))

@[simp]
theorem euclideanEntryCLM_apply (i j : ι) (T : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :
    euclideanEntryCLM 𝕜 i j T = T (EuclideanSpace.single j 1) i := by
  simp [euclideanEntryCLM]

/-- The entry functional reads off the entries of the operator of a matrix. -/
theorem euclideanEntryCLM_toEuclideanCLM (i j : ι) (A : Matrix ι ι 𝕜) :
    euclideanEntryCLM 𝕜 i j (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A) = A i j := by
  simp

/-- The entries of `T ∘L A`, for the operator of a matrix `A`, are `∑ₖ Tᵢₖ Aₖⱼ`. -/
theorem euclideanEntryCLM_comp_toEuclideanCLM (i j : ι)
    (T : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (A : Matrix ι ι 𝕜) :
    euclideanEntryCLM 𝕜 i j (T ∘L Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) A) =
      ∑ k, euclideanEntryCLM 𝕜 i k T * A k j := by
  obtain ⟨B, rfl⟩ : ∃ B, Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) B = T :=
    ⟨_, StarAlgEquiv.apply_symm_apply _ T⟩
  rw [← ContinuousLinearMap.mul_def, ← map_mul]
  simp only [euclideanEntryCLM_toEuclideanCLM, Matrix.mul_apply]

end TauCeti

namespace Matrix

section applyEuclideanCLM

variable {κ ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Evaluation `A ↦ A v` of matrices at a fixed vector `v`, as a continuous linear map to
`EuclideanSpace 𝕜 κ`. -/
def applyEuclideanCLM (v : ι → 𝕜) : Matrix κ ι 𝕜 →L[𝕜] EuclideanSpace 𝕜 κ where
  toFun A := WithLp.toLp 2 (A *ᵥ v)
  map_add' A B := by rw [add_mulVec, WithLp.toLp_add]
  map_smul' c A := by rw [smul_mulVec, WithLp.toLp_smul, RingHom.id_apply]
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)

@[simp]
theorem applyEuclideanCLM_apply (v : ι → 𝕜) (A : Matrix κ ι 𝕜) :
    applyEuclideanCLM v A = WithLp.toLp 2 (A *ᵥ v) :=
  (rfl)

end applyEuclideanCLM

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The coordinates of a rectangular matrix operator on a scalar coordinate vector. -/
@[simp] theorem toEuclideanLin_apply_single_apply (A : Matrix κ ι 𝕜) (i : ι) (k : κ) (a : 𝕜) :
    toEuclideanLin A (EuclideanSpace.single i a) k = A k i * a := by
  simp [toEuclideanLin, toLpLin_apply]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The `(k, i)` entry of the matrix of a linear map between Euclidean spaces is the `k`-th
coordinate of its value on the `i`-th standard basis vector. -/
@[simp] theorem toEuclideanLin_symm_apply (f : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 κ)
    (k : κ) (i : ι) :
    toEuclideanLin.symm f k i = f (EuclideanSpace.single i 1) k := by
  rw [← mul_one (toEuclideanLin.symm f k i), ← toEuclideanLin_apply_single_apply,
    LinearEquiv.apply_symm_apply]

/-- Pulling the quadratic form of `B` back along the linear map of `A` gives the quadratic form
of the congruent matrix `Aᴴ * B * A`. -/
theorem inner_toEuclideanLin_toEuclideanLin (A : Matrix κ ι 𝕜) (B : Matrix κ κ 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin (A.toEuclideanLin x)⟫_𝕜 =
      ⟪x, (Aᴴ * B * A).toEuclideanLin x⟫_𝕜 := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

omit [DecidableEq κ] in
/-- The inner product of the images of two vectors under `A` is the form of the column Gram matrix
`Aᴴ * A` at the two vectors. -/
theorem inner_toEuclideanLin_toEuclideanLin_eq_star_dotProduct_mulVec (A : Matrix κ ι 𝕜)
    (x y : EuclideanSpace 𝕜 ι) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ y.ofLp := by
  classical
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp [toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq κ] in
/-- A vector supported on `s` is sent by `B` into the span of the columns of `B` indexed
by `s`. -/
theorem toEuclideanLin_toLp_mem_span_image (B : Matrix κ ι 𝕜) {s : Finset ι} {x : ι → 𝕜}
    (hx : ∀ v ∉ s, x v = 0) :
    B.toEuclideanLin (WithLp.toLp 2 x) ∈ Submodule.span 𝕜
      (s.image fun v ↦ B.toEuclideanLin (EuclideanSpace.basisFun ι 𝕜 v) : Set _) := by
  rw [← (EuclideanSpace.basisFun ι 𝕜).sum_repr (WithLp.toLp 2 x), map_sum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  rw [map_smul]
  by_cases hv : v ∈ s
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)))
  · simp [hx v hv]

/-- For a real matrix `X`, the inner product `⟪r, X d⟫` is `∑ⱼ (Xᵀ r)ⱼ dⱼ`: the `j`-th
coordinate of `Xᵀ r` is the inner product of `r` with the `j`-th column of `X`. -/
theorem inner_toEuclideanLin_eq_sum (X : Matrix κ ι ℝ) (r : EuclideanSpace ℝ κ)
    (d : EuclideanSpace ℝ ι) :
    ⟪r, X.toEuclideanLin d⟫_ℝ = ∑ j, Xᵀ.toEuclideanLin r j * d j := by
  rw [← LinearMap.adjoint_inner_left, ← conjTranspose_eq_transpose_of_trivial,
    ← toEuclideanLin_conjTranspose_eq_adjoint]
  simp [PiLp.inner_apply, mul_comm]

omit [DecidableEq κ] in
/-- The bilinear form `(u, v) ↦ ⟪v, A u⟫` of a real matrix pairs its entries with the products
`vᵢ uⱼ`, as one sum over the index pairs. Compare `Matrix.inner_toEuclideanLin_eq_sum`, which
sums over columns only. -/
theorem inner_toEuclideanLin_eq_sum_prod (A : Matrix κ ι ℝ) (u : EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ κ) :
    ⟪v, A.toEuclideanLin u⟫_ℝ = ∑ q : κ × ι, v q.1 * u q.2 * A q.1 q.2 := by
  simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum,
    mul_comm, mul_assoc]

/-- The form `y ↦ ⟪A y, y⟫`, the conjugate of the quadratic form `⟪y, A y⟫`, at a vector extended
by zero along `f` is the same form of the principal submatrix `A.submatrix f f` at the original
vector. -/
theorem inner_toEuclideanLin_piLpExtendByZero (A : Matrix κ κ 𝕜) (f : ι ↪ κ)
    (x : EuclideanSpace 𝕜 ι) :
    ⟪A.toEuclideanLin (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f x),
        LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f x⟫_𝕜 =
      ⟪(A.submatrix f f).toEuclideanLin x, x⟫_𝕜 := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply',
    LinearIsometry.sum_mul_piLpExtendByZero]
  rw [funext (LinearIsometry.piLpExtendByZero_apply_ofLp 2 𝕜 𝕜 f x),
    mulVec_extend_zero f.injective]
  have h := submatrix_mulVec_equiv (A.submatrix id f) x.ofLp f (Equiv.refl ι)
  simp only [submatrix_submatrix, Function.id_comp, Equiv.coe_refl, Function.comp_id,
    Equiv.refl_symm] at h
  simp only [h, Function.comp_apply]

/-- The quadratic form `x ↦ ⟪x, diag(w) x⟫` of the diagonal operator `diag(w)` on Euclidean space
is `x ↦ ∑ᵢ |xᵢ|² wᵢ`. -/
theorem _root_.TauCeti.inner_self_toEuclideanLin_diagonal_apply (w : ι → 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    ⟪x, toEuclideanLin (diagonal w) x⟫_𝕜 = ∑ i, (‖x i‖ : 𝕜) ^ 2 * w i := by
  simp only [toLpLin_apply, PiLp.inner_apply, mulVec_diagonal, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, RCLike.mul_conj, mul_comm]

/-- The quadratic form of the inverse of the scalar matrix `c I` is `x ↦ ‖x‖² / c`. This holds
for every scalar `c`, since both sides vanish at `c = 0`. -/
theorem inner_toEuclideanLin_smul_one_inv (c : 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ⟪x, (c • (1 : Matrix ι ι 𝕜))⁻¹.toEuclideanLin x⟫_𝕜 = (‖x‖ : 𝕜) ^ 2 / c := by
  rw [nonsing_inv_smul, inv_one, map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K, div_eq_inv_mul]

/-- For real weights `w`, the real part of `⟪diag(w) x, x⟫`, with the operator in the first slot
of the inner product, is `∑ᵢ |xᵢ|² wᵢ`. It agrees with the real part of the quadratic form
`⟪x, diag(w) x⟫`, since the two inner products are complex conjugates. -/
theorem re_inner_toEuclideanLin_diagonal_apply_self (w : ι → ℝ) (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪toEuclideanLin (diagonal fun i ↦ (w i : 𝕜)) x, x⟫_𝕜 = ∑ i, ‖x i‖ ^ 2 * w i := by
  rw [inner_re_symm]
  simp only [TauCeti.inner_self_toEuclideanLin_diagonal_apply, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, ← RCLike.ofReal_sum, RCLike.ofReal_re]

/-- The real quadratic form `⟪diag(d) v, v⟫` of a real diagonal operator is `∑ᵢ dᵢ vᵢ²`. -/
private theorem real_inner_toEuclideanCLM_diagonal_apply_self (d : ι → ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪toEuclideanCLM (𝕜 := ℝ) (diagonal d) v, v⟫_ℝ = ∑ i, d i * v i ^ 2 := by
  rw [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin]
  simpa [mul_comm] using re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d v

/-- A real diagonal operator whose entries are at least `μ` has quadratic form at least
`μ ‖v‖²`. -/
theorem mul_norm_sq_le_inner_toEuclideanCLM_diagonal {d : ι → ℝ} {μ : ℝ} (h : ∀ i, μ ≤ d i)
    (v : EuclideanSpace ℝ ι) :
    μ * ‖v‖ ^ 2 ≤ ⟪toEuclideanCLM (𝕜 := ℝ) (diagonal d) v, v⟫_ℝ := by
  rw [real_inner_toEuclideanCLM_diagonal_apply_self, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  gcongr with i; exact h i

/-- A real diagonal operator whose entries are at most `K` has quadratic form at most `K ‖v‖²`. -/
theorem inner_toEuclideanCLM_diagonal_le_mul_norm_sq {d : ι → ℝ} {K : ℝ} (h : ∀ i, d i ≤ K)
    (v : EuclideanSpace ℝ ι) :
    ⟪toEuclideanCLM (𝕜 := ℝ) (diagonal d) v, v⟫_ℝ ≤ K * ‖v‖ ^ 2 := by
  rw [real_inner_toEuclideanCLM_diagonal_apply_self, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  gcongr with i; exact h i

/-- The real quadratic form `⟪A x, x⟫` of a real square matrix `A` on Euclidean space, read on
coordinates, is the dot product `xᵀAx`. -/
theorem inner_toEuclideanLin_toLp_eq_dotProduct_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ⟪toEuclideanLin A (WithLp.toLp 2 x), WithLp.toLp 2 x⟫_ℝ = x ⬝ᵥ (A *ᵥ x) := by
  simp [EuclideanSpace.inner_toLp_toLp]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The inner product on Euclidean space with the row `W j` of a real matrix is the `j`-th
coordinate of `W *ᵥ y`. -/
theorem innerSL_toLp_row_apply (W : Matrix κ ι ℝ) (j : κ) (y : EuclideanSpace ℝ ι) :
    innerSL ℝ (WithLp.toLp 2 (W j)) y = (W *ᵥ y.ofLp) j := by
  simp [mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The real part of the Euclidean quadratic form of a matrix agrees with the real part of
its coordinate star-dot-product form. -/
theorem re_inner_toEuclideanLin_self_eq_re_star_dotProduct_mulVec (A : Matrix ι ι 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪A.toEuclideanLin x, x⟫_𝕜 = RCLike.re (star x.ofLp ⬝ᵥ A *ᵥ x.ofLp) := by
  rw [inner_re_symm, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply]
  simp [dotProduct_comm]

/-- An orthonormal basis `e` of `EuclideanSpace 𝕜 ι` gives a unitary matrix `U`, whose rows are
the conjugates of the vectors `e k`, such that the diagonal entries of `U A Uᴴ` are the values
`⟪e k, A (e k)⟫` of the quadratic form of `A` on the basis vectors. -/
theorem exists_mem_unitaryGroup_mul_mul_star_apply_self_eq_inner (A : Matrix ι ι 𝕜)
    (e : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) :
    ∃ U ∈ unitaryGroup ι 𝕜, ∀ k, (U * A * star U) k k = ⟪e k, toEuclideanLin A (e k)⟫_𝕜 := by
  refine ⟨star ((EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix e.toBasis),
    Unitary.star_mem ((EuclideanSpace.basisFun ι 𝕜).toMatrix_orthonormalBasis_mem_unitary e),
    fun k ↦ ?_⟩
  simp only [star_star, Matrix.mul_apply, Matrix.star_apply, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr,
    toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply', mulVec, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.star_def]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- The Euclidean linear map of a matrix is injective exactly when its matrix-vector
multiplication map is injective. -/
theorem injective_toEuclideanLin_iff (A : Matrix κ ι 𝕜) :
    Function.Injective (toEuclideanLin A) ↔ Function.Injective A.mulVec := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa using congrArg WithLp.ofLp (@h (WithLp.toLp 2 x) (WithLp.toLp 2 y) (by simp [hxy]))
  · exact WithLp.ofLp_injective 2 (h (by simpa using congrArg WithLp.ofLp hxy))

omit [DecidableEq ι] [DecidableEq κ] in
/-- A matrix `A` with `c ‖v‖² ≤ a ‖Av‖²` for every `v`, where `c > 0`, is injective. For `a = 1`
this is a lower bound on the smallest eigenvalue of `AᴴA`. -/
theorem mulVec_injective_of_mul_sum_norm_sq_le {A : Matrix κ ι 𝕜} {a c : ℝ}
    (hc : 0 < c) (h : ∀ v : ι → 𝕜, c * ∑ k, ‖v k‖ ^ 2 ≤ a * ∑ i, ‖(A *ᵥ v) i‖ ^ 2) :
    Function.Injective A.mulVec := by
  intro v w hvw
  have h0 := h (v - w)
  rw [mulVec_sub, sub_eq_zero.2 hvw] at h0
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at h0
  have hsum : ∑ k, ‖(v - w) k‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).1 hsum k (Finset.mem_univ k)
  rwa [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at hk

omit [Fintype κ] [DecidableEq κ] in
/-- The `k`-th coordinate of the product with a matrix of selected rows `f k` of `A` is the
`f k`-th coordinate of the product with `A`. -/
theorem toEuclideanLin_submatrix_apply {μ : Type*} (A : Matrix μ ι 𝕜) (f : κ → μ)
    (v : EuclideanSpace 𝕜 ι) (k : κ) :
    toEuclideanLin (A.submatrix f id) v k = toEuclideanLin A v (f k) := by
  simp only [toLpLin_apply, WithLp.ofLp_toLp, submatrix_id_mulVec, Function.comp_apply]

omit [Fintype κ] [DecidableEq κ] in
/-- For `b` vanishing outside `s`, `Xb = X_s b_s`, with `X_s` the restriction of `X` to the columns
in `s` and `b_s` the restriction of `b` to `s`. -/
theorem toEuclideanLin_eq_toEuclideanLin_submatrix (X : Matrix κ ι 𝕜) {s : Finset ι}
    {b : EuclideanSpace 𝕜 ι} (hb : ∀ j ∉ s, b j = 0) :
    toEuclideanLin X b =
      toEuclideanLin (X.submatrix id (Subtype.val : s → ι)) (WithLp.toLp 2 fun k : s ↦ b k) := by
  let f := Function.Embedding.subtype (· ∈ s)
  have h : b ∈ Set.range (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f) := by
    rw [LinearIsometry.range_piLpExtendByZero]
    simpa [f] using hb
  obtain ⟨x, rfl⟩ := h
  rw [toLpLin_apply, toLpLin_apply,
    funext (LinearIsometry.piLpExtendByZero_apply_ofLp 2 𝕜 𝕜 f x), mulVec_extend_zero f.injective]
  simp [f]

omit [Fintype κ] [DecidableEq κ] in
/-- The linear map of a matrix between `ℓᵖ` and `ℓ^q` coordinate spaces is surjective exactly when
its matrix-vector multiplication map is surjective. -/
theorem surjective_toLpLin_iff {R : Type*} [CommRing R] (p q : ENNReal) (A : Matrix κ ι R) :
    Function.Surjective (toLpLin p q A) ↔ Function.Surjective A.mulVec := by
  have h : ⇑(toLpLin p q A) =
      (WithLp.equiv q (κ → R)).symm ∘ A.mulVec ∘ WithLp.equiv p (ι → R) :=
    funext fun v ↦ by simp [toLpLin_apply]
  rw [h, Equiv.comp_surjective, Equiv.surjective_comp]

omit [Fintype κ] [DecidableEq κ] in
/-- The rank of a matrix is the dimension of the range of the linear map it induces on Euclidean
space. -/
theorem rank_eq_finrank_range_toEuclideanLin (A : Matrix κ ι 𝕜) :
    A.rank = Module.finrank 𝕜 (LinearMap.range (toEuclideanLin A)) := by
  -- `toEuclideanLin` is by definition the `arrowCongr` of `toLin'` with the `WithLp` equivalences,
  -- and `toLin'` is `mulVecLin`
  have h : toEuclideanLin A = (WithLp.linearEquiv 2 𝕜 (κ → 𝕜)).symm.toLinearMap ∘ₗ
      A.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap := rfl
  rw [h, LinearMap.range_comp, LinearEquiv.range_comp, LinearEquiv.finrank_map_eq,
    Matrix.finrank_range_mulVecLin]

omit [Fintype ι] [DecidableEq ι] in
/-- The kernel of the map of the conjugate transpose of a matrix is the orthogonal complement of
the span of the columns of the matrix. -/
theorem ker_toEuclideanLin_conjTranspose (A : Matrix κ ι 𝕜) :
    LinearMap.ker (toEuclideanLin Aᴴ) =
      (Submodule.span 𝕜 (Set.range fun j ↦ WithLp.toLp 2 fun i ↦ A i j))ᗮ := by
  ext x
  -- A vector is orthogonal to a span exactly when it is orthogonal to each spanning column.
  rw [LinearMap.mem_ker, ← Submodule.span_singleton_le_iff_mem, ← Submodule.isOrtho_iff_le,
    Submodule.isOrtho_comm, Submodule.isOrtho_span]
  simp only [Set.forall_mem_range, Set.mem_singleton_iff, forall_eq]
  simp [WithLp.ext_iff, funext_iff, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct,
    mul_comm]

/-- The `Cardinal`-valued rank of the continuous linear map of a square matrix is its matrix rank.
This is the bridge that turns an operator-rank statement into a matrix-rank one. -/
theorem rank_coe_toEuclideanCLM (A : Matrix ι ι 𝕜) :
    LinearMap.rank
        (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) =
      A.rank := by
  rw [LinearMap.rank, coe_toEuclideanCLM_eq_toEuclideanLin, ← Module.finrank_eq_rank,
    rank_eq_finrank_range_toEuclideanLin]

section MultiplicationAndTrace

omit [DecidableEq ι] [DecidableEq κ] in
/-- Multiplying on the left by `Aᴴ` corresponds under `Matrix.toEuclideanLin` to composing with
`LinearMap.adjoint A.toEuclideanLin`. -/
theorem toEuclideanLin_conjTranspose_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    (Aᴴ * B).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  classical
  rw [toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Multiplying on the right by `Bᴴ` corresponds under `Matrix.toEuclideanLin` to composing with
`LinearMap.adjoint B.toEuclideanLin` on the right. -/
theorem toEuclideanLin_mul_conjTranspose {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) :
    (A * Bᴴ).toEuclideanLin = A.toEuclideanLin ∘ₗ LinearMap.adjoint B.toEuclideanLin := by
  classical
  rw [toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint]

omit [DecidableEq κ] in
/-- A matrix `S` with orthonormal columns, `Sᴴ * S = 1`, acts on Euclidean space as a linear
isometry. -/
noncomputable def toEuclideanLinearIsometry {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1) :
    EuclideanSpace 𝕜 ι →ₗᵢ[𝕜] EuclideanSpace 𝕜 κ :=
  S.toEuclideanLin.isometryOfInner fun x y ↦ by
    classical
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
      ← toEuclideanLin_conjTranspose_mul, hS]
    simp [toEuclideanLin]

omit [DecidableEq κ] in
/-- The linear isometry of a matrix with orthonormal columns is its Euclidean linear map. -/
@[simp]
theorem coe_toEuclideanLinearIsometry {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1) :
    ⇑(toEuclideanLinearIsometry hS) = S.toEuclideanLin :=
  LinearMap.coe_isometryOfInner _ _

omit [DecidableEq κ] in
/-- The linear map underlying the linear isometry of a matrix with orthonormal columns is its
Euclidean linear map. -/
@[simp]
theorem toEuclideanLinearIsometry_toLinearMap {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1) :
    (toEuclideanLinearIsometry hS).toLinearMap = S.toEuclideanLin :=
  LinearMap.isometryOfInner_toLinearMap _ _

omit [DecidableEq κ] in
/-- A matrix `S` with orthonormal columns, `Sᴴ * S = 1`, preserves the Euclidean norm:
`‖S v‖ = ‖v‖`. -/
theorem norm_toLp_mulVec_of_conjTranspose_mul_self {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1)
    (v : ι → 𝕜) : ‖WithLp.toLp 2 (S *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
  simpa using (toEuclideanLinearIsometry hS).norm_map (WithLp.toLp 2 v)

omit [DecidableEq κ] in
/-- Left multiplication by a matrix `S` with orthonormal columns, `Sᴴ * S = 1`, preserves the
Euclidean norm of every column: `‖(S * A).col j‖ = ‖A.col j‖`. -/
theorem norm_toLp_col_mul_of_conjTranspose_mul_self {μ : Type*} {S : Matrix κ ι 𝕜}
    (hS : Sᴴ * S = 1) (A : Matrix ι μ 𝕜) (j : μ) :
    ‖WithLp.toLp 2 ((S * A).col j)‖ = ‖WithLp.toLp 2 (A.col j)‖ := by
  rw [col_mul_eq_mulVec_col, norm_toLp_mulVec_of_conjTranspose_mul_self hS]

/-- The form `y ↦ ⟪A y, y⟫` at the image of `x` under the linear isometry of a matrix `S` with
orthonormal columns is the same form of the compression `Sᴴ * A * S` at `x`. -/
theorem inner_toEuclideanLin_toEuclideanLinearIsometry {S : Matrix κ ι 𝕜} (hS : Sᴴ * S = 1)
    (A : Matrix κ κ 𝕜) (x : EuclideanSpace 𝕜 ι) :
    ⟪A.toEuclideanLin (toEuclideanLinearIsometry hS x), toEuclideanLinearIsometry hS x⟫_𝕜 =
      ⟪(Sᴴ * A * S).toEuclideanLin x, x⟫_𝕜 := by
  rw [coe_toEuclideanLinearIsometry, ← inner_conj_symm, inner_toEuclideanLin_toEuclideanLin,
    inner_conj_symm]

omit [DecidableEq κ] in
/-- The Hilbert–Schmidt operator trace pairing `tr (A† B)` of `A.toEuclideanLin` and
`B.toEuclideanLin` equals the matrix trace `(Aᴴ * B).trace`. -/
theorem trace_adjoint_comp_toEuclideanLin (A B : Matrix κ ι 𝕜) :
    LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι)
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ B.toEuclideanLin) =
      (Aᴴ * B).trace := by
  rw [← toEuclideanLin_conjTranspose_mul, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]

end MultiplicationAndTrace

/-- The continuous linear map of a matrix acts as its Euclidean linear map. -/
@[simp]
theorem toEuclideanCLM_apply (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) :
    toEuclideanCLM (𝕜 := 𝕜) A x = toEuclideanLin A x := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]

/-- The coordinates of the image of a vector under the continuous linear map of a matrix. -/
theorem toEuclideanCLM_apply_apply (A : Matrix ι ι 𝕜) (x : EuclideanSpace 𝕜 ι) (i : ι) :
    toEuclideanCLM (𝕜 := 𝕜) A x i = ∑ j, A i j * x j := by
  simp [mulVec, dotProduct]

/-- The matrix of the rank-one operator `z ↦ ⟪y, z⟫ • x` on Euclidean space is the outer product
`x yᴴ`. -/
theorem toEuclideanCLM_symm_rankOne (x y : EuclideanSpace 𝕜 ι) :
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm (InnerProductSpace.rankOne 𝕜 x y) =
      vecMulVec x.ofLp (star y.ofLp) := by
  rw [StarAlgEquiv.symm_apply_eq]
  apply ContinuousLinearMap.coe_injective
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, ← InnerProductSpace.symm_toEuclideanLin_rankOne,
    LinearEquiv.apply_symm_apply]

/-- A matrix operator sends a coordinate unit vector to the corresponding column. -/
theorem toEuclideanCLM_apply_single (A : Matrix ι ι 𝕜) (j : ι) :
    toEuclideanCLM (𝕜 := 𝕜) A (EuclideanSpace.single j 1) =
      WithLp.toLp 2 (fun i => A i j) := by
  rw [toEuclideanCLM_apply, toLpLin_apply, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply']

/-- The column `A e_j` of a matrix has squared norm `∑ᵢ ‖Aᵢⱼ‖²`. -/
theorem norm_toEuclideanCLM_single_sq (A : Matrix ι ι 𝕜) (j : ι) :
    ‖toEuclideanCLM (𝕜 := 𝕜) A (EuclideanSpace.single j 1)‖ ^ 2 = ∑ i, ‖A i j‖ ^ 2 := by
  rw [toEuclideanCLM_apply_single, EuclideanSpace.norm_sq_eq]

/-- The Euclidean linear map of a matrix unit `Matrix.single i j c` sends the standard orthonormal
basis vector `e_k` to `c • e_i` when `k = j` and `0` otherwise. -/
theorem toEuclideanLin_single_basisFun (i : κ) (j k : ι) (c : 𝕜) :
    toEuclideanLin (single i j c) (EuclideanSpace.basisFun ι 𝕜 k) =
      if k = j then c • EuclideanSpace.basisFun κ 𝕜 i else 0 := by
  apply (WithLp.linearEquiv 2 𝕜 (κ → 𝕜)).injective
  ext w
  split_ifs with hk
  · subst hk
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.ofLp_single,
      single_apply, Pi.single_apply, eq_comm]
  · simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Ne.symm hk]

/-- The continuous linear map of a square matrix unit `Matrix.single i j c` sends the standard
orthonormal basis vector `e_k` to `c • e_i` when `k = j` and `0` otherwise. -/
theorem toEuclideanCLM_single_basisFun (i j k : ι) (c : 𝕜) :
    toEuclideanCLM (n := ι) (𝕜 := 𝕜) (single i j c) (EuclideanSpace.basisFun ι 𝕜 k) =
      if k = j then c • EuclideanSpace.basisFun ι 𝕜 i else 0 := by
  rw [toEuclideanCLM_apply, toEuclideanLin_single_basisFun]

/-- The continuous linear map of a matrix depends continuously on the matrix. -/
theorem continuous_toEuclideanCLM :
    Continuous (toEuclideanCLM (n := ι) (𝕜 := 𝕜) :
      Matrix ι ι 𝕜 → EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
  LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).toAlgEquiv.toLinearEquiv.toLinearMap

/-- The matrix of a continuous linear map on Euclidean space depends continuously on the map. -/
theorem continuous_toEuclideanCLM_symm :
    Continuous ((toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm :
      (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) → Matrix ι ι 𝕜) :=
  LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm.toAlgEquiv.toLinearEquiv.toLinearMap

/-- A square matrix is unitary exactly when its Euclidean operator preserves the inner product. -/
theorem mem_unitaryGroup_iff_inner_toEuclideanCLM {M : Matrix ι ι 𝕜} :
    M ∈ unitaryGroup ι 𝕜 ↔ ∀ x y : EuclideanSpace 𝕜 ι,
      ⟪toEuclideanCLM (n := ι) (𝕜 := 𝕜) M x, toEuclideanCLM (n := ι) (𝕜 := 𝕜) M y⟫_𝕜 =
        ⟪x, y⟫_𝕜 := by
  refine ⟨fun hM ↦ ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := 𝕜)) hM), fun h ↦ ?_⟩
  rw [mem_unitaryGroup_iff']
  refine EquivLike.injective (toEuclideanCLM (n := ι) (𝕜 := 𝕜)) ?_
  rw [map_mul, map_star, map_one, ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).mp h

/-- The adjoint of the continuous linear map of a square matrix is the map of its conjugate
transpose. -/
theorem adjoint_toEuclideanCLM (A : Matrix ι ι 𝕜) :
    (toEuclideanCLM (𝕜 := 𝕜) A).adjoint = toEuclideanCLM (𝕜 := 𝕜) Aᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose]

/-- The adjoint of the continuous linear map of a rectangular matrix is the map of its conjugate
transpose. -/
theorem adjoint_toContinuousLinearMap_toEuclideanLin (A : Matrix κ ι 𝕜) :
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).adjoint =
      LinearMap.toContinuousLinearMap Aᴴ.toEuclideanLin := by
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint]

omit [DecidableEq κ] in
/-- For a rectangular matrix `A` with continuous linear map `T`, the operator `α • 1 + T† ∘L T` is
the map of the square matrix `α • 1 + Aᴴ * A`. -/
theorem smul_one_add_adjoint_comp_eq_toEuclideanCLM (A : Matrix κ ι 𝕜) (α : 𝕜) :
    α • (1 : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) +
        (LinearMap.toContinuousLinearMap A.toEuclideanLin).adjoint ∘L
          LinearMap.toContinuousLinearMap A.toEuclideanLin =
      toEuclideanCLM (𝕜 := 𝕜) (α • 1 + Aᴴ * A) := by
  classical
  ext x : 1
  simp [adjoint_toContinuousLinearMap_toEuclideanLin]

/-- A skew-Hermitian matrix, `Aᴴ = -A`, acts by a skew-adjoint operator:
`⟪A x, y⟫ = -⟪x, A y⟫`. -/
theorem inner_toEuclideanCLM_left_of_conjTranspose_eq_neg {A : Matrix ι ι 𝕜} (hA : Aᴴ = -A)
    (x y : EuclideanSpace 𝕜 ι) :
    ⟪toEuclideanCLM (𝕜 := 𝕜) A x, y⟫_𝕜 = -⟪x, toEuclideanCLM (𝕜 := 𝕜) A y⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_toEuclideanCLM, hA, map_neg,
    neg_apply, inner_neg_left, neg_neg]

/-- The quadratic form `⟪x, A x⟫` of a skew-Hermitian matrix, `Aᴴ = -A`, has zero real part. -/
theorem re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg {A : Matrix ι ι 𝕜}
    (hA : Aᴴ = -A) (x : EuclideanSpace 𝕜 ι) : RCLike.re ⟪x, toEuclideanCLM (𝕜 := 𝕜) A x⟫_𝕜 = 0 := by
  have h := congrArg RCLike.re (inner_toEuclideanCLM_left_of_conjTranspose_eq_neg hA x x)
  rw [← inner_conj_symm, RCLike.conj_re, map_neg] at h
  linarith

/-- The case `‖x‖ = 1` of `Matrix.exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq`: the matrix
`A = u x* - x u* - ⟪x, u⟫ x x*` is skew-Hermitian, the number `⟪x, u⟫` being purely imaginary, and
`A x = u`. -/
private theorem exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq_of_norm_eq_one
    {x u : EuclideanSpace 𝕜 ι} (hx : ‖x‖ = 1) (hu : RCLike.re ⟪x, u⟫_𝕜 = 0) :
    ∃ A : Matrix ι ι 𝕜, Aᴴ = -A ∧ toEuclideanCLM (𝕜 := 𝕜) A x = u := by
  set c : 𝕜 := ⟪x, u⟫_𝕜
  have hc : starRingEnd 𝕜 c = -c :=
    RCLike.ext (by rw [RCLike.conj_re, map_neg, hu, neg_zero]) (by rw [RCLike.conj_im, map_neg])
  have hxx : ∑ j, starRingEnd 𝕜 (x j) * x j = 1 := by
    have h := EuclideanSpace.inner_eq_star_dotProduct x x
    rw [inner_self_eq_norm_sq_to_K, hx] at h
    simpa [dotProduct, mul_comm] using h.symm
  have hux : ∑ j, starRingEnd 𝕜 (u j) * x j = starRingEnd 𝕜 c := by
    simp [c, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_sum, mul_comm]
  refine ⟨of fun i j ↦ u i * starRingEnd 𝕜 (x j) - x i * starRingEnd 𝕜 (u j) -
    c * (x i * starRingEnd 𝕜 (x j)), ?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, of_apply, Matrix.neg_apply, RCLike.star_def, map_sub, map_mul,
      RCLike.conj_conj, hc]
    ring
  · ext i
    rw [toEuclideanCLM_apply_apply]
    simp only [of_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hxx, hux, hc]
    ring

/-- **Every vector orthogonal to a nonzero vector is its image under a skew-Hermitian matrix**:
if `x ≠ 0` and `Re ⟪x, u⟫ = 0`, then `u = A x` for some matrix `A` with `Aᴴ = -A`. For `‖x‖ = 1`
one can take `A = u x* - x u* - ⟪x, u⟫ x x*`. This is the converse of
`Matrix.re_inner_toEuclideanCLM_self_eq_zero_of_conjTranspose_eq_neg`. -/
theorem exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq {x u : EuclideanSpace 𝕜 ι}
    (hx : x ≠ 0) (hu : RCLike.re ⟪x, u⟫_𝕜 = 0) :
    ∃ A : Matrix ι ι 𝕜, Aᴴ = -A ∧ toEuclideanCLM (𝕜 := 𝕜) A x = u := by
  -- Rescale `x` and `u` by `t = ‖x‖⁻¹` to reduce to a unit vector `x`.
  set t : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
  have ht : t ≠ 0 := by simpa [t] using hx
  obtain ⟨A, hA, hAx⟩ := exists_conjTranspose_eq_neg_and_toEuclideanCLM_eq_of_norm_eq_one
    (x := t • x) (u := t • u)
    (by simp [t, norm_smul, hx])
    (by simp [t, inner_smul_left, inner_smul_right, hu])
  rw [map_smul] at hAx
  exact ⟨A, hA, smul_right_injective _ ht hAx⟩

/-- Congruence by `A` on the operator side: the sesquilinear form of `A * B * Aᴴ` at `x, y` is
the sesquilinear form of `B` at `Aᴴ x, Aᴴ y`. -/
theorem inner_toEuclideanCLM_mul_mul_conjTranspose (A B : Matrix ι ι 𝕜)
    (x y : EuclideanSpace 𝕜 ι) :
    ⟪x, toEuclideanCLM (𝕜 := 𝕜) (A * B * Aᴴ) y⟫_𝕜 =
      ⟪toEuclideanCLM (𝕜 := 𝕜) Aᴴ x,
        toEuclideanCLM (𝕜 := 𝕜) B (toEuclideanCLM (𝕜 := 𝕜) Aᴴ y)⟫_𝕜 := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_left]

/-- The operator `toEuclideanLin A` of a normal matrix `A` on `EuclideanSpace 𝕜 ι` is normal.
The underlying linear equivalence of the inverse of the star algebra equivalence
`LinearMap.toMatrixOrthonormal` of the standard orthonormal basis is `toEuclideanLin`, and star
algebra equivalences preserve normality. -/
instance isStarNormal_toEuclideanLin (A : Matrix ι ι 𝕜) [IsStarNormal A] :
    IsStarNormal (toEuclideanLin A) := by
  rw [toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.toMatrix_symm, ← LinearEquiv.invFun_eq_symm,
    ← LinearMap.toMatrixOrthonormal_symm_apply]
  exact IsStarNormal.map (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι 𝕜)).symm A

/-- A unitary matrix acts on `EuclideanSpace 𝕜 ι` as a linear isometry equivalence, and this is a
group isomorphism from the unitary group to the linear isometry group: the continuous linear map
of a unitary matrix is a unitary operator, and every unitary operator arises this way. -/
noncomputable def UnitaryGroup.toLinearIsometryEquiv :
    unitaryGroup ι 𝕜 ≃* (EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :=
  (Unitary.mapEquiv (.ofClass (toEuclideanCLM (n := ι) (𝕜 := 𝕜)))).toMulEquiv.trans
    Unitary.linearIsometryEquiv

/-- The linear isometry of a unitary matrix acts by matrix-vector multiplication in Euclidean
coordinates. -/
@[simp]
theorem UnitaryGroup.toLinearIsometryEquiv_apply (A : unitaryGroup ι 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    UnitaryGroup.toLinearIsometryEquiv A x = WithLp.toLp 2 ((A : Matrix ι ι 𝕜) *ᵥ x.ofLp) :=
  (rfl)

namespace UnitaryGroup

/-- Unitary matrices act isometrically on Euclidean space. This instance is scoped to avoid
changing the existing action on the unit sphere when importing this module. -/
scoped instance instIsIsometricSMulEuclideanSpace :
    IsIsometricSMul (unitaryGroup ι 𝕜) (EuclideanSpace 𝕜 ι) where
  -- Both maps act by matrix-vector multiplication, as in `toLinearIsometryEquiv_apply`.
  isometry_smul A := (toLinearIsometryEquiv A).isometry

/-- Special unitary matrices act isometrically on Euclidean space. Like the unitary instance,
this is enabled by `open scoped Matrix.UnitaryGroup`. -/
scoped instance instIsIsometricSMulSpecialEuclideanSpace :
    IsIsometricSMul (specialUnitaryGroup ι 𝕜) (EuclideanSpace 𝕜 ι) where
  -- The subgroup action is the same matrix-vector multiplication as the unitary action.
  isometry_smul A := (toLinearIsometryEquiv
    (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup A)).isometry

end UnitaryGroup

/-- The linear isometry of a unitary matrix sends the standard basis vector `e_j` to the column
`j` of the matrix. -/
theorem UnitaryGroup.toLinearIsometryEquiv_single (A : unitaryGroup ι 𝕜) (j : ι) :
    UnitaryGroup.toLinearIsometryEquiv A (EuclideanSpace.single j 1) =
      WithLp.toLp 2 ((A : Matrix ι ι 𝕜).col j) := by
  rw [UnitaryGroup.toLinearIsometryEquiv_apply, EuclideanSpace.single, PiLp.ofLp_single,
    mulVec_single_one]

/-- The linear isometry of a product of unitary matrices acts as the composite of the actions of
the factors. -/
theorem UnitaryGroup.toLinearIsometryEquiv_mul_apply (A B : unitaryGroup ι 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    UnitaryGroup.toLinearIsometryEquiv (A * B) x =
      UnitaryGroup.toLinearIsometryEquiv A (UnitaryGroup.toLinearIsometryEquiv B x) := by
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- The linear isometry of the inverse of a unitary matrix is the inverse of its linear
isometry. -/
theorem UnitaryGroup.toLinearIsometryEquiv_inv_apply (A : unitaryGroup ι 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    UnitaryGroup.toLinearIsometryEquiv A⁻¹ x = (UnitaryGroup.toLinearIsometryEquiv A).symm x := by
  rw [map_inv, LinearIsometryEquiv.coe_inv]

/-- The linear isometry of a unitary matrix has the determinant of the matrix. -/
@[simp]
theorem UnitaryGroup.det_toLinearIsometryEquiv (A : unitaryGroup ι 𝕜) :
    LinearMap.det (UnitaryGroup.toLinearIsometryEquiv A).toLinearIsometry.toLinearMap =
      (A : Matrix ι ι 𝕜).det := by
  have : (UnitaryGroup.toLinearIsometryEquiv A).toLinearIsometry.toLinearMap =
      toEuclideanLin (A : Matrix ι ι 𝕜) := by
    ext x
    simp [toLpLin_apply]
  rw [this, LinearMap.det_toLpLin]

/-- The linear isometry of a unitary matrix depends continuously on the matrix, for the subspace
topology on the unitary group and the operator-norm topology. -/
theorem UnitaryGroup.continuous_toLinearIsometryEquiv :
    Continuous fun A : unitaryGroup ι 𝕜 ↦
      ((UnitaryGroup.toLinearIsometryEquiv A).toContinuousLinearEquiv :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := by
  refine (continuous_toEuclideanCLM.comp continuous_subtypeVal).congr fun A ↦ ?_
  ext x
  simp

/-- The image of a fixed vector under the linear isometry of a unitary matrix depends continuously
on the matrix. -/
theorem UnitaryGroup.continuous_toLinearIsometryEquiv_apply (x : EuclideanSpace 𝕜 ι) :
    Continuous fun A : unitaryGroup ι 𝕜 ↦ UnitaryGroup.toLinearIsometryEquiv A x := by
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    using (UnitaryGroup.continuous_toLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜)).clm_apply
      (continuous_const (y := x))

/-- The inverse of the linear isometry of a unitary matrix depends continuously on the matrix, for
the subspace topology on the unitary group and the operator-norm topology. -/
theorem UnitaryGroup.continuous_toLinearIsometryEquiv_symm :
    Continuous fun A : unitaryGroup ι 𝕜 ↦
      ((UnitaryGroup.toLinearIsometryEquiv A).symm.toContinuousLinearEquiv :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := by
  -- The inverse of a unitary matrix is its conjugate transpose.
  refine (continuous_toEuclideanCLM.comp continuous_subtypeVal.star).congr fun A ↦ ?_
  ext1 x
  rw [LinearIsometryEquiv.coe_coe'', ← UnitaryGroup.toLinearIsometryEquiv_inv_apply,
    UnitaryGroup.toLinearIsometryEquiv_apply, UnitaryGroup.inv_val]
  simp [toLpLin_apply]

/-- The action of the unitary group on the unit sphere of Euclidean space, through the linear
isometries of unitary matrices, is jointly continuous. -/
theorem UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere :
    Continuous fun p : unitaryGroup ι 𝕜 × Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
      UnitaryGroup.toLinearIsometryEquiv p.1 • p.2 := by
  refine continuous_induced_rng.2 <| (continuous_uncurry_toEuclideanCLM.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).congr fun p ↦ ?_
  simp [toLpLin_apply]

/-- **The unitary matrix of a linear isometry** of `EuclideanSpace 𝕜 ι`, its matrix in the standard
basis, as a group isomorphism: the inverse of `Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
noncomputable def UnitaryGroup.ofLinearIsometryEquiv :
    (EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) ≃* unitaryGroup ι 𝕜 :=
  UnitaryGroup.toLinearIsometryEquiv.symm

/-- The inverse of `Matrix.UnitaryGroup.toLinearIsometryEquiv` is
`Matrix.UnitaryGroup.ofLinearIsometryEquiv`. -/
@[simp]
theorem UnitaryGroup.symm_toLinearIsometryEquiv :
    (UnitaryGroup.toLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜)).symm =
      UnitaryGroup.ofLinearIsometryEquiv :=
  (rfl)

/-- The inverse of `Matrix.UnitaryGroup.ofLinearIsometryEquiv` is
`Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
@[simp]
theorem UnitaryGroup.symm_ofLinearIsometryEquiv :
    (UnitaryGroup.ofLinearIsometryEquiv (ι := ι) (𝕜 := 𝕜)).symm =
      UnitaryGroup.toLinearIsometryEquiv :=
  (rfl)

/-- The linear isometry of the unitary matrix of a linear isometry is the linear isometry. -/
@[simp]
theorem UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv
    (g : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :
    UnitaryGroup.toLinearIsometryEquiv (UnitaryGroup.ofLinearIsometryEquiv g) = g :=
  UnitaryGroup.toLinearIsometryEquiv.apply_symm_apply g

/-- The unitary matrix of the linear isometry of a unitary matrix is the matrix. -/
@[simp]
theorem UnitaryGroup.ofLinearIsometryEquiv_toLinearIsometryEquiv (A : unitaryGroup ι 𝕜) :
    UnitaryGroup.ofLinearIsometryEquiv (UnitaryGroup.toLinearIsometryEquiv A) = A :=
  UnitaryGroup.toLinearIsometryEquiv.symm_apply_apply A

/-- The entry `(i, j)` of the unitary matrix of a linear isometry `g` is the coordinate `i` of the
image under `g` of the standard basis vector `e_j`. -/
@[simp]
theorem UnitaryGroup.ofLinearIsometryEquiv_apply
    (g : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) (i j : ι) :
    (UnitaryGroup.ofLinearIsometryEquiv g : Matrix ι ι 𝕜) i j =
      g (EuclideanSpace.single j 1) i := by
  conv_rhs => rw [← UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv g]
  rw [UnitaryGroup.toLinearIsometryEquiv_single, PiLp.toLp_apply, col_apply]

/-- The unitary matrix of a linear isometry acts on `EuclideanSpace 𝕜 ι` as the linear
isometry. -/
@[simp]
theorem UnitaryGroup.toLp_ofLinearIsometryEquiv_mulVec
    (g : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) (x : EuclideanSpace 𝕜 ι) :
    WithLp.toLp 2 ((UnitaryGroup.ofLinearIsometryEquiv g : Matrix ι ι 𝕜) *ᵥ x.ofLp) = g x := by
  rw [← UnitaryGroup.toLinearIsometryEquiv_apply,
    UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]

/-- The unitary matrix of a linear isometry is the matrix of its continuous linear map. -/
theorem UnitaryGroup.coe_ofLinearIsometryEquiv
    (g : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι) :
    (UnitaryGroup.ofLinearIsometryEquiv g : Matrix ι ι 𝕜) =
      (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm
        (g.toContinuousLinearEquiv : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := by
  rw [StarAlgEquiv.eq_symm_apply]
  ext x : 1
  rw [toEuclideanCLM_apply, toLpLin_apply, toLp_ofLinearIsometryEquiv_mulVec,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

/-- The unitary matrix of a family of linear isometries, continuous in the operator norm, depends
continuously on the parameter. -/
theorem UnitaryGroup.continuous_ofLinearIsometryEquiv {X : Type*} [TopologicalSpace X]
    {g : X → EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι}
    (hg : Continuous fun x ↦
      ((g x).toContinuousLinearEquiv : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :
    Continuous fun x ↦ UnitaryGroup.ofLinearIsometryEquiv (g x) :=
  continuous_induced_rng.2 <| (continuous_toEuclideanCLM_symm.comp hg).congr fun x ↦
    (UnitaryGroup.coe_ofLinearIsometryEquiv (g x)).symm

/-- The unitary group acts on the unit sphere of `EuclideanSpace 𝕜 ι` through the linear
isometries of its matrices. -/
noncomputable instance UnitaryGroup.instMulActionUnitSphere :
    MulAction (unitaryGroup ι 𝕜) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :=
  MulAction.compHom _ UnitaryGroup.toLinearIsometryEquiv.toMonoidHom

/-- A unitary matrix acts on the unit sphere through its linear isometry. -/
theorem UnitaryGroup.smul_unitSphere_def (A : unitaryGroup ι 𝕜)
    (x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    A • x = UnitaryGroup.toLinearIsometryEquiv A • x :=
  (rfl)

/-- The unitary matrix of a linear isometry acts on the unit sphere as the linear isometry. -/
@[simp]
theorem UnitaryGroup.ofLinearIsometryEquiv_smul_unitSphere
    (g : EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι)
    (x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    UnitaryGroup.ofLinearIsometryEquiv g • x = g • x := by
  rw [UnitaryGroup.smul_unitSphere_def, UnitaryGroup.toLinearIsometryEquiv_ofLinearIsometryEquiv]

/-- A unitary matrix acts on the unit sphere by matrix-vector multiplication. -/
@[simp]
theorem UnitaryGroup.coe_smul_unitSphere (A : unitaryGroup ι 𝕜)
    (x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ((A • x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) =
      WithLp.toLp 2 ((A : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (x : EuclideanSpace 𝕜 ι)) :=
  (LinearIsometryEquiv.coe_smul_unitSphere _ x).trans
    (UnitaryGroup.toLinearIsometryEquiv_apply A x)

/-- The action of the unitary group on the unit sphere is jointly continuous. -/
instance UnitaryGroup.instContinuousSMulUnitSphere :
    ContinuousSMul (unitaryGroup ι 𝕜) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :=
  ⟨UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere⟩

/-- The special unitary group acts on the unit sphere of `EuclideanSpace 𝕜 ι` as a subgroup of the
unitary group. -/
noncomputable instance instMulActionSpecialUnitaryGroupUnitSphere :
    MulAction (specialUnitaryGroup ι 𝕜) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :=
  MulAction.compHom _ (Submonoid.inclusion (specialUnitaryGroup_le_unitaryGroup (n := ι) (α := 𝕜)))

/-- A special unitary matrix acts on the unit sphere by matrix-vector multiplication. -/
@[simp]
theorem coe_specialUnitaryGroup_smul_unitSphere (A : specialUnitaryGroup ι 𝕜)
    (x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :
    ((A • x : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) : EuclideanSpace 𝕜 ι) =
      WithLp.toLp 2 ((A : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (x : EuclideanSpace 𝕜 ι)) :=
  UnitaryGroup.coe_smul_unitSphere (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup A) x

/-- The action of the special unitary group on the unit sphere is jointly continuous. -/
instance instContinuousSMulSpecialUnitaryGroupUnitSphere :
    ContinuousSMul (specialUnitaryGroup ι 𝕜) (Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1) :=
  ⟨continuous_induced_rng.2 <| (show Continuous fun p : specialUnitaryGroup ι 𝕜 ×
      Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦
        WithLp.toLp 2 ((p.1 : Matrix ι ι 𝕜) *ᵥ WithLp.ofLp (p.2 : EuclideanSpace 𝕜 ι)) by
      fun_prop).congr fun p ↦ (coe_specialUnitaryGroup_smul_unitSphere p.1 p.2).symm⟩

/-- The determinant of the continuous linear map of a square matrix is the determinant of the
matrix. -/
@[simp]
theorem det_toEuclideanCLM (A : Matrix ι ι 𝕜) : (toEuclideanCLM (𝕜 := 𝕜) A).det = A.det := by
  rw [ContinuousLinearMap.det, coe_toEuclideanCLM_eq_toEuclideanLin, LinearMap.det_toLpLin]

/-- The determinant of a diagonal continuous linear map is the product of its diagonal entries. -/
theorem det_toEuclideanCLM_diagonal (d : ι → 𝕜) :
    (toEuclideanCLM (𝕜 := 𝕜) (diagonal d)).det = ∏ i, d i := by
  rw [det_toEuclideanCLM, det_diagonal]

/-- A real diagonal operator on Euclidean space is symmetric. -/
theorem isSymmetric_toEuclideanCLM_diagonal (d : ι → ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) (diagonal d) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric :=
  isSymmetric_toEuclideanLin_iff.2 (isHermitian_diagonal d)

/-- The trace of the continuous linear map of a square matrix is the trace of the matrix. -/
@[simp]
theorem trace_toEuclideanCLM (A : Matrix ι ι 𝕜) :
    LinearMap.trace 𝕜 _ (toEuclideanCLM (𝕜 := 𝕜) A).toLinearMap = A.trace := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]

omit [DecidableEq κ] in
/-- Scaling a matrix by `c` scales its smallest stretch `inf_{u ∈ K} ‖A u‖` on a set `K` of
vectors by `‖c‖`. -/
theorem iInf_norm_toEuclideanLin_smul {K : Set (EuclideanSpace 𝕜 ι)} (c : 𝕜) (A : Matrix κ ι 𝕜) :
    ⨅ u : K, ‖(c • A).toEuclideanLin (u : EuclideanSpace 𝕜 ι)‖ =
      ‖c‖ * ⨅ u : K, ‖A.toEuclideanLin (u : EuclideanSpace 𝕜 ι)‖ := by
  rw [Real.mul_iInf_of_nonneg (norm_nonneg c)]
  simp only [map_smul, LinearMap.smul_apply, norm_smul]

omit [DecidableEq κ] in
/-- Scaling a matrix by `c` scales its largest stretch `sup_{u ∈ K} ‖A u‖` on a set `K` of
vectors by `‖c‖`. -/
theorem iSup_norm_toEuclideanLin_smul {K : Set (EuclideanSpace 𝕜 ι)} (c : 𝕜) (A : Matrix κ ι 𝕜) :
    ⨆ u : K, ‖(c • A).toEuclideanLin (u : EuclideanSpace 𝕜 ι)‖ =
      ‖c‖ * ⨆ u : K, ‖A.toEuclideanLin (u : EuclideanSpace 𝕜 ι)‖ := by
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  simp only [map_smul, LinearMap.smul_apply, norm_smul]

section Invertible

/-- **The continuous linear equivalence of an invertible matrix** on Euclidean space, defined
when `A.det` is a unit. It acts as `A` does, and its inverse is the map of `A⁻¹`, so a change of
variables along it substitutes `A⁻¹`. -/
noncomputable def toEuclideanCLE (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) :
    EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι :=
  (toEuclideanCLM (𝕜 := 𝕜) A).toContinuousLinearEquivOfDetNeZero <| by
    rwa [det_toEuclideanCLM]

/-- The equivalence acts as the matrix does. -/
@[simp]
theorem toEuclideanCLE_apply (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) (x : EuclideanSpace 𝕜 ι) :
    A.toEuclideanCLE hA x = A.toEuclideanLin x := by
  rw [toEuclideanCLE, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply,
    toEuclideanCLM_apply]

/-- The map of an invertible matrix undoes the map of its inverse. -/
theorem toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply {A : Matrix ι ι 𝕜}
    (hA : A.det ≠ 0) (y : EuclideanSpace 𝕜 ι) :
    toEuclideanCLM (𝕜 := 𝕜) A (toEuclideanCLM (𝕜 := 𝕜) A⁻¹ y) = y := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), map_one,
    one_apply_eq_self]

/-- The inverse of the equivalence is the map of the inverse matrix. -/
@[simp]
theorem toEuclideanCLE_symm_apply (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0)
    (y : EuclideanSpace 𝕜 ι) : (A.toEuclideanCLE hA).symm y = A⁻¹.toEuclideanLin y := by
  rw [ContinuousLinearEquiv.symm_apply_eq, toEuclideanCLE_apply, ← toEuclideanCLM_apply,
    ← toEuclideanCLM_apply, toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA]

/-- The equivalence, as a continuous linear map, is the continuous linear map of the matrix. -/
@[simp]
theorem coe_toEuclideanCLE (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) :
    (A.toEuclideanCLE hA : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
      toEuclideanCLM (𝕜 := 𝕜) A :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [ContinuousLinearEquiv.coe_coe, toEuclideanCLE_apply, toEuclideanCLM_apply]

/-- The determinant of the equivalence is the determinant of the matrix. -/
@[simp]
theorem det_toEuclideanCLE (A : Matrix ι ι 𝕜) (hA : A.det ≠ 0) :
    LinearMap.det (A.toEuclideanCLE hA : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) = A.det := by
  have hcoe : (A.toEuclideanCLE hA : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι)
      = A.toEuclideanLin := LinearMap.ext fun x => A.toEuclideanCLE_apply hA x
  rw [hcoe, LinearMap.det_toLpLin]

/-- **The invertible matrix of a continuous linear automorphism** of `EuclideanSpace 𝕜 ι`, as a
group isomorphism. Its inverse is `Matrix.toEuclideanCLE`
(`Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply`). -/
noncomputable def GeneralLinearGroup.ofEuclideanCLE :
    (EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι) ≃* GL ι 𝕜 :=
  (ContinuousLinearEquiv.unitsEquiv 𝕜 (EuclideanSpace 𝕜 ι)).symm.trans
    (Units.mapEquiv (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm.toMulEquiv)

/-- The matrix of a continuous linear automorphism is the matrix of its continuous linear map. -/
theorem GeneralLinearGroup.coe_ofEuclideanCLE (D : EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι) :
    (GeneralLinearGroup.ofEuclideanCLE D : Matrix ι ι 𝕜) =
      (toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm (D : EuclideanSpace 𝕜 ι →L[𝕜] _) := by
  rfl

/-- The continuous linear map of the matrix of an automorphism is the automorphism. -/
@[simp]
theorem GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE
    (D : EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι) :
    toEuclideanCLM (𝕜 := 𝕜) (GeneralLinearGroup.ofEuclideanCLE D : Matrix ι ι 𝕜) = D := by
  rw [coe_ofEuclideanCLE, StarAlgEquiv.apply_symm_apply]

/-- The continuous linear equivalence of the matrix of an automorphism is the automorphism. -/
@[simp]
theorem GeneralLinearGroup.toEuclideanCLE_ofEuclideanCLE
    (D : EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι) :
    (GeneralLinearGroup.ofEuclideanCLE D : Matrix ι ι 𝕜).toEuclideanCLE
      (GeneralLinearGroup.ofEuclideanCLE D).det_ne_zero = D :=
  ContinuousLinearEquiv.coe_injective <| by
    rw [coe_toEuclideanCLE, toEuclideanCLM_ofEuclideanCLE]

/-- The matrix of the continuous linear equivalence of an invertible matrix is the matrix. -/
@[simp]
theorem GeneralLinearGroup.ofEuclideanCLE_toEuclideanCLE (A : GL ι 𝕜) :
    GeneralLinearGroup.ofEuclideanCLE ((A : Matrix ι ι 𝕜).toEuclideanCLE A.det_ne_zero) = A :=
  Units.ext <| by rw [coe_ofEuclideanCLE, coe_toEuclideanCLE, StarAlgEquiv.symm_apply_apply]

/-- The inverse of `Matrix.GeneralLinearGroup.ofEuclideanCLE` is the continuous linear equivalence
of an invertible matrix. -/
@[simp]
theorem GeneralLinearGroup.ofEuclideanCLE_symm_apply (A : GL ι 𝕜) :
    GeneralLinearGroup.ofEuclideanCLE.symm A =
      (A : Matrix ι ι 𝕜).toEuclideanCLE A.det_ne_zero :=
  (MulEquiv.symm_apply_eq _).2 (ofEuclideanCLE_toEuclideanCLE A).symm

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of the continuous linear equivalence of an invertible matrix equals its
`ℓ²` operator norm. -/
theorem GeneralLinearGroup.norm_ofEuclideanCLE_symm (A : GL ι 𝕜) :
    ‖(GeneralLinearGroup.ofEuclideanCLE.symm A :
      EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)‖ = ‖(A : Matrix ι ι 𝕜)‖ := by
  rw [ofEuclideanCLE_symm_apply, coe_toEuclideanCLE, l2_opNorm_toEuclideanCLM]

open scoped Matrix.Norms.L2Operator in
/-- The matrix of a continuous family of automorphisms depends continuously on the parameter. -/
theorem GeneralLinearGroup.continuous_ofEuclideanCLE {X : Type*} [TopologicalSpace X]
    {D : X → EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι}
    (hD : Continuous fun x ↦ (D x : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :
    Continuous fun x ↦ GeneralLinearGroup.ofEuclideanCLE (D x) :=
  Units.isOpenEmbedding_val.continuous_iff.2 (continuous_toEuclideanCLM_symm.comp hD)

/-- The continuous linear equivalence of a continuous family of invertible matrices depends
continuously on the parameter. -/
theorem GeneralLinearGroup.continuous_toEuclideanCLE {X : Type*} [TopologicalSpace X]
    {A : X → GL ι 𝕜} (hA : Continuous A) :
    Continuous fun x ↦ ((A x : Matrix ι ι 𝕜).toEuclideanCLE (A x).det_ne_zero :
      EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) := by
  simp only [coe_toEuclideanCLE]
  exact continuous_toEuclideanCLM.comp (Units.continuous_val.comp hA)

end Invertible

end Matrix

namespace TauCeti

noncomputable section

section MatrixUnitary

variable (ι 𝕜 : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Unitary `ι × ι` matrices over `𝕜` and unitary operators on `EuclideanSpace 𝕜 ι` are isomorphic
as topological groups via `Matrix.toEuclideanCLM`. -/
def matrixUnitaryContinuousMulEquivEuclidean :
    Matrix.unitaryGroup ι 𝕜 ≃ₜ*
      unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
  { (Unitary.mapEquiv (StarMulEquiv.ofClass (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)))).toMulEquiv
    with
    continuous_toFun :=
      (Matrix.continuous_toEuclideanCLM.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun :=
      (Matrix.continuous_toEuclideanCLM_symm.comp continuous_subtypeVal).subtype_mk _ }

variable {ι 𝕜}

/-- The underlying continuous linear map of `matrixUnitaryContinuousMulEquivEuclidean` is
`Matrix.toEuclideanCLM`. -/
@[simp]
theorem coe_matrixUnitaryContinuousMulEquivEuclidean (A : Matrix.unitaryGroup ι 𝕜) :
    (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜 A :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (A : Matrix ι ι 𝕜) :=
  (rfl)

/-- The underlying matrix of `(matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm` is given by
`Matrix.toEuclideanCLM.symm`. -/
@[simp]
theorem coe_matrixUnitaryContinuousMulEquivEuclidean_symm
    (u : unitary (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)) :
    ((matrixUnitaryContinuousMulEquivEuclidean ι 𝕜).symm u : Matrix ι ι 𝕜) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm
        (u : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :=
  (rfl)

/-- The unitary operator of a unitary matrix acts on `EuclideanSpace 𝕜 ι` by
`Matrix.toEuclideanLin`. -/
theorem matrixUnitaryContinuousMulEquivEuclidean_apply_apply (A : Matrix.unitaryGroup ι 𝕜)
    (v : EuclideanSpace 𝕜 ι) :
    (matrixUnitaryContinuousMulEquivEuclidean ι 𝕜 A :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) v =
      Matrix.toEuclideanLin (A : Matrix ι ι 𝕜) v :=
  Matrix.toEuclideanCLM_apply (A : Matrix ι ι 𝕜) v

end MatrixUnitary

end

end TauCeti
