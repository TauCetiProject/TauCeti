/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.SingularValues.Compression
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Singular values and two-sided unitary matrix orbits

Rectangular matrices lie in the same two-sided unitary orbit exactly when their singular values
agree. The singular values are Mathlib's `LinearMap.singularValues`, applied through
`Matrix.toEuclideanLin`; no second enumeration is introduced.
The estimate `Matrix.abs_sq_singularValues_sub_le` controls squared singular values by the
operator-norm distance of the source Gram matrix from a scalar matrix.

For a square matrix, the norm of the determinant is the product of the singular values,
so the determinant is nonzero exactly when all singular values in the finite list are nonzero.
For a rectangular matrix, every `k × k` minor is bounded by the product of the `k` largest
singular values (`Matrix.norm_det_submatrix_le_prod_singularValues`).

`Matrix.exists_unitary_mul_diagonal_mul_unitary` reads the operator singular value decomposition
in the standard orthonormal basis. The orbit characterization then identifies the diagonal
entries as complete invariants, including for singular matrices and in dimension zero.

For the special unitary group the determinant is a second invariant, and together with the
singular values it is complete:
`Matrix.exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq`.
The reason is that the two-sided stabilizer of a square matrix over a nonempty index type contains
unitary pairs with arbitrary prescribed determinants whose product is one, and, for a singular
matrix, with independently prescribed determinants
(`Matrix.exists_unitary_mul_mul_unitary_eq_self`). Both come from rescaling one diagonal entry of
the singular value decomposition.

The singular values of an `m × n` matrix vanish from index `min (card m) (card n)` on
(`Matrix.singularValues_toEuclideanLin_eq_zero_of_min_le`), and they agree with those of its
conjugate transpose (`Matrix.singularValues_toEuclideanLin_conjTranspose`). They depend only on
the Gram matrix `Aᴴ * A` (`Matrix.singularValues_toEuclideanLin_eq_of_conjTranspose_mul_self_eq`),
so deleting zero rows does not change them, and neither does relabelling the rows and the columns
(`Matrix.singularValues_toEuclideanLin_submatrix_equiv`). Those of a block diagonal matrix depend
only on those of its blocks
(`Matrix.singularValues_toEuclideanLin_fromBlocks_zero₁₂_zero₂₁_congr`). In a block upper triangular
matrix, the top left block can be replaced by any matrix with the same singular values if the top
right block is adjusted (`Matrix.exists_singularValues_toEuclideanLin_fromBlocks_zero₂₁_eq`). The
rank is the number of nonzero singular values (`Matrix.rank_eq_card_support_singularValues`), the
squared Frobenius norm is the sum of the squared singular values
(`Matrix.frobenius_norm_sq_eq_sum_sq_singularValues`), and the singular values of a Hermitian
matrix are the absolute values of its eigenvalues
(`Matrix.IsHermitian.singularValues_eq_abs_eigenvalues₀`). The entries of a matrix expand in its
singular values and singular vectors (`Matrix.apply_eq_sum_singularValues_mul`).

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Section 2.6.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The norm of the determinant of a square matrix is the product of its singular values.
This is the matrix form of `LinearMap.normDet_eq_prod_singularValues`. -/
theorem norm_det_eq_prod_singularValues (A : Matrix ι ι 𝕜) :
    ‖A.det‖ = ∏ i : Fin (Fintype.card ι), (toEuclideanLin A).singularValues i := by
  rw [← LinearMap.det_toLpLin 2 A, ← LinearMap.normDet_eq_norm_det,
    LinearMap.normDet_eq_prod_singularValues, finrank_euclideanSpace, Fin.prod_univ_eq_prod_range]

/-- A square matrix has nonzero determinant exactly when all singular values indexed by
`Fin (Fintype.card ι)` are nonzero. -/
theorem det_ne_zero_iff_forall_singularValues_ne_zero (A : Matrix ι ι 𝕜) :
    A.det ≠ 0 ↔ ∀ i : Fin (Fintype.card ι), (toEuclideanLin A).singularValues i ≠ 0 := by
  rw [← norm_ne_zero_iff, A.norm_det_eq_prod_singularValues]
  simp [Finset.prod_ne_zero_iff]

/-- The singular values of a square matrix with nonzero determinant are positive up to the size of
the matrix. They are numbered from zero. -/
theorem singularValues_toEuclideanLin_pos {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) {i : ℕ}
    (hi : i < Fintype.card ι) : 0 < (toEuclideanLin A).singularValues i :=
  (LinearMap.singularValues_pos_iff_ne_zero _ i).2
    (A.det_ne_zero_iff_forall_singularValues_ne_zero.1 hA ⟨i, hi⟩)

/-- A `k × k` minor of a matrix is at most the product of its `k` largest singular values. The
selected rows and columns may repeat; the minor is then zero. -/
theorem norm_det_submatrix_le_prod_singularValues {m : Type*} [Fintype m] (A : Matrix m κ 𝕜)
    {k : ℕ} (f : Fin k → m) (g : Fin k → κ) :
    ‖(A.submatrix f g).det‖ ≤ ∏ i ∈ Finset.range k, (toEuclideanLin A).singularValues i := by
  classical
  have h0 : 0 ≤ ∏ i ∈ Finset.range k, (toEuclideanLin A).singularValues i :=
    Finset.prod_nonneg fun i _ ↦ (toEuclideanLin A).singularValues_nonneg i
  -- If `f` or `g` repeats an index, the minor has two equal rows or columns and vanishes.
  by_cases hf : Function.Injective f
  swap
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
    rwa [det_zero_of_row_eq hne (by ext; simp [hij]), norm_zero]
  by_cases hg : Function.Injective g
  swap
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hg
    rwa [det_zero_of_column_eq hne (by simp [hij]), norm_zero]
  have h := (toEuclideanLin A).norm_det_compression_le
    ((EuclideanSpace.basisFun m 𝕜).orthonormal.comp f hf)
    ((EuclideanSpace.basisFun κ 𝕜).orthonormal.comp g hg)
  convert h using 3
  ext i j
  simp [EuclideanSpace.inner_single_left]

omit [DecidableEq ι] in
/-- A matrix of rank at most `k` has zero singular values from index `k` on. -/
theorem singularValues_toEuclideanLin_eq_zero_of_rank_le {B : Matrix ι κ 𝕜} {k i : ℕ}
    (hB : B.rank ≤ k) (hi : k ≤ i) : (toEuclideanLin B).singularValues i = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
  exact hB.trans hi

/-- A square matrix indexed by a one-element type has a single singular value, the norm of its
entry. -/
@[simp]
theorem singularValues_toEuclideanLin_unique [Unique ι] (A : Matrix ι ι 𝕜) :
    (toEuclideanLin A).singularValues = Finsupp.single 0 ‖A default default‖ := by
  have hx : ‖EuclideanSpace.single (default : ι) (1 : 𝕜)‖ = 1 := by simp
  rw [LinearMap.singularValues_eq_single_of_finrank_eq_one _ (by simp) hx]
  simp [EuclideanSpace.norm_eq]

/-- Left multiplication by a unitary matrix preserves every singular value. -/
theorem singularValues_toEuclideanLin_unitary_mul
    (A : Matrix ι κ 𝕜) (U : unitaryGroup ι 𝕜) :
    (toEuclideanLin ((U : Matrix ι ι 𝕜) * A)).singularValues =
      (toEuclideanLin A).singularValues := by
  apply LinearMap.singularValues_eq_of_norm_apply_eq
  intro x
  have hU := Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := 𝕜)) U.property
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply,
    ← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe] using
    ContinuousLinearMap.norm_map_of_mem_unitary hU (toEuclideanLin A x)

omit [DecidableEq ι] in
/-- Right multiplication by a unitary matrix preserves every singular value. -/
theorem singularValues_toEuclideanLin_mul_unitary
    (A : Matrix ι κ 𝕜) (U : unitaryGroup κ 𝕜) :
    (toEuclideanLin (A * (U : Matrix κ κ 𝕜))).singularValues =
      (toEuclideanLin A).singularValues := by
  classical
  rw [← LinearMap.singularValues_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_mul]
  exact (singularValues_toEuclideanLin_unitary_mul Aᴴ (star U)).trans
    (by rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint])

/-- Every square matrix is a product of two unitary matrices and the diagonal matrix of its
singular values in decreasing order. Zero singular values are allowed. -/
theorem exists_unitary_mul_diagonal_mul_unitary (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U V : unitaryGroup (Fin n) 𝕜,
      A = (U : Matrix (Fin n) (Fin n) 𝕜) *
        diagonal (fun i : Fin n ↦ ((toEuclideanLin A).singularValues i : 𝕜)) * V := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  obtain ⟨U, V, h⟩ := (toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  -- The operator theorem coerces isometries through continuous linear equivalences;
  -- matrix conversion uses their underlying linear equivalences. Compare these maps explicitly.
  have hc (W : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n)) :
      (W : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
        W.toLinearEquiv.toLinearMap := by
    ext x
    rfl
  rw [hc U, hc V] at h
  refine ⟨⟨U.toMatrix e.toBasis e.toBasis, U.toMatrix_mem_unitaryGroup e e⟩,
    ⟨V.toMatrix e.toBasis e.toBasis, V.toMatrix_mem_unitaryGroup e e⟩, ?_⟩
  simpa only [e, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis e.toBasis e.toBasis, LinearMap.toMatrix_toLin,
    mul_assoc] using
    congrArg (LinearMap.toMatrix e.toBasis e.toBasis) h

/-- **The shape of the singular value decomposition, for any finite index type.** Every square
matrix indexed by a finite type `ι` is `U * diagonal d * V` with `U` and `V` unitary. It is
`exists_unitary_mul_diagonal_mul_unitary` transported along an enumeration of `ι`. -/
theorem exists_unitary_mul_diagonal_mul_unitary_of_fintype (A : Matrix ι ι 𝕜) :
    ∃ (d : ι → 𝕜) (U V : unitaryGroup ι 𝕜), A = (U : Matrix ι ι 𝕜) * diagonal d * V := by
  let e := Fintype.equivFin ι
  obtain ⟨d, U, V, hUV⟩ : ∃ (d : Fin (Fintype.card ι) → 𝕜)
      (U V : unitaryGroup (Fin (Fintype.card ι)) 𝕜),
      A.submatrix e.symm e.symm = (U : Matrix _ _ 𝕜) * diagonal d * (V : Matrix _ _ 𝕜) :=
    ⟨_, exists_unitary_mul_diagonal_mul_unitary _⟩
  refine ⟨d ∘ e, ⟨(U : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr U.property⟩,
    ⟨(V : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr V.property⟩, ?_⟩
  rw [← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← hUV,
    submatrix_submatrix]
  simp

/-- In a two-sided unitary factorization with a nonnegative decreasing real diagonal,
the diagonal entries are the singular values. -/
theorem singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (A : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) (U V : unitaryGroup (Fin n) 𝕜)
    (h : A = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) * V)
    (i : Fin n) : (toEuclideanLin A).singularValues i = d i := by
  rw [h, singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]
  have hnorm (j : Fin n) : ‖(d j : 𝕜)‖ = d j := RCLike.norm_of_nonneg (hd j)
  simpa only [toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply, hnorm] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) 𝕜)
      (fun j ↦ (d j : 𝕜)) (Equiv.refl _)
      (by simpa only [Equiv.refl_apply, hnorm] using hanti) i

/-- The singular values of a diagonal matrix with decreasing nonnegative real entries are its
diagonal entries. -/
theorem singularValues_toEuclideanLin_diagonal_ofReal {d : Fin n → ℝ} (hd : 0 ≤ d)
    (hanti : Antitone d) (i : Fin n) :
    (toEuclideanLin (diagonal fun i ↦ (d i : 𝕜))).singularValues i = d i :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary _ d hd hanti 1 1 (by simp) i

/-- Singular values classify two-sided unitary orbits of rectangular matrices. This is the matrix
form of `LinearMap.mem_twoSidedUnitaryOrbit_iff_singularValues_eq`. -/
theorem exists_unitary_mul_mul_unitary_iff_singularValues_eq
    (A B : Matrix ι κ 𝕜) :
    (∃ (U : unitaryGroup ι 𝕜) (V : unitaryGroup κ 𝕜),
      B = (U : Matrix ι ι 𝕜) * A * (V : Matrix κ κ 𝕜)) ↔
      (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues := by
  constructor
  · rintro ⟨U, V, rfl⟩
    rw [singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul]
  · intro h
    obtain ⟨U, V, hUV⟩ := LinearMap.mem_twoSidedUnitaryOrbit.mp
      ((LinearMap.mem_twoSidedUnitaryOrbit_iff_singularValues_eq
        (C := toEuclideanLin A) (X := toEuclideanLin B)).mpr h.symm)
    let eι := EuclideanSpace.basisFun ι 𝕜
    let eκ := EuclideanSpace.basisFun κ 𝕜
    -- Compare the continuous-linear and linear-equivalence coercions before taking matrices.
    have hcU : (U : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι) =
        U.toLinearEquiv.toLinearMap := by
      ext x
      rfl
    have hcV : (V : EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 κ) =
        V.toLinearEquiv.toLinearMap := by
      ext x
      rfl
    rw [hcU, hcV] at hUV
    refine ⟨⟨U.toMatrix eι.toBasis eι.toBasis, U.toMatrix_mem_unitaryGroup eι eι⟩,
      ⟨V.toMatrix eκ.toBasis eκ.toBasis, V.toMatrix_mem_unitaryGroup eκ eκ⟩, ?_⟩
    simpa only [eι, eκ, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp eκ.toBasis eκ.toBasis eι.toBasis,
      LinearMap.toMatrix_comp eκ.toBasis eι.toBasis eι.toBasis, LinearMap.toMatrix_toLin,
      Matrix.mul_assoc] using
      congrArg (LinearMap.toMatrix eκ.toBasis eι.toBasis) hUV.symm

omit [DecidableEq ι] in
/-- The singular values of a block diagonal matrix depend only on the singular values of its
diagonal blocks. -/
theorem singularValues_toEuclideanLin_fromBlocks_zero₁₂_zero₂₁_congr {ι' κ' : Type*} [Fintype ι']
    [Fintype κ'] [DecidableEq κ'] {A B : Matrix ι κ 𝕜} {C D : Matrix ι' κ' 𝕜}
    (hAB : (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues)
    (hCD : (toEuclideanLin C).singularValues = (toEuclideanLin D).singularValues) :
    (toEuclideanLin (fromBlocks A 0 0 C)).singularValues =
      (toEuclideanLin (fromBlocks B 0 0 D)).singularValues := by
  classical
  obtain ⟨U, V, rfl⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq A B).2 hAB
  obtain ⟨U', V', rfl⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq C D).2 hCD
  refine (exists_unitary_mul_mul_unitary_iff_singularValues_eq _ _).1
    ⟨⟨fromBlocks U 0 0 U', fromBlocks_zero_zero_mem_unitary_iff.2 ⟨U.property, U'.property⟩⟩,
      ⟨fromBlocks V 0 0 V', fromBlocks_zero_zero_mem_unitary_iff.2 ⟨V.property, V'.property⟩⟩, ?_⟩
  simp [fromBlocks_multiply]

omit [DecidableEq ι] in
/-- Replacing the top left block `B` of `[B w; 0 z]` by a matrix `A` with the same singular values
does not change the singular values of the whole matrix, after a suitable change of the top right
block `w`. -/
theorem exists_singularValues_toEuclideanLin_fromBlocks_zero₂₁_eq {ι' κ' : Type*} [Fintype ι']
    [Fintype κ'] [DecidableEq κ'] {A B : Matrix ι κ 𝕜}
    (h : (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues)
    (w : Matrix ι κ' 𝕜) (z : Matrix ι' κ' 𝕜) :
    ∃ w' : Matrix ι κ' 𝕜, (toEuclideanLin (fromBlocks A w' 0 z)).singularValues =
      (toEuclideanLin (fromBlocks B w 0 z)).singularValues := by
  classical
  obtain ⟨U, V, rfl⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq B A).2 h.symm
  refine ⟨(U : Matrix ι ι 𝕜) * w,
    ((exists_unitary_mul_mul_unitary_iff_singularValues_eq _ _).1
      ⟨⟨fromBlocks U 0 0 1, fromBlocks_zero_zero_mem_unitary_iff.2 ⟨U.property, one_mem _⟩⟩,
        ⟨fromBlocks V 0 0 1, fromBlocks_zero_zero_mem_unitary_iff.2 ⟨V.property, one_mem _⟩⟩,
        ?_⟩).symm⟩
  simp [fromBlocks_multiply]

/-- The case `ι = Fin n` of `Matrix.exists_unitary_mul_mul_unitary_eq_self`, where the singular
value decomposition is available. -/
private theorem exists_unitary_mul_mul_unitary_eq_self_fin [NeZero n]
    (A : Matrix (Fin n) (Fin n) 𝕜) {a b : 𝕜} (ha : a ∈ unitary 𝕜) (hb : b ∈ unitary 𝕜)
    (hab : A.det = 0 ∨ a * b = 1) :
    ∃ X Y : unitaryGroup (Fin n) 𝕜, (X : Matrix (Fin n) (Fin n) 𝕜).det = a ∧
      (Y : Matrix (Fin n) (Fin n) 𝕜).det = b ∧
      (X : Matrix (Fin n) (Fin n) 𝕜) * A * Y = A := by
  obtain ⟨P, Q, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  set σ : Fin n → 𝕜 := fun i ↦ ((toEuclideanLin A).singularValues i : 𝕜)
  -- Rescaling the `i`-th row by `a` and the `i`-th column by `b` fixes `diagonal σ`.
  obtain ⟨i, hi⟩ : ∃ i, a * σ i * b = σ i := by
    rcases hab with h | h
    · have hdet : (P : Matrix (Fin n) (Fin n) 𝕜).det * (diagonal σ).det *
          (Q : Matrix (Fin n) (Fin n) 𝕜).det = 0 := by
        rw [← det_mul, ← det_mul, ← hA, h]
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp <| by
        simpa [det_diagonal, (UnitaryGroup.det_isUnit P).ne_zero,
          (UnitaryGroup.det_isUnit Q).ne_zero] using hdet
      exact ⟨i, by rw [hi, mul_zero, zero_mul]⟩
    · exact ⟨0, by rw [mul_right_comm, h, one_mul]⟩
  let D₁ : unitaryGroup (Fin n) 𝕜 := ⟨_, (diagonal_update_one_mem_unitary_iff (i := i)).mpr ha⟩
  let D₂ : unitaryGroup (Fin n) 𝕜 := ⟨_, (diagonal_update_one_mem_unitary_iff (i := i)).mpr hb⟩
  have hD : (D₁ : Matrix (Fin n) (Fin n) 𝕜) * diagonal σ * D₂ = diagonal σ := by
    simp only [D₁, D₂, diagonal_mul_diagonal]
    congr 1
    funext j
    rcases eq_or_ne j i with rfl | h
    · simpa using hi
    · simp [Function.update_of_ne h]
  -- Conjugation by a unitary matrix preserves the determinant.
  refine ⟨P * D₁ * star P, star Q * D₂ * Q, ?_, ?_, ?_⟩
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star,
      det_conj_of_mul_eq_one (Unitary.mul_star_self_of_mem P.property)
        (Unitary.star_mul_self_of_mem P.property),
      det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star,
      det_conj_of_mul_eq_one (Unitary.star_mul_self_of_mem Q.property)
        (Unitary.mul_star_self_of_mem Q.property),
      det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  · simp only [Submonoid.coe_mul]
    calc (P : Matrix (Fin n) (Fin n) 𝕜) * D₁ * ↑(star P) * A * (↑(star Q) * D₂ * Q)
        = P * D₁ * ↑(star P * P) * diagonal σ * ↑(Q * star Q) * D₂ * Q := by
          rw [hA]; simp only [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = P * (D₁ * diagonal σ * D₂) * Q := by
          rw [Unitary.star_mul_self, Unitary.mul_star_self, Submonoid.coe_one]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = A := by rw [hD, hA]

/-- The two-sided stabilizer of a square matrix over a nonempty index type contains pairs of
unitary matrices with any prescribed unitary determinants `a` and `b` such that `a * b = 1`. If
the matrix is singular, `a` and `b` are arbitrary. -/
theorem exists_unitary_mul_mul_unitary_eq_self [Nonempty ι] (A : Matrix ι ι 𝕜) {a b : 𝕜}
    (ha : a ∈ unitary 𝕜) (hb : b ∈ unitary 𝕜) (hab : A.det = 0 ∨ a * b = 1) :
    ∃ X Y : unitaryGroup ι 𝕜, (X : Matrix ι ι 𝕜).det = a ∧ (Y : Matrix ι ι 𝕜).det = b ∧
      (X : Matrix ι ι 𝕜) * A * Y = A := by
  -- Transport the case of `Fin (Fintype.card ι)` along an enumeration of `ι`.
  let e := Fintype.equivFin ι
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_unitary_mul_mul_unitary_eq_self_fin
    (A.submatrix e.symm e.symm) ha hb (by rwa [det_submatrix_equiv_self])
  refine ⟨⟨(X : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr X.property⟩,
    ⟨(Y : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr Y.property⟩,
    (det_submatrix_equiv_self e _).trans hX, (det_submatrix_equiv_self e _).trans hY, ?_⟩
  have hA : (A.submatrix e.symm e.symm).submatrix e e = A := by simp
  calc (X : Matrix _ _ 𝕜).submatrix e e * A * (Y : Matrix _ _ 𝕜).submatrix e e
      = ((X : Matrix _ _ 𝕜) * A.submatrix e.symm e.symm * (Y : Matrix _ _ 𝕜)).submatrix e e := by
        conv_lhs => rw [← hA]
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
    _ = A := by rw [hXY, hA]

/-- Two square matrices lie in the same two-sided special unitary orbit exactly when their
singular values and their determinants agree. -/
theorem exists_specialUnitary_mul_mul_specialUnitary_iff_singularValues_eq_and_det_eq
    (A B : Matrix ι ι 𝕜) :
    (∃ U V : specialUnitaryGroup ι 𝕜,
      B = (U : Matrix ι ι 𝕜) * A * (V : Matrix ι ι 𝕜)) ↔
      (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues ∧
        A.det = B.det := by
  constructor
  · rintro ⟨U, V, rfl⟩
    refine ⟨(exists_unitary_mul_mul_unitary_iff_singularValues_eq A _).mp
      ⟨⟨U, U.property.1⟩, ⟨V, V.property.1⟩, rfl⟩, ?_⟩
    rw [det_mul, det_mul, (mem_specialUnitaryGroup_iff.mp U.property).2,
      (mem_specialUnitaryGroup_iff.mp V.property).2, one_mul, mul_one]
  · rintro ⟨hσ, hdet⟩
    obtain ⟨U, V, hUV⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq A B).mpr hσ
    have hU := det_of_mem_unitary U.property
    have hV := det_of_mem_unitary V.property
    cases isEmpty_or_nonempty ι
    · exact ⟨⟨U, mem_specialUnitaryGroup_iff.mpr ⟨U.property, det_isEmpty⟩⟩,
        ⟨V, mem_specialUnitaryGroup_iff.mpr ⟨V.property, det_isEmpty⟩⟩, hUV⟩
    -- Correct the determinants of `U` and `V` by an element of the stabilizer of `A`.
    obtain ⟨X, Y, hX, hY, hXY⟩ := exists_unitary_mul_mul_unitary_eq_self A
      (Unitary.star_mem hU) (Unitary.star_mem hV) <| by
        refine or_iff_not_imp_left.mpr fun h ↦ ?_
        have : (U : Matrix ι ι 𝕜).det * (V : Matrix ι ι 𝕜).det = 1 := by
          have hB := congrArg det hUV
          rw [det_mul, det_mul, ← hdet] at hB
          apply mul_left_cancel₀ h
          linear_combination -hB
        rw [← star_mul', this, star_one]
    refine ⟨⟨U * X, mem_specialUnitaryGroup_iff.mpr ⟨(U * X).property, ?_⟩⟩,
      ⟨Y * V, mem_specialUnitaryGroup_iff.mpr ⟨(Y * V).property, ?_⟩⟩, ?_⟩
    · rw [det_mul, hX, Unitary.mul_star_self_of_mem hU]
    · rw [det_mul, hY, Unitary.star_mul_self_of_mem hV]
    · conv_lhs => rw [hUV, ← hXY]
      simp only [Matrix.mul_assoc]

end Matrix

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- The squared singular values stay within the operator-norm distance of the source Gram
matrix from a scalar matrix. Only source indices are included, so this applies to rectangular
matrices without interpreting the infinite zero tail as additional singular values. -/
theorem abs_sq_singularValues_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (a : ℝ) (i : Fin (Fintype.card n)) :
    |(toEuclideanLin A).singularValues i ^ 2 - a| ≤ ‖Aᴴ * A - a • 1‖ := by
  classical
  let T := toEuclideanLin A
  let j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    ⟨i, by simpa only [finrank_euclideanSpace] using i.isLt⟩
  let v := T.rightSingularBasis j
  have hv : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one j
  have hD : toEuclideanLin (Aᴴ * A - a • 1) =
      (LinearMap.adjoint T ∘ₗ T) - a • LinearMap.id := by
    rw [map_sub, LinearMapClass.map_smul_of_tower,
      ← toEuclideanLin_conjTranspose_eq_adjoint A]
    simp only [T, toEuclideanLin, toLpLin_mul_same, toLpLin_one]
  have hDv : toEuclideanLin (Aᴴ * A - a • 1) v =
      (((T.singularValues i ^ 2 - a : ℝ) : 𝕜)) • v := by
    rw [hD, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hTv : (LinearMap.adjoint T ∘ₗ T) v = ((T.singularValues i ^ 2 : ℝ) : 𝕜) • v :=
      T.adjoint_comp_self_rightSingularBasis j
    rw [hTv]
    simp [sub_smul]
  have hb : ‖toEuclideanLin (Aᴴ * A - a • 1) v‖ ≤ ‖Aᴴ * A - a • 1‖ * ‖v‖ :=
    l2_opNorm_mulVec (Aᴴ * A - a • 1) v
  simpa only [hDv, norm_smul, RCLike.norm_ofReal, hv, mul_one] using hb

end Matrix

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The singular values of an `m × n` matrix vanish from index `min (card m) (card n)` on. -/
theorem singularValues_toEuclideanLin_eq_zero_of_min_le (A : Matrix m n 𝕜) {i : ℕ}
    (hi : min (Fintype.card m) (Fintype.card n) ≤ i) : (toEuclideanLin A).singularValues i = 0 := by
  rcases min_le_iff.mp hi with hm | hn
  · exact LinearMap.singularValues_of_finrank_le_right _ (by rwa [finrank_euclideanSpace])
  · exact LinearMap.singularValues_of_finrank_le _ (by rwa [finrank_euclideanSpace])

/-- A matrix and its conjugate transpose have the same singular values. -/
@[simp]
theorem singularValues_toEuclideanLin_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) :
    (toEuclideanLin Aᴴ).singularValues = (toEuclideanLin A).singularValues := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- A real matrix and its transpose have the same singular values. -/
@[simp]
theorem singularValues_toEuclideanLin_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
  rw [← conjTranspose_eq_transpose_of_trivial, singularValues_toEuclideanLin_conjTranspose]

/-- The singular values of a matrix depend only on its Gram matrix `Aᴴ * A`: two matrices with
the same column index type and the same Gram matrix have the same singular values, whatever their
row index types. -/
theorem singularValues_toEuclideanLin_eq_of_conjTranspose_mul_self_eq {p : Type*} [Fintype p]
    {A : Matrix m n 𝕜} {B : Matrix p n 𝕜} (h : Aᴴ * A = Bᴴ * B) :
    (toEuclideanLin A).singularValues = (toEuclideanLin B).singularValues := by
  classical
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
  have hA := A.inner_toEuclideanLin_toEuclideanLin 1 x
  have hB := B.inner_toEuclideanLin_toEuclideanLin 1 x
  simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    inner_self_eq_norm_sq_to_K] at hA hB
  rw [h, ← hB] at hA
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast hA)

/-- Relabelling the rows of a matrix preserves its Gram matrix, hence its singular values. -/
private theorem singularValues_toEuclideanLin_submatrix_equiv_id {p : Type*} [Fintype p]
    (A : Matrix m n 𝕜) (e : p ≃ m) :
    (toEuclideanLin (A.submatrix e id)).singularValues = (toEuclideanLin A).singularValues :=
  singularValues_toEuclideanLin_eq_of_conjTranspose_mul_self_eq (by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id])

/-- Relabelling the rows and the columns of a matrix does not change its singular values. -/
@[simp]
theorem singularValues_toEuclideanLin_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] (A : Matrix m n 𝕜) (e : p ≃ m) (f : q ≃ n) :
    (toEuclideanLin (A.submatrix e f)).singularValues = (toEuclideanLin A).singularValues := by
  classical
  have hcols : (toEuclideanLin (A.submatrix id f)).singularValues =
      (toEuclideanLin A).singularValues := by
    rw [← singularValues_toEuclideanLin_conjTranspose, conjTranspose_submatrix,
      singularValues_toEuclideanLin_submatrix_equiv_id, singularValues_toEuclideanLin_conjTranspose]
  rw [← hcols, ← singularValues_toEuclideanLin_submatrix_equiv_id _ e, submatrix_submatrix,
    Function.id_comp, Function.comp_id]

/-- The rank of `A` is the number of its nonzero singular values. -/
theorem rank_eq_card_support_singularValues (A : Matrix m n 𝕜) :
    A.rank = (toEuclideanLin A).singularValues.support.card := by
  rw [LinearMap.card_support_singularValues, Matrix.rank_eq_finrank_range_toEuclideanLin]

open scoped ComplexConjugate in
/-- The singular expansion of the entries of a matrix:
`A r c = ∑ᵢ sᵢ(A) uᵢ(r) conj (vᵢ(c))`, with the left singular vectors `uᵢ` and the right singular
basis `vᵢ` of `A.toEuclideanLin`. -/
theorem apply_eq_sum_singularValues_mul (A : Matrix m n 𝕜) (r : m) (c : n) :
    A r c = ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
      (A.toEuclideanLin.singularValues i : 𝕜) * (A.toEuclideanLin.leftSingularVector i r *
        conj (A.toEuclideanLin.rightSingularBasis i c)) := by
  have h := congr($(A.toEuclideanLin.apply_eq_sum_singularValues_smul
    (EuclideanSpace.single c 1)) r)
  simpa [EuclideanSpace.inner_single_right, RCLike.real_smul_eq_coe_mul,
    mul_comm (conj ((A.toEuclideanLin.rightSingularBasis _) c))] using h

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm of `A` is the sum of its first `k` squared singular values
whenever `k` is at least the smaller matrix dimension. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (A : Matrix m n 𝕜) {k : ℕ}
    (hk : min (Fintype.card m) (Fintype.card n) ≤ k) :
    ‖A‖ ^ 2 = ∑ i ∈ Finset.range k, (toEuclideanLin A).singularValues i ^ 2 := by
  rw [← frobenius_toEuclideanLin, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    (toEuclideanLin A).sum_fin_singularValues (· ^ 2) (by simp)]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  intro i hi
  by_contra hik
  exact (Finsupp.mem_support_iff.mp hi) (singularValues_toEuclideanLin_eq_zero_of_min_le A
    (hk.trans (by simpa only [Finset.mem_range, not_lt] using hik)))

/-- **Frobenius norm.** The squared Frobenius norm of `A` is the sum of its squared singular
values `σ₀² + ⋯ + σ_{min m n - 1}²`. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i ∈ Finset.range (min (Fintype.card m) (Fintype.card n)),
      (toEuclideanLin A).singularValues i ^ 2 :=
  frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le A le_rfl

end Frobenius

/-- **Singular values of a Hermitian matrix.** The singular values of a Hermitian matrix are the
absolute values of its eigenvalues, as multisets. -/
theorem IsHermitian.singularValues_eq_abs_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (Finset.univ.val.map fun i : Fin (Fintype.card n) ↦ (toEuclideanLin A).singularValues i) =
      Finset.univ.val.map fun i ↦ |hA.eigenvalues₀ i| := by
  set d : n → 𝕜 := RCLike.ofReal ∘ hA.eigenvalues
  -- By the spectral theorem `A` is unitarily equivalent to the diagonal matrix of its eigenvalues.
  have hσ : A.toEuclideanLin.singularValues = (diagonal d).toEuclideanLin.singularValues := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Unitary.coe_star, singularValues_toEuclideanLin_mul_unitary,
      singularValues_toEuclideanLin_unitary_mul]
  -- List the eigenvalues by decreasing absolute value.
  let e := (Fintype.equivFin n).symm
  let π := (Tuple.sortDesc fun k ↦ |hA.eigenvalues (e k)|).trans e
  have hanti : Antitone fun k ↦ ‖d (π k)‖ := by
    intro a b hab
    simpa only [d, π, Function.comp_apply, RCLike.norm_ofReal, Equiv.trans_apply] using
      Tuple.antitone_sortDesc (fun k ↦ |hA.eigenvalues (e k)|) hab
  have hk (k : Fin (Fintype.card n)) :
      A.toEuclideanLin.singularValues k = |hA.eigenvalues (π k)| := by
    rw [hσ, toEuclideanLin_eq_toLin_orthonormal, singularValues_toLin_diagonal _ d π hanti k]
    simp [d]
  simp_rw [hk]
  have hπ : (Finset.univ.val.map fun k ↦ |hA.eigenvalues (π k)|) =
      Finset.univ.val.map fun j ↦ |hA.eigenvalues j| := by
    conv_rhs => rw [← Multiset.map_univ_val_equiv π]
    rw [Multiset.map_map]
    rfl
  -- The eigenvalues indexed by `n` and by `Fin (card n)` agree as multisets: both are the roots
  -- of the characteristic polynomial.
  have hroots := congrArg (Multiset.map fun z : 𝕜 ↦ |RCLike.re z|)
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hA.roots_charpoly_eq_eigenvalues₀)
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at hroots
  rw [hπ, hroots]


end Matrix
