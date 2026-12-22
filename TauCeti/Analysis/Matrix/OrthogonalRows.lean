/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Extending orthonormal rows to a unitary matrix

A matrix `V : Matrix m n 𝕜` over `𝕜 = ℝ` or `ℂ` with `V * Vᴴ = 1` has orthonormal rows. Given an
injection `e : m → n`, placing these rows at the indices `e i` and extending them to an orthonormal
basis of `EuclideanSpace 𝕜 n` exhibits `V` as the rows `e i` of a unitary matrix (an orthogonal
matrix when `𝕜 = ℝ`).

Dividing an arbitrary `M` by a square factor `T` of its Gram matrix `M * Mᴴ` leaves orthonormal
rows, so `M = T * Q.submatrix e id` for a unitary `Q`. This is the `LQ` decomposition of a matrix
of full row rank, and it is what factors a congruence by such a matrix into a rotation followed by
a coordinate selection.

The kernel of a matrix `C` contains `#κ` orthonormal vectors as soon as the rank of `C` plus `#κ` is
at most the number of columns of `C`.

## Main results

* `Matrix.exists_mul_conjTranspose_eq_one_and_submatrix_eq` — a matrix with orthonormal rows
  consists of some rows of a unitary matrix.
* `Matrix.exists_mul_conjTranspose_eq_one_and_eq_mul_submatrix` — a matrix is an invertible
  square factor of its Gram matrix times such a row selection.
* `Matrix.exists_orthogonal_mul_eq_mul_submatrix_one` — the same over `ℝ`, with the row selection
  written as a submatrix of the identity matrix times an invertible orthogonal matrix.
* `Matrix.exists_conjTranspose_mul_self_eq_one_and_mul_eq_zero`: orthonormal vectors in the kernel
  of a matrix of small rank.
* `Matrix.card_le_card_of_mul_eq_one`: a matrix with a left inverse has at least as many rows as
  columns, in particular a matrix with orthonormal columns
  (`Matrix.card_le_card_of_conjTranspose_mul_self_eq_one`).

## Attribution

`Matrix.exists_conjTranspose_mul_self_eq_one_and_mul_eq_zero` is adapted from
leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), file `src/New/Spanning/Frames/RealPlaceGauge.lean`,
declaration `New.Floors.exists_unitary_mul_submatrix_eq_zero`. There the vectors are columns of a
unitary matrix and `𝕜 = ℂ`; the proof here takes an orthonormal basis of the kernel.
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **A matrix with orthonormal rows is a row selection of a unitary matrix.** If `V * Vᴴ = 1` and
`e : m → n` is injective, then `V` consists of the rows `e i` of a unitary matrix `Q`. -/
theorem exists_mul_conjTranspose_eq_one_and_submatrix_eq (V : Matrix m n 𝕜) {e : m → n}
    (he : Function.Injective e) (hV : V * Vᴴ = 1) :
    ∃ Q : Matrix n n 𝕜, Q * Qᴴ = 1 ∧ Q.submatrix e id = V := by
  -- The conjugated rows of `V` are orthonormal; place them at the indices `e i`.
  set v : m → EuclideanSpace 𝕜 n := fun i ↦ WithLp.toLp 2 (star (V i)) with hv
  have horth : Orthonormal 𝕜 v := by
    rw [← gram_eq_one_iff_orthonormal, ← hV]
    ext i j
    simp [hv, gram_apply, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply, dotProduct, mul_comm]
  have horth' : Orthonormal 𝕜 ((Set.range e).domRestrict (Function.extend e v 0)) := by
    convert horth.comp _ (Equiv.ofInjective e he).symm.injective
    ext ⟨_, i, rfl⟩ : 1
    simp [he.extend_apply]
  -- Extend them to an orthonormal basis `b`; the conjugated rows of `b` form `Q`.
  obtain ⟨b, hb⟩ := horth'.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨((EuclideanSpace.basisFun n 𝕜).toBasis.toMatrix b)ᴴ, by simp, ?_⟩
  ext i j
  simp [Module.Basis.toMatrix_apply, hb _ (Set.mem_range_self i), he.extend_apply, hv]

/-- **A matrix is a square factor of its Gram matrix times a row selection of a unitary matrix.**
If `T * Tᴴ = M * Mᴴ` with `T` invertible and `e : m → n` injective, then `T⁻¹ * M` has orthonormal
rows, hence consists of the rows `e i` of a unitary matrix `Q`, and `M = T * Q.submatrix e id`.
This is the `LQ` decomposition of a matrix of full row rank. -/
theorem exists_mul_conjTranspose_eq_one_and_eq_mul_submatrix [Fintype m] (M : Matrix m n 𝕜)
    {e : m → n} (he : Function.Injective e) {T : Matrix m m 𝕜} (hTdet : T.det ≠ 0)
    (hT : T * Tᴴ = M * Mᴴ) :
    ∃ Q : Matrix n n 𝕜, Q * Qᴴ = 1 ∧ M = T * Q.submatrix e id := by
  have := T.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 hTdet)
  have hVV : T⁻¹ * M * (T⁻¹ * M)ᴴ = 1 :=
    calc T⁻¹ * M * (T⁻¹ * M)ᴴ = T⁻¹ * (M * Mᴴ) * T⁻¹ᴴ := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [← hT, conjTranspose_nonsing_inv]
  obtain ⟨Q, hQ, hQV⟩ := exists_mul_conjTranspose_eq_one_and_submatrix_eq (T⁻¹ * M) he hVV
  exact ⟨Q, hQ, by simp [hQV, ← Matrix.mul_assoc]⟩

/-- **A matrix is an invertible square factor times a row selection of an orthogonal matrix.** Over
`ℝ`, if `T * Tᵀ = A * Aᵀ` with `T` invertible and `e : m → n` injective, then `A = T * (E * Q)`
for a row selection `E` of the identity matrix at the indices `e i` and an invertible orthogonal
matrix `Q`. -/
theorem exists_orthogonal_mul_eq_mul_submatrix_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {e : m → n} (he : Function.Injective e) (A : Matrix m n ℝ)
    (Tm : Matrix m m ℝ) (hTm : Tm.det ≠ 0) (hA : Tm * Tmᵀ = A * Aᵀ) :
    ∃ Q : Matrix n n ℝ, Q * Qᵀ = 1 ∧ Q.det ≠ 0 ∧
      A = Tm * ((1 : Matrix n n ℝ).submatrix e id * Q) := by
  obtain ⟨Q, hQ, hQfac⟩ := exists_mul_conjTranspose_eq_one_and_eq_mul_submatrix A he hTm
    (by simpa using hA)
  rw [conjTranspose_eq_transpose_of_trivial] at hQ
  refine ⟨Q, hQ, det_ne_zero_of_right_inverse hQ, ?_⟩
  have hsel : (1 : Matrix n n ℝ).submatrix e id * Q = Q.submatrix e id := by
    simpa using one_submatrix_mul e (Equiv.refl n) Q
  rw [hsel, hQfac]

omit [DecidableEq n] in
/-- A matrix with a left inverse has at least as many rows as columns. -/
theorem card_le_card_of_mul_eq_one {R κ : Type*} [CommRing R] [Nontrivial R] [Fintype κ]
    [DecidableEq κ] {B : Matrix κ n R} {A : Matrix n κ R} (h : B * A = 1) :
    Fintype.card κ ≤ Fintype.card n := by
  have h_rank := (rank_mul_le_right B A).trans A.rank_le_card_height
  rwa [h, rank_one] at h_rank

omit [DecidableEq n] in
/-- A matrix with orthonormal columns has at least as many rows as columns. -/
theorem card_le_card_of_conjTranspose_mul_self_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {O : Matrix n κ 𝕜} (hO : Oᴴ * O = 1) : Fintype.card κ ≤ Fintype.card n :=
  card_le_card_of_mul_eq_one hO

omit [DecidableEq m] [DecidableEq n] in
/-- **The kernel of a matrix of small rank contains many orthonormal vectors.** If the rank of `C`
plus the size of `κ` is at most the number of columns of `C`, then there is a matrix `O` with
orthonormal columns indexed by `κ` and `C * O = 0`. -/
theorem exists_conjTranspose_mul_self_eq_one_and_mul_eq_zero {κ : Type*} [Fintype κ]
    [DecidableEq κ] (C : Matrix m n 𝕜) (hC : C.rank + Fintype.card κ ≤ Fintype.card n) :
    ∃ O : Matrix n κ 𝕜, Oᴴ * O = 1 ∧ C * O = 0 := by
  -- `K` is the kernel of `C` in Euclidean space; take `#κ` vectors of an orthonormal basis of `K`.
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
    LinearMap.ker (C.mulVecLin ∘ₗ (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).toLinearMap)
  have hK : Fintype.card κ ≤ Module.finrank 𝕜 K := by
    have h : Module.finrank 𝕜 (LinearMap.range (C.mulVecLin ∘ₗ
        (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).toLinearMap)) + Module.finrank 𝕜 K = _ :=
      LinearMap.finrank_range_add_finrank_ker _
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), finrank_range_mulVecLin,
      finrank_euclideanSpace] at h
    omega
  obtain ⟨f⟩ : Nonempty (κ ↪ Fin (Module.finrank 𝕜 K)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hK)
  let b : κ → EuclideanSpace 𝕜 n := fun k ↦ (stdOrthonormalBasis 𝕜 K (f k) : K)
  have hb : Orthonormal 𝕜 b :=
    ((stdOrthonormalBasis 𝕜 K).orthonormal.comp_linearIsometry K.subtypeₗᵢ).comp f f.injective
  refine ⟨of fun i k ↦ b k i, ?_, ?_⟩
  · rw [← gram_eq_one_iff_orthonormal] at hb
    rw [← hb]
    ext i j
    simp [gram_apply, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply', -RCLike.inner_apply]
  · have hK_mem (x : EuclideanSpace 𝕜 n) : x ∈ K ↔ C *ᵥ x.ofLp = 0 := by simp [K]
    ext i k
    exact congrFun ((hK_mem _).1 (stdOrthonormalBasis 𝕜 K (f k)).property) i

end Matrix
