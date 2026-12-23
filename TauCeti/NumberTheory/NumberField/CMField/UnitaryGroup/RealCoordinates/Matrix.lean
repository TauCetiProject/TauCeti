/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates

/-!
# The real matrix of a matrix over the infinite adeles

Let `E` be a CM field with a CM type `Φ`. A matrix `M` over `E_∞` acts on the real coordinates
`ℂ^{Φ × m}` through its **real matrix**, the block diagonal complex matrix whose block at the
infinite place `w` is `Φ_w(M_w)`. The real coordinates `κ` of Weil data carry the real matrix to
`M`, and the real matrix is multiplicative and commutes with the conjugate transpose, so a matrix
`M` with `Mᴴ M = 1` has a real matrix with orthonormal columns. These are the changes of variables
that move integrals over the real coordinates to the coordinates of a unitary frame.

## Main definitions

* `TauCeti.CMType.realMatrix`: the real matrix `Φ(M)` of a matrix `M` over `E_∞`.
* `TauCeti.CMType.realMatrixL`, `TauCeti.CMType.realMatrixK`, `TauCeti.CMType.realMatrixI`: the
  real matrices of the blocks `M_l`, `M_k`, `M_ι` of a matrix on `(p ⊕ p) ⊕ n₀`.
* `TauCeti.WeilData.realBlockVec`: the adelic vector on `(p ⊕ p) ⊕ n₀` with three real vectors in
  the blocks.

## Main results

* `TauCeti.CMType.realMatrix_mul`, `TauCeti.CMType.conjTranspose_realMatrix`,
  `TauCeti.CMType.realMatrix_one`: `Φ(M N) = Φ(M) Φ(N)`, `Φ(M)ᴴ = Φ(Mᴴ)` and `Φ(1) = 1`.
* `TauCeti.CMType.realMatrix_diagonal_intCast`: the real matrix of a diagonal matrix of signs is the
  matrix of the signs repeated at every place.
* `TauCeti.CMType.realMatrixL_mulVec_add_realMatrixI_mulVec_add_realMatrixK_mulVec`:
  `Φ(M_l) a + Φ(M_ι) u + Φ(M_k) b` is `Φ(M)` applied to the vector with blocks `a`, `b`, `u`.
* `TauCeti.CMType.realMatrix_kronecker_transpose_mulVec_apply`,
  `TauCeti.CMType.of_realMatrix_kronecker_transpose_mulVec`: `Φ(M ⊗ Nᵀ) y = (M_w y_w N_w)_w`.
* `TauCeti.CMType.conjTranspose_realMatrix_mul_self`: for `Mᴴ M = 1`, the real matrix has
  orthonormal columns, so it keeps the Gaussian and, for square `M`, the Fock measure
  (`TauCeti.Fock.gaussian_mulVec_of_conjTranspose_mul_self`,
  `TauCeti.Fock.measurePreserving_mulVec_of_conjTranspose_mul_self`).
* `TauCeti.WeilData.realCoord_realMatrix_mulVec`, `TauCeti.WeilData.realVec_realMatrix_mulVec`:
  `κ(Φ(M) y) = M κ(y)`, and the same for real vectors.
* `TauCeti.WeilData.of_realCoord_symm_vec_transpose`: the real
  coordinates of the entries of a matrix.
* `TauCeti.WeilData.det_inv_realScale_smul_map`, `TauCeti.WeilData.isUnit_inv_realScale_smul_map`:
  the determinant of the real coordinates of a square matrix, and their invertibility.
* `TauCeti.WeilData.realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one`: for `M_∞ M_∞ᴴ = 1`, a
  real vector is `M` applied to the real vectors of its block coordinates `Φ(M_l)ᴴ y`, `Φ(M_k)ᴴ y`,
  `Φ(M_ι)ᴴ y`.

## References

Ported from `New.Space.Splitting.realMatrix`, `New.Space.Splitting.realMatrix_mulVec_apply` and
`New.Space.Splitting.realVec_realMatrix_mulVec` in `src/Lib/Weil/MixedModel/RealTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The block identities
`realVec_realMatrix_mulVec_add_add` and `realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one` are
steps of the proof of `New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq` in the
same file.
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing ComplexConjugate

namespace TauCeti

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)
  [DecidableEq (InfinitePlace E)] {n m : Type*}

/-- The **real matrix** of a matrix `M` over `E_∞`: the block diagonal complex matrix on
`ℂ^{Φ × m} → ℂ^{Φ × n}` whose block at the infinite place `w` is `Φ_w(M_w)`. It is Mathlib's
`Matrix.blockDiagonal` of the blocks `Φ_w(M_w)`, with rows and columns reindexed from `n × Φ` to
`Φ × n`. -/
def realMatrix (M : Matrix n m (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × m) ℂ :=
  reindex (Equiv.prodComm n _) (Equiv.prodComm m _)
    (blockDiagonal fun w ↦ M.map (Φ.infiniteAdeleToComplex w))

omit [NumberField E] [IsCMField E] in
theorem realMatrix_apply (M : Matrix n m (InfiniteAdeleRing E)) (x : InfinitePlace E × n)
    (y : InfinitePlace E × m) :
    Φ.realMatrix M x y = if x.1 = y.1 then Φ.infiniteAdeleToComplex x.1 (M x.2 y.2) else 0 := by
  obtain ⟨w, i⟩ := x
  obtain ⟨v, j⟩ := y
  simp [realMatrix, blockDiagonal_apply]

omit [IsCMField E] in
/-- The real matrix of `M` acts at the place `w` as `Φ_w(M_w)`. -/
theorem realMatrix_mulVec_apply [Fintype m] (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) (w : InfinitePlace E) (i : n) :
    (Φ.realMatrix M *ᵥ y) (w, i) = ∑ j, Φ.infiniteAdeleToComplex w (M i j) * y (w, j) := by
  simp only [mulVec, dotProduct, realMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single w (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
  simp

omit [IsCMField E] in
/-- The real matrix is multiplicative: `Φ(M N) = Φ(M) Φ(N)`. -/
@[simp]
theorem realMatrix_mul [Fintype m] {k : Type*} (M : Matrix n m (InfiniteAdeleRing E))
    (N : Matrix m k (InfiniteAdeleRing E)) :
    Φ.realMatrix (M * N) = Φ.realMatrix M * Φ.realMatrix N := by
  simp only [realMatrix, reindex_apply, submatrix_mul_equiv, ← blockDiagonal_mul, Matrix.map_mul]

/-- The real matrix commutes with the conjugate transpose: `Φ(M)ᴴ = Φ(Mᴴ)`. -/
@[simp]
theorem conjTranspose_realMatrix (M : Matrix n m (InfiniteAdeleRing E)) :
    (Φ.realMatrix M)ᴴ = Φ.realMatrix Mᴴ := by
  have h (w : InfinitePlace E) : (M.map (Φ.infiniteAdeleToComplex w))ᴴ =
      Mᴴ.map (Φ.infiniteAdeleToComplex w) :=
    (conjTranspose_map _ (Φ.infiniteAdeleToComplex_star w)).symm
  simp only [realMatrix, conjTranspose_reindex, blockDiagonal_conjTranspose, h]

omit [NumberField E] [IsCMField E] in
/-- The real matrix of the identity is the identity. -/
@[simp]
theorem realMatrix_one [DecidableEq n] :
    Φ.realMatrix (1 : Matrix n n (InfiniteAdeleRing E)) = 1 := by
  simp only [realMatrix, Matrix.map_one _ (map_zero _) (map_one _), reindex_apply]
  rw [← Pi.one_def, blockDiagonal_one, submatrix_one_equiv]

omit [NumberField E] [IsCMField E] in
/-- The real matrix of the diagonal matrix of the signs `s` is the matrix of the signs `s` repeated
at every infinite place. -/
@[simp]
theorem realMatrix_diagonal_intCast [DecidableEq n] (s : n → ℤˣ) :
    Φ.realMatrix (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) := by
  ext ⟨w, i⟩ ⟨v, j⟩
  rw [realMatrix_apply, Fock.signMatrix_eq_diagonal]
  by_cases hw : w = v <;> by_cases hi : i = j <;> simp [hw, hi]

omit [IsCMField E] in
/-- The real matrix of `M ⊗ Nᵀ` sends a family of matrices `y_w` to the family `M_w y_w N_w`, for
the matrices `M_w` and `N_w` read in `ℂ` through `Φ_w`. -/
theorem realMatrix_kronecker_transpose_mulVec_apply [Fintype n] [Fintype m] {a b : Type*}
    (M : Matrix a n (InfiniteAdeleRing E)) (N : Matrix m b (InfiniteAdeleRing E))
    (y : InfinitePlace E × n × m → ℂ) (w : InfinitePlace E) (i : a) (j : b) :
    (Φ.realMatrix (M ⊗ₖ Nᵀ) *ᵥ y) (w, i, j) =
      (M.map (Φ.infiniteAdeleToComplex w) * of (fun i j ↦ y (w, i, j)) *
        N.map (Φ.infiniteAdeleToComplex w)) i j := by
  calc (Φ.realMatrix (M ⊗ₖ Nᵀ) *ᵥ y) (w, i, j)
      = ((M.map (Φ.infiniteAdeleToComplex w) ⊗ₖ Nᵀ.map (Φ.infiniteAdeleToComplex w)) *ᵥ
          vec (of fun i j ↦ y (w, i, j))ᵀ) (i, j) := by
        rw [realMatrix_mulVec_apply]
        simp [mulVec, dotProduct, vec]
    _ = _ := by
        rw [kronecker_mulVec_vec, transpose_map, ← transpose_mul, ← transpose_mul,
          ← Matrix.mul_assoc]
        simp only [vec, transpose_apply]

omit [IsCMField E] in
/-- The real matrix of `M ⊗ Nᵀ` on the matrix at one infinite place: it is `M_w y_w N_w`. -/
theorem of_realMatrix_kronecker_transpose_mulVec [Fintype n] [Fintype m] {a b : Type*}
    (M : Matrix a n (InfiniteAdeleRing E)) (N : Matrix m b (InfiniteAdeleRing E))
    (y : InfinitePlace E × n × m → ℂ) (w : InfinitePlace E) :
    (of fun i j ↦ (Φ.realMatrix (M ⊗ₖ Nᵀ) *ᵥ y) (w, i, j)) =
      M.map (Φ.infiniteAdeleToComplex w) * of (fun i j ↦ y (w, i, j)) *
        N.map (Φ.infiniteAdeleToComplex w) :=
  Matrix.ext fun i j ↦ Φ.realMatrix_kronecker_transpose_mulVec_apply M N y w i j

/-- For a matrix `M` over `E_∞` with `Mᴴ M = 1`, the real matrix of `M` has orthonormal columns:
`Φ(M)ᴴ Φ(M) = 1`. -/
theorem conjTranspose_realMatrix_mul_self [Fintype n] [DecidableEq m]
    {M : Matrix n m (InfiniteAdeleRing E)} (hM : Mᴴ * M = 1) :
    (Φ.realMatrix M)ᴴ * Φ.realMatrix M = 1 := by
  rw [conjTranspose_realMatrix, ← realMatrix_mul, hM, realMatrix_one]

section Blocks

variable {p n₀ : Type*}

/-- The real matrix `Φ(M_l)` of the `l`-block `M_l` of a matrix `M` on `(p ⊕ p) ⊕ n₀`: the
columns of the first copy of `p`. -/
abbrev realMatrixL (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × p) ℂ :=
  Φ.realMatrix (M.submatrix id (Sum.inl ∘ Sum.inl))

/-- The real matrix `Φ(M_k)` of the `k`-block `M_k` of a matrix `M` on `(p ⊕ p) ⊕ n₀`: the
columns of the second copy of `p`. -/
abbrev realMatrixK (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × p) ℂ :=
  Φ.realMatrix (M.submatrix id (Sum.inl ∘ Sum.inr))

/-- The real matrix `Φ(M_ι)` of the core block `M_ι` of a matrix `M` on `(p ⊕ p) ⊕ n₀`: the
columns of `n₀`. -/
abbrev realMatrixI (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E)) :
    Matrix (InfinitePlace E × n) (InfinitePlace E × n₀) ℂ :=
  Φ.realMatrix (M.submatrix id Sum.inr)

omit [IsCMField E] in
/-- For the blocks `M_l`, `M_k`, `M_ι` of a matrix `M` on `(p ⊕ p) ⊕ n₀`, the vector
`Φ(M_l) a + Φ(M_ι) u + Φ(M_k) b` is `Φ(M)` applied to the vector with `a`, `b` and `u` in the three
blocks. -/
theorem realMatrixL_mulVec_add_realMatrixI_mulVec_add_realMatrixK_mulVec [Fintype p] [Fintype n₀]
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E)) (a b : InfinitePlace E × p → ℂ)
    (u : InfinitePlace E × n₀ → ℂ) :
    Φ.realMatrixL M *ᵥ a + Φ.realMatrixI M *ᵥ u + Φ.realMatrixK M *ᵥ b =
      Φ.realMatrix M *ᵥ fun x ↦
        Sum.elim (Sum.elim (fun i ↦ a (x.1, i)) fun i ↦ b (x.1, i)) (fun i ↦ u (x.1, i)) x.2 := by
  ext ⟨w, i⟩
  simp only [Pi.add_apply, realMatrix_mulVec_apply, Fintype.sum_sum_type, submatrix_apply, id,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  ring

end Blocks

end CMType

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {n m : Type*} [Fintype m]

/-- The real coordinates carry the real matrix of `M` to `M`:
`κ(realMatrix(M) y) = M κ(y)`. -/
theorem realCoord_realMatrix_mulVec (M : Matrix n m (InfiniteAdeleRing E))
    (y : InfinitePlace E × m → ℂ) :
    W.realCoord (Φ.realMatrix M *ᵥ y) = M *ᵥ W.realCoord y := by
  ext i : 1
  refine funext fun w ↦ (Φ.completionRingEquiv w).injective ?_
  rw [CMType.completionRingEquiv_apply, CMType.completionRingEquiv_apply,
    completionEmbedding_realCoord_apply, CMType.realMatrix_mulVec_apply,
    ← CMType.infiniteAdeleToComplex_apply, mulVec, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, CMType.infiniteAdeleToComplex_apply (a := W.realCoord y j),
    completionEmbedding_realCoord_apply]
  ring

omit [DecidableEq (InfinitePlace E)] in
/-- The real coordinates of the entries of a matrix `Z` over `E_∞`, read as a matrix at the infinite
place `w`, are `r_w⁻¹ Φ_w(Z_w)`, with `r_w` the real scale `TauCeti.WeilData.realScale` at `w`. -/
theorem of_realCoord_symm_vec_transpose {a b : Type*} (Z : Matrix a b (InfiniteAdeleRing E))
    (w : InfinitePlace E) :
    of (fun i j ↦ W.realCoord.symm (vec Zᵀ) (w, i, j)) =
      (W.realScale w : ℂ)⁻¹ • Z.map (Φ.infiniteAdeleToComplex w) := by
  ext i j
  simp [vec]

omit [DecidableEq (InfinitePlace E)] in
/-- The determinant of the real coordinates `r_w⁻¹ Φ_w(B_w)` of a square matrix `B` over `E_∞` is
`r_w^{-|b|} Φ_w(det B)_w`. -/
theorem det_inv_realScale_smul_map {b : Type*} [Fintype b] [DecidableEq b]
    (B : Matrix b b (InfiniteAdeleRing E)) (w : InfinitePlace E) :
    ((W.realScale w : ℂ)⁻¹ • B.map (Φ.infiniteAdeleToComplex w)).det =
      (W.realScale w : ℂ)⁻¹ ^ Fintype.card b * Φ.infiniteAdeleToComplex w B.det := by
  rw [det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

omit [DecidableEq (InfinitePlace E)] in
/-- The real coordinates `r_w⁻¹ Φ_w(B_w)` of an invertible matrix `B` over `E_∞` are
invertible. -/
theorem isUnit_inv_realScale_smul_map {b : Type*} [Fintype b] [DecidableEq b]
    (B : GL b (InfiniteAdeleRing E)) (w : InfinitePlace E) :
    IsUnit ((W.realScale w : ℂ)⁻¹ •
      (B : Matrix b b (InfiniteAdeleRing E)).map (Φ.infiniteAdeleToComplex w)) := by
  have h : ((W.realScale w : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (W.realScale_pos w).ne')
  simpa only [Units.smul_def, Units.val_mk0, RingHom.mapMatrix_apply] using
    (B.isUnit.map (Φ.infiniteAdeleToComplex w).mapMatrix).smul (Units.mk0 _ h)

/-- The real vector of `realMatrix(M) y` is the adelic matrix pair `(M, M_f)` applied to the
real vector of `y`, for any finite part `M_f`. -/
theorem realVec_realMatrix_mulVec
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) (y : InfinitePlace E × m → ℂ) :
    W.realVec (Φ.realMatrix M.1 *ᵥ y) = M.adelicMulVec (W.realVec y) := by
  rw [realVec_apply, realVec_apply, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    mulVec_zero]

section Blocks

variable {n₀ p : Type*}

/-- The adelic vector on `(p ⊕ p) ⊕ n₀` with the real vectors of `a`, `b` and `w` in the three
blocks. -/
abbrev realBlockVec (a b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
    (((p ⊕ p) ⊕ n₀) → InfiniteAdeleRing E) × (((p ⊕ p) ⊕ n₀) → 𝔸ᶠ[E]) :=
  (Sum.elim (Sum.elim (W.realVec a).1 (W.realVec b).1) (W.realVec w).1,
    Sum.elim (Sum.elim (W.realVec a).2 (W.realVec b).2) (W.realVec w).2)

variable [Fintype n₀] [Fintype p]

/-- For the blocks `M_l`, `M_k`, `M_ι` of an adelic matrix `M` on `(p ⊕ p) ⊕ n₀`, the real vector
of `Φ(M_l) a + Φ(M_ι) w + Φ(M_k) b` is `M` applied to the real vectors of `a`, `b` and `w` placed in
the three blocks. -/
theorem realVec_realMatrix_mulVec_add_add
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E])
    (a b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
    W.realVec (Φ.realMatrixL M.1 *ᵥ a + Φ.realMatrixI M.1 *ᵥ w + Φ.realMatrixK M.1 *ᵥ b) =
      M.adelicMulVec (W.realBlockVec a b w) := by
  simp only [realBlockVec, realVec_apply, map_add, realCoord_realMatrix_mulVec,
    Prod.adelicMulVec_apply, Sum.elim_zero_zero, mulVec_zero]
  congr 1
  ext i : 1
  simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, submatrix_apply, id,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **Block coordinates of a real vector.** Let `M` be an adelic matrix on `(p ⊕ p) ⊕ n₀` with
blocks `M_l`, `M_k`, `M_ι` and `M_∞ M_∞ᴴ = 1`. A real vector `y` is `M` applied to the real vectors
of its block coordinates `Φ(M_l)ᴴ y`, `Φ(M_k)ᴴ y` and `Φ(M_ι)ᴴ y`. -/
theorem realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one [Fintype n] [DecidableEq n]
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E])
    (hM : M.1 * M.1ᴴ = 1) (y : InfinitePlace E × n → ℂ) :
    W.realVec y = M.adelicMulVec (W.realBlockVec ((Φ.realMatrixL M.1)ᴴ *ᵥ y)
      ((Φ.realMatrixK M.1)ᴴ *ᵥ y) ((Φ.realMatrixI M.1)ᴴ *ᵥ y)) := by
  -- `y = Φ(M_∞) Φ(M_∞)ᴴ y`, and the coordinates `Φ(M_∞)ᴴ y` split into the three blocks
  conv_lhs => rw [← one_mulVec y, ← CMType.realMatrix_one, ← hM, CMType.realMatrix_mul,
    ← mulVec_mulVec, realVec_realMatrix_mulVec W M]
  congr 1
  ext ((i | i) | i) : 2 <;> simp only [realVec_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  all_goals
    funext w
    simp only [CMType.realMatrixL, CMType.realMatrixK, CMType.realMatrixI, realCoord_apply,
      CMType.conjTranspose_realMatrix, CMType.realMatrix_mulVec_apply, conjTranspose_apply,
      submatrix_apply, id, Function.comp_apply]

end Blocks

end WeilData

end TauCeti
