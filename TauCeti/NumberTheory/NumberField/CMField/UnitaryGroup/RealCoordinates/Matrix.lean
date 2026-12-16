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

## Main results

* `TauCeti.CMType.realMatrix_mul`, `TauCeti.CMType.conjTranspose_realMatrix`,
  `TauCeti.CMType.realMatrix_one`: `Φ(M N) = Φ(M) Φ(N)`, `Φ(M)ᴴ = Φ(Mᴴ)` and `Φ(1) = 1`.
* `TauCeti.CMType.conjTranspose_realMatrix_mul_self`: for `Mᴴ M = 1`, the real matrix has
  orthonormal columns, so it keeps the Gaussian and, for square `M`, the Fock measure
  (`TauCeti.Fock.gaussian_mulVec_of_conjTranspose_mul_self`,
  `TauCeti.Fock.measurePreserving_mulVec_of_conjTranspose_mul_self`).
* `TauCeti.WeilData.realCoord_realMatrix_mulVec`, `TauCeti.WeilData.realVec_realMatrix_mulVec`:
  `κ(Φ(M) y) = M κ(y)`, and the same for real vectors.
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
open scoped NumberField.AdeleRing ComplexConjugate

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

/-- For a matrix `M` over `E_∞` with `Mᴴ M = 1`, the real matrix of `M` has orthonormal columns:
`Φ(M)ᴴ Φ(M) = 1`. -/
theorem conjTranspose_realMatrix_mul_self [Fintype n] [DecidableEq m]
    {M : Matrix n m (InfiniteAdeleRing E)} (hM : Mᴴ * M = 1) :
    (Φ.realMatrix M)ᴴ * Φ.realMatrix M = 1 := by
  rw [conjTranspose_realMatrix, ← realMatrix_mul, hM, realMatrix_one]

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

/-- The real vector of `realMatrix(M) y` is the adelic matrix pair `(M, M_f)` applied to the
real vector of `y`, for any finite part `M_f`. -/
theorem realVec_realMatrix_mulVec
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) (y : InfinitePlace E × m → ℂ) :
    W.realVec (Φ.realMatrix M.1 *ᵥ y) = M.adelicMulVec (W.realVec y) := by
  rw [realVec_apply, realVec_apply, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    mulVec_zero]

/-- For the blocks `M_l`, `M_k`, `M_ι` of an adelic matrix `M` on `(p ⊕ p) ⊕ n₀`, the real vector
of `Φ(M_l) a + Φ(M_ι) w + Φ(M_k) b` is `M` applied to the real vectors of `a`, `b` and `w` placed in
the three blocks. -/
theorem realVec_realMatrix_mulVec_add_add {n₀ p : Type*} [Fintype n₀] [Fintype p]
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E])
    (a b : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ) :
    W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inl)) *ᵥ a +
        Φ.realMatrix (M.1.submatrix id Sum.inr) *ᵥ w +
        Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inr)) *ᵥ b) =
      M.adelicMulVec (Sum.elim (Sum.elim (W.realVec a).1 (W.realVec b).1) (W.realVec w).1,
        Sum.elim (Sum.elim (W.realVec a).2 (W.realVec b).2) (W.realVec w).2) := by
  simp only [realVec_apply, map_add, realCoord_realMatrix_mulVec, Prod.adelicMulVec_apply,
    Sum.elim_zero_zero, mulVec_zero]
  congr 1
  ext i : 1
  simp only [Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type, submatrix_apply, id,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **Block coordinates of a real vector.** Let `M` be an adelic matrix on `(p ⊕ p) ⊕ n₀` with
blocks `M_l`, `M_k`, `M_ι` and `M_∞ M_∞ᴴ = 1`. A real vector `y` is `M` applied to the real vectors
of its block coordinates `Φ(M_l)ᴴ y`, `Φ(M_k)ᴴ y` and `Φ(M_ι)ᴴ y`. -/
theorem realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one {n₀ p : Type*} [Fintype n]
    [DecidableEq n] [Fintype n₀] [Fintype p]
    (M : Matrix n ((p ⊕ p) ⊕ n₀) (InfiniteAdeleRing E) × Matrix n ((p ⊕ p) ⊕ n₀) 𝔸ᶠ[E])
    (hM : M.1 * M.1ᴴ = 1) (y : InfinitePlace E × n → ℂ) :
    W.realVec y = M.adelicMulVec
      (Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).1
          (W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).1)
          (W.realVec (Φ.realMatrix (M.1.submatrix id Sum.inr)ᴴ *ᵥ y)).1,
        Sum.elim (Sum.elim
          (W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inl))ᴴ *ᵥ y)).2
          (W.realVec (Φ.realMatrix (M.1.submatrix id (Sum.inl ∘ Sum.inr))ᴴ *ᵥ y)).2)
          (W.realVec (Φ.realMatrix (M.1.submatrix id Sum.inr)ᴴ *ᵥ y)).2) := by
  -- `y = Φ(M_∞) Φ(M_∞)ᴴ y`, and the coordinates `Φ(M_∞)ᴴ y` split into the three blocks
  conv_lhs => rw [← one_mulVec y, ← CMType.realMatrix_one, ← hM, CMType.realMatrix_mul,
    ← mulVec_mulVec, realVec_realMatrix_mulVec W M]
  congr 1
  ext ((i | i) | i) : 2 <;> simp only [realVec_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  all_goals
    funext w
    simp only [realCoord_apply, CMType.realMatrix_mulVec_apply, conjTranspose_apply,
      submatrix_apply, id, Function.comp_apply]

end WeilData

end TauCeti
