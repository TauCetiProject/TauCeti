/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- Non-public: diagonal-matrix-unit multiplication identities.
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Factorizations involving diagonal matrices

* `Matrix.exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul`: if a square matrix `ε` over a field `K`
  admits a two-sided factorization `ε = k * diagonal d * k'` with `k, k' : GL n K`, `d j = 0`, and
  `d i ≠ 0`, then every conjugated elementary matrix `1 + k * single i j c * k⁻¹` can be written in
  the form `1 + ε * Y * (1 - ε)`.
* `RingHom.semiconjBy_diagonal_of_mul_eq_mul_diagonal`: if `U * Y = W * diagonal d` after an
  injective ring homomorphism `ιB : B →+* FracB`, then `U * Y` semiconjugates any diagonal matrix
  `diagonal p` to `W * diagonal p * W⁻¹`.
* `Matrix.eq_of_mul_eq_mul_diagonal_of_apply_ne_zero`: over a commutative semiring in
  which nonzero elements can be cancelled, if `M * P = P * diagonal d` with `P` invertible, `M`
  block diagonal and the `d i` pairwise distinct, then each column of `P` is supported in one block.

## Provenance

* `exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul` is extracted from the unipotent factorization
  step of `New.Variety.exists_eq_one_add_mul_mul_and_map_trace_ne_zero` in
  `src/Lib/GaloisRep/Main/CuspidalTypes.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean>, commit `72fead1`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), stated for an arbitrary field `K` and two-sided diagonal
  factorization.
* `RingHom.semiconjBy_diagonal_of_mul_eq_mul_diagonal` is adapted and generalized from
  `New.Period.semiconjBy_jumpProjector_of_mul_eq_hodgeMatrix` in
  `src/Lib/PadicHodge/Limit/TraceLimit.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

/-- If `ε = k * diagonal d * k'` over a field `K` with `d j = 0` and `d i ≠ 0`, then for every
`c : K` the conjugated elementary matrix `1 + k * single i j c * k⁻¹` has the form
`1 + ε * Y * (1 - ε)`. -/
theorem exists_eq_one_add_mul_sub_of_eq_mul_diagonal_mul {K n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {ε : Matrix n n K} {k k' : GL n K} {d : n → K}
    (hε : ε = k.val * diagonal d * k'.val) {i j : n} (hj : d j = 0) (hi : d i ≠ 0) (c : K) :
    ∃ Y : Matrix n n K, 1 + k.val * Matrix.single i j c * k⁻¹.val = 1 + ε * Y * (1 - ε) := by
  let s : Matrix n n K := Matrix.single i j ((d i)⁻¹ * c)
  have hs_diag : s * diagonal d = 0 := by
    simp [s, TauCeti.single_mul_diagonal, hj]
  have hdiag_s : diagonal d * s = Matrix.single i j c := by
    simp [s, TauCeti.diagonal_mul_single, hi]
  refine ⟨k'⁻¹.val * s * k⁻¹.val, ?_⟩
  have h1 : (k.val * diagonal d * k'.val) * (k'⁻¹.val * s * k⁻¹.val) =
      k.val * (diagonal d * s) * k⁻¹.val := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have h2 : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) = 0 := by
    have hassoc : (k.val * (diagonal d * s) * k⁻¹.val) * (k.val * diagonal d * k'.val) =
        k.val * diagonal d * (s * diagonal d) * k'.val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [hassoc, hs_diag, Matrix.mul_zero, Matrix.zero_mul]
  rw [← hdiag_s, hε, h1, mul_sub, mul_one, h2, sub_zero]

/-- Over a commutative semiring in which nonzero elements can be cancelled, for example a domain or
`ℕ`, an eigenvector of a block-diagonal matrix, taken from a diagonalization with distinct
eigenvalues, is supported in one block. -/
theorem eq_of_mul_eq_mul_diagonal_of_apply_ne_zero {ι R κ : Type*} [Fintype ι]
    [DecidableEq ι] [CommSemiring R] [IsLeftCancelMulZero R]
    {M : Matrix ι ι R} {b : ι → κ} (hb : ∀ i j, b i ≠ b j → M i j = 0) {P : GL ι R} {d : ι → R}
    (hd : Function.Injective d) (hP : M * P = P * diagonal d) {i k j : ι} (hi : P i j ≠ 0)
    (hk : P k j ≠ 0) : b i = b k := by
  classical
  -- `E` is the projection onto the block of `i`; it commutes with `M`.
  let E : Matrix ι ι R := diagonal fun l ↦ if b l = b i then 1 else 0
  have hE : Commute E M := TauCeti.commute_diagonal_of_apply_eq_zero fun l m h ↦
    hb l m fun h' ↦ h (by rw [h'])
  let H : Matrix ι ι R := (↑P⁻¹ : Matrix ι ι R) * E * P
  have hPH : E * P = P * H := by simp [H, ← mul_assoc]
  have hH : H.IsDiag := TauCeti.isDiag_of_commute_diagonal hd <| by
    have hD : diagonal d = (↑P⁻¹ : Matrix ι ι R) * M * P := by
      rw [mul_assoc, hP, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hD, Commute, SemiconjBy]
    simp only [H, mul_assoc, Units.mul_inv_cancel_left]
    simp only [← mul_assoc M, ← mul_assoc E, hE.eq]
  -- So the diagonal entries of `E` at the nonzero entries of column `j` of `P` are all `H j j`.
  have hPE : P * diagonal H.diag = E * P := by rw [hH.diagonal_diag, hPH]
  have hE' {l : ι} (hl : P l j ≠ 0) : (if b l = b i then 1 else 0) = H.diag j :=
    of_not_not fun h ↦ hl (TauCeti.apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hPE h)
  have : Nontrivial R := ⟨_, _, hi⟩
  have := (hE' hk).trans (hE' hi).symm
  by_contra hik
  simp [Ne.symm hik] at this

end Matrix

namespace RingHom

open Matrix

/-- If `U * Y = W * diag d` over an ambient ring into which `B` embeds injectively, then `U * Y`
semiconjugates any diagonal matrix `Matrix.diagonal p` to `W * Matrix.diagonal p * W⁻¹`. -/
theorem semiconjBy_diagonal_of_mul_eq_mul_diagonal
    {B FracB ι : Type*} [CommSemiring B] [CommSemiring FracB] [Fintype ι] [DecidableEq ι]
    (ιB : B →+* FracB) (hιB : Function.Injective ιB)
    {U Y : Matrix ι ι B} {W : (Matrix ι ι B)ˣ} (p : ι → B) {d : ι → FracB}
    (hUY : ιB.mapMatrix U * ιB.mapMatrix Y =
      ιB.mapMatrix (W : Matrix ι ι B) * diagonal d) :
    SemiconjBy (U * Y) (diagonal p)
      ((W : Matrix ι ι B) * diagonal p * (↑W⁻¹ : Matrix ι ι B)) := by
  let W' : (Matrix ι ι FracB)ˣ := Units.map ιB.mapMatrix.toMonoidHom W
  have hW'_val : (W' : Matrix ι ι FracB) = ιB.mapMatrix (W : Matrix ι ι B) := by
    simp [W']
  have hW'_inv : (↑W'⁻¹ : Matrix ι ι FracB) = ιB.mapMatrix (↑W⁻¹ : Matrix ι ι B) := by
    simp [W']
  have hdiag : ιB.mapMatrix (diagonal p) = diagonal (fun i ↦ ιB (p i)) := by
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  have hsemi : SemiconjBy (ιB.mapMatrix (U * Y)) (ιB.mapMatrix (diagonal p))
      (ιB.mapMatrix ((W : Matrix ι ι B) * diagonal p * (↑W⁻¹ : Matrix ι ι B))) := by
    have hW := (Units.mk_semiconjBy W' (diagonal (fun i ↦ ιB (p i)))).mul_left
      (commute_diagonal d (fun i ↦ ιB (p i)))
    rw [map_mul, hUY, map_mul, map_mul, hdiag, ← hW'_val, ← hW'_inv]
    exact hW
  exact hsemi.of_map fun _ _ h ↦
    Matrix.map_injective hιB (by simpa only [RingHom.mapMatrix_apply] using h)

end RingHom
