/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# The link metric

Let `T` be a Gram matrix on the middle coordinates `κ ⊕ Unit`, where the last coordinate is the
vector `z`. Pairs of middle vectors live in `(κ ⊕ Unit) ⊕ (κ ⊕ Unit)`, and the products of such a
pair with `z` in either copy are given by `zRowBlockDiagonal T`, the block diagonal matrix with the
`z`-row of `T` in each copy.

For `T = middleGram N = diag(1_κ, -N)`, the link metric `besselLinkMetric N` is
`½·diag(T, T) + N⁻¹·L* L` with `L = zRowBlockDiagonal T`. When `N` is self-adjoint, it
is half the orthogonal sum of two copies of `diag(1_κ, N)` (`TauCeti.besselLinkMetric_eq`). For a
positive natural number `N` it is positive definite under every embedding into `ℂ`
(`TauCeti.posDef_map_besselLinkMetric_natCast`), so the Gram matrix of independent vectors for it
has nonzero determinant (`TauCeti.det_conjTranspose_mul_besselLinkMetric_mul_ne_zero`).

## Main definitions

* `TauCeti.zRowBlockDiagonal T`: the `z`-row of `T` in each of the two copies.
* `TauCeti.besselLinkMetric N`: the matrix `½·diag(T, T) + N⁻¹·L* L` for `T = middleGram N`.

## Main results

* `TauCeti.besselLinkMetric_eq`: `besselLinkMetric N = ½·diag(1_κ, N, 1_κ, N)` for self-adjoint
  `N`.
* `TauCeti.posDef_map_besselLinkMetric_natCast`: positive definiteness at every embedding into `ℂ`.
* `TauCeti.det_conjTranspose_mul_besselLinkMetric_mul_ne_zero`: the Gram determinant of vectors
  with a left inverse is nonzero.

## Provenance

Adapted from `New.Filling.zRowBlockDiagonal` in `src/New/Spanning/Unfolding/Terms.lean` and
`New.Filling.linkMetric`, `New.Filling.linkMetric_eq_smul_fromBlocks`,
`New.Filling.linkMetric_posDef` and `New.Filling.det_gram_linkMetric_ne_zero` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026 Anthropic,
PBC, descended from https://github.com/lsernau/grh-lean). There `N` is the prime of a filling and
the field is a CM field; here `N` is any self-adjoint element, or any positive natural number for
the positivity statements, and the field is any field with an embedding into `ℂ`.
-/

@[expose] public section

open Matrix

open scoped ComplexOrder

namespace TauCeti

section ZRow

variable {R : Type*} [Zero R] {κ : Type*}

/-- The `z`-row of `T` in each of two copies of the middle coordinates `κ ⊕ Unit`. -/
abbrev zRowBlockDiagonal (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    Matrix (Unit ⊕ Unit) ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) R :=
  fromBlocks (T.submatrix (fun _ ↦ .inr ()) id) 0 0 (T.submatrix (fun _ ↦ .inr ()) id)

end ZRow

variable {K : Type*} [Field K] [StarRing K] {κ : Type*} [DecidableEq κ]

/-- The matrix `½·diag(T, T) + N⁻¹·L* L` on two copies of `κ ⊕ Unit`, where `T = middleGram N` is
`diag(1, -N)`, `L = zRowBlockDiagonal T` consists of the `z`-row of `T` in either copy, and `*` is
the conjugate transpose. For self-adjoint `N` it is `½·diag(1, N, 1, N)`
(`besselLinkMetric_eq`). -/
noncomputable def besselLinkMetric (N : K) :
    Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) K :=
  (2⁻¹ : K) • fromBlocks (middleGram N) 0 0 (middleGram N) +
    N⁻¹ • ((zRowBlockDiagonal (middleGram (κ := κ) N))ᴴ * zRowBlockDiagonal (middleGram N))

/-- For self-adjoint `N`, `besselLinkMetric N` is half the orthogonal sum of two copies of
`diag(1, N)`. -/
theorem besselLinkMetric_eq [NeZero (2 : K)] {N : K} (hN : star N = N) :
    besselLinkMetric (κ := κ) N = (2⁻¹ : K) • fromBlocks (diagonal (Sum.elim 1 fun _ ↦ N)) 0 0
      (diagonal (Sum.elim 1 fun _ ↦ N)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [besselLinkMetric, diagonal_apply, Matrix.one_apply]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [besselLinkMetric, Matrix.mul_apply, diagonal_apply, Matrix.one_apply, hN, hN0] <;>
    field_simp <;> ring

/-- `besselLinkMetric N` for a positive natural number `N` is positive definite under every
embedding into `ℂ`. -/
theorem posDef_map_besselLinkMetric_natCast (φ : K →+* ℂ) {N : ℕ} (hN : 0 < N) :
    ((besselLinkMetric (κ := κ) (N : K)).map φ).PosDef := by
  have := φ.charZero
  rw [besselLinkMetric_eq (star_natCast N), fromBlocks_diagonal,
    ← diagonal_smul, diagonal_map (map_zero _), posDef_diagonal_iff]
  have h2 : (0 : ℂ) < 2 := two_pos
  rintro ((i | i) | (i | i)) <;>
    simp [map_ofNat, h2, mul_pos (RCLike.inv_pos.2 h2) (Nat.cast_pos.2 hN)]

/-- If the columns of `v` are independent (`v` has a left inverse), their Gram matrix for
`besselLinkMetric N`, `N` a positive natural number, has nonzero determinant, as soon as `K`
has an embedding into `ℂ` compatible with the star operations. -/
theorem det_conjTranspose_mul_besselLinkMetric_mul_ne_zero [Fintype κ] (φ : K →+* ℂ)
    (hφ : ∀ x, φ (star x) = star (φ x)) {N : ℕ} (hN : 0 < N) {τ : Type*} [Fintype τ]
    [DecidableEq τ] {v : Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) τ K}
    {w : Matrix τ ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) K} (hwv : w * v = 1) :
    (vᴴ * besselLinkMetric (N : K) * v).det ≠ 0 := by
  have h_inj : Function.Injective (v.map φ).mulVec := fun x y hxy ↦ by
    have h := congrArg ((w.map φ) *ᵥ ·) hxy
    simpa only [mulVec_mulVec, ← Matrix.map_mul, hwv, Matrix.map_one φ (map_zero φ) (map_one φ),
      one_mulVec] using h
  have h_pos := (posDef_map_besselLinkMetric_natCast φ hN).conjTranspose_mul_mul_same h_inj
  intro h
  apply h_pos.det_pos.ne'
  rw [← conjTranspose_map φ hφ, ← Matrix.map_mul, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, h, map_zero]

end TauCeti
