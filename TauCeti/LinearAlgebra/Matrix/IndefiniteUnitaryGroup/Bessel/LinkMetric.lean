/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
public import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The link metric

Let `T` be a Gram matrix on the middle coordinates `κ ⊕ Unit`, where the last coordinate is the
vector `z`. Pairs of middle vectors live in `(κ ⊕ Unit) ⊕ (κ ⊕ Unit)`, and the products of such a
pair with `z` in either copy are given by `Matrix.zRowBlockDiagonal T`, the block diagonal matrix
with the `z`-row of `T` in each copy.

The link of an isometry `γ` of a split hermitian form, with respect to an isotropic flag `A`, is a
space of such pairs: the middle parts of `t` and `γ⁻¹ t` for the vectors `t` orthogonal to both `A`
and `γ A`. The link metric is a positive definite form on these pairs, so that a lattice in the
link with a basis `v` has a discriminant, built from the Gram determinant `det (vᴴ Q v)` of `v` for
the metric `Q`; this determinant is nonzero for every basis.

For `T = middleGram N = diag(1_κ, -N)`, the link metric `besselLinkMetric N` is
`½·diag(T, T) + N⁻¹·L* L` with `L = zRowBlockDiagonal T` (`TauCeti.besselLinkMetric_def`). When
`N` is self-adjoint and `2 ≠ 0` in the field, it is half the orthogonal sum of two copies of
`middleGram (-N) = diag(1_κ, N)` (`TauCeti.besselLinkMetric_eq_smul_fromBlocks`). Under an
embedding `φ` into `ℂ` with `0 < φ N`, for self-adjoint `N`, it is positive definite
(`RingHom.posDef_map_besselLinkMetric`). If moreover `φ (star x) = star (φ x)`, the Gram matrix
of vectors with a left inverse has nonzero determinant
(`RingHom.det_conjTranspose_mul_besselLinkMetric_mul_ne_zero`).

## Main definitions

* `Matrix.zRowBlockDiagonal T`: the `z`-row of `T` in each of the two copies.
* `TauCeti.besselLinkMetric N`: the matrix `½·diag(T, T) + N⁻¹·L* L` for `T = middleGram N`.

## Main results

* `Matrix.zRowBlockDiagonal_eq_fromBlocks`: `zRowBlockDiagonal T` as a block diagonal matrix.
* `TauCeti.besselLinkMetric_eq_smul_fromBlocks`: `besselLinkMetric N` is half the orthogonal sum
  of two copies of `middleGram (-N)`, for self-adjoint `N` when `2 ≠ 0`.
* `TauCeti.isHermitian_besselLinkMetric`, `RingHom.map_besselLinkMetric`: it is hermitian for
  self-adjoint `N`, and it commutes with star-compatible ring maps.
* `RingHom.posDef_map_besselLinkMetric`: positive definiteness under an embedding `φ` into `ℂ` with
  `0 < φ N`, for self-adjoint `N`.
* `RingHom.det_conjTranspose_mul_besselLinkMetric_mul_ne_zero`: for such an embedding that is
  compatible with star, the Gram determinant of vectors with a left inverse is nonzero.

## Provenance

Adapted from `New.Filling.zRowBlockDiagonal` in `src/New/Spanning/Unfolding/Terms.lean` and
`New.Filling.linkMetric`, `New.Filling.linkMetric_eq_smul_fromBlocks`,
`New.Filling.linkMetric_posDef` and `New.Filling.det_gram_linkMetric_ne_zero` in
`src/New/Spanning/RemainingTerms/BorderedDeterminant.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026 Anthropic,
PBC, descended from https://github.com/lsernau/grh-lean). There `N` is the prime of a filling and
the field is a CM field. Here `N` is any self-adjoint element; the positivity statement holds
under any embedding into `ℂ` that sends `N` to a positive number, and the determinant statement
under any such embedding that is compatible with star.
-/

public section

open Matrix

open scoped ComplexOrder

namespace Matrix

section ZRow

variable {R : Type*} [Zero R] {κ : Type*}

/-- The `z`-row of `T` in each of two copies of the middle coordinates `κ ⊕ Unit`. -/
def zRowBlockDiagonal (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    Matrix (Unit ⊕ Unit) ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) R :=
  fromBlocks (T.submatrix (fun _ ↦ .inr ()) id) 0 0 (T.submatrix (fun _ ↦ .inr ()) id)

variable (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R)

/-- `zRowBlockDiagonal T` is block diagonal, with the `z`-row of `T` as both diagonal blocks. -/
theorem zRowBlockDiagonal_eq_fromBlocks :
    zRowBlockDiagonal T =
      fromBlocks (T.submatrix (fun _ ↦ .inr ()) id) 0 0 (T.submatrix (fun _ ↦ .inr ()) id) :=
  (rfl)

@[simp] lemma zRowBlockDiagonal_inl_inl (u : Unit) (j : κ ⊕ Unit) :
    zRowBlockDiagonal T (.inl u) (.inl j) = T (.inr ()) j := (rfl)
@[simp] lemma zRowBlockDiagonal_inl_inr (u : Unit) (j : κ ⊕ Unit) :
    zRowBlockDiagonal T (.inl u) (.inr j) = 0 := (rfl)
@[simp] lemma zRowBlockDiagonal_inr_inl (u : Unit) (j : κ ⊕ Unit) :
    zRowBlockDiagonal T (.inr u) (.inl j) = 0 := (rfl)
@[simp] lemma zRowBlockDiagonal_inr_inr (u : Unit) (j : κ ⊕ Unit) :
    zRowBlockDiagonal T (.inr u) (.inr j) = T (.inr ()) j := (rfl)

end ZRow

end Matrix

namespace TauCeti

variable {K : Type*} [Field K] [StarRing K] {κ : Type*} [DecidableEq κ]

/-- The matrix `½·diag(T, T) + N⁻¹·L* L` on two copies of `κ ⊕ Unit`, where `T = middleGram N` is
`diag(1, -N)`, `L = zRowBlockDiagonal T` consists of the `z`-row of `T` in either copy, and `*` is
the conjugate transpose. For self-adjoint `N`, when `2 ≠ 0` in `K`, it is half the orthogonal sum
of two copies of `middleGram (-N) = diag(1, N)` (`besselLinkMetric_eq_smul_fromBlocks`). -/
noncomputable def besselLinkMetric (N : K) :
    Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) K :=
  (2⁻¹ : K) • fromBlocks (middleGram N) 0 0 (middleGram N) +
    N⁻¹ • ((zRowBlockDiagonal (middleGram (κ := κ) N))ᴴ * zRowBlockDiagonal (middleGram N))

theorem besselLinkMetric_def (N : K) :
    besselLinkMetric (κ := κ) N = (2⁻¹ : K) • fromBlocks (middleGram N) 0 0 (middleGram N) +
      N⁻¹ • ((zRowBlockDiagonal (middleGram (κ := κ) N))ᴴ * zRowBlockDiagonal (middleGram N)) :=
  (rfl)

/-- For self-adjoint `N`, when `2 ≠ 0` in `K`, `besselLinkMetric N` is half the orthogonal sum of
two copies of `middleGram (-N) = diag(1, N)`. -/
theorem besselLinkMetric_eq_smul_fromBlocks [NeZero (2 : K)] {N : K} (hN : star N = N) :
    besselLinkMetric (κ := κ) N =
      (2⁻¹ : K) • fromBlocks (middleGram (-N)) 0 0 (middleGram (-N)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
      simp [besselLinkMetric_def, Matrix.one_apply]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [besselLinkMetric_def, Matrix.mul_apply, Matrix.one_apply, hN, hN0] <;>
    field_simp <;> ring

/-- For self-adjoint `N`, `besselLinkMetric N` is hermitian. -/
theorem isHermitian_besselLinkMetric {N : K} (hN : star N = N) :
    (besselLinkMetric (κ := κ) N).IsHermitian := by
  have h_mid := isHermitian_middleGram (κ := κ) hN
  rw [besselLinkMetric_def]
  exact ((h_mid.fromBlocks conjTranspose_zero h_mid).smul (IsSelfAdjoint.ofNat 2).inv₀).add
    ((isHermitian_conjTranspose_mul_self _).smul (IsSelfAdjoint.inv₀ hN))

end TauCeti

namespace RingHom

open TauCeti

variable {K : Type*} [Field K] [StarRing K] {κ : Type*} [DecidableEq κ]

/-- A ring map compatible with star maps `besselLinkMetric N` entrywise to
`besselLinkMetric (φ N)`. -/
theorem map_besselLinkMetric {L : Type*} [Field L] [StarRing L] (φ : K →+* L)
    (hφ : ∀ x, φ (star x) = star (φ x)) (N : K) :
    (besselLinkMetric (κ := κ) N).map φ = besselLinkMetric (φ N) := by
  simp [besselLinkMetric_def, zRowBlockDiagonal_eq_fromBlocks, Matrix.map_add,
    Matrix.map_smul', fromBlocks_map, conjTranspose_map φ hφ, ← submatrix_map, map_ofNat φ 2]

/-- Under an embedding `φ` into `ℂ` with `0 < φ N`, for self-adjoint `N`, the matrix
`besselLinkMetric N` is positive definite. -/
theorem posDef_map_besselLinkMetric (φ : K →+* ℂ) {N : K} (hN : star N = N) (hφN : 0 < φ N) :
    ((besselLinkMetric (κ := κ) N).map φ).PosDef := by
  have := φ.charZero
  have h_mid : (middleGram (κ := κ) (-φ N)).PosDef := by
    have h_eq : middleGram (κ := κ) (-φ N) = fromBlocks 1 0 0 (diagonal fun _ ↦ φ N) := by
      ext (i | u) (j | v) <;> simp
    rw [h_eq, posDef_fromBlocks_zero₁₂_zero₂₁_iff, posDef_diagonal_iff]
    exact ⟨PosDef.one, fun _ ↦ hφN⟩
  have h_map : ((2⁻¹ : K) • fromBlocks (middleGram (κ := κ) (-N)) 0 0
      (middleGram (κ := κ) (-N))).map φ =
        (2⁻¹ : ℂ) • fromBlocks (middleGram (κ := κ) (-φ N)) 0 0 (middleGram (κ := κ) (-φ N)) := by
    simp [Matrix.map_smul', fromBlocks_map, map_ofNat φ 2]
  rw [besselLinkMetric_eq_smul_fromBlocks hN, h_map, posDef_smul_iff_of_pos (by norm_num),
    posDef_fromBlocks_zero₁₂_zero₂₁_iff]
  exact ⟨h_mid, h_mid⟩

/-- If the columns of `v` are independent (`v` has a left inverse), their Gram matrix for
`besselLinkMetric N` has nonzero determinant, as soon as `K` has an embedding `φ` into `ℂ`
compatible with star and with `0 < φ N`. -/
theorem det_conjTranspose_mul_besselLinkMetric_mul_ne_zero [Fintype κ] (φ : K →+* ℂ)
    (hφ : ∀ x, φ (star x) = star (φ x)) {N : K} (hN : 0 < φ N) {τ : Type*} [Fintype τ]
    [DecidableEq τ] {v : Matrix ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) τ K}
    {w : Matrix τ ((κ ⊕ Unit) ⊕ (κ ⊕ Unit)) K} (hwv : w * v = 1) :
    (vᴴ * besselLinkMetric N * v).det ≠ 0 := by
  -- `φ N` is real, so `N` is self-adjoint.
  have h_self : star N = N := φ.injective (by rw [hφ, hN.le.star_eq])
  have h_pos := (posDef_map_besselLinkMetric φ h_self hN).conjTranspose_mul_mul_same
    (mulVec_injective_of_mul_eq_one (map_mul_map_eq_one w φ hwv))
  intro h
  apply h_pos.det_pos.ne'
  rw [conjTranspose_map_mul_mul hφ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]

end RingHom
