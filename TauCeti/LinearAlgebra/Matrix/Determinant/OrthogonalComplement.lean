/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Jacobi's identity for the orthogonal complement of a frame

Let `A` be a commutative ring with a ring endomorphism `σ` (of any type `S` of ring
homomorphisms), and write `Mᴴ = (M.map σ)ᵀ`. Let `J` be a square matrix indexed by `ν` and `g` a
square matrix such that `G = gᴴ J g` has a left inverse `H`. Split the columns of `g` along an
equivalence `e : β ⊕ α ≃ ν` into a frame `n = g_{·, β}` and the rest, and put `k = g H_{·, α}`; its
columns are a basis of the `J`-orthogonal complement of the columns of `n`
(`TauCeti/LinearAlgebra/Matrix/OrthogonalComplement.lean`). Then

* **Jacobi's identity**: `det (kᴴ J k) = σ (det H * det (nᴴ J n))`
  (`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`). Indeed `kᴴ J k = (Hᴴ)_{α, α}`, and
  Jacobi's complementary-minor identity gives `det H_{α, α} = det H * det G_{β, β}` with
  `G_{β, β} = nᴴ J n`. If `σ` is an involution and `J` is `σ`-hermitian, `Jᴴ = J`, both
  determinants are fixed by `σ`, and `det (kᴴ J k) = det H * det (nᴴ J n)`
  (`Matrix.det_transpose_map_mul_mul_eq_det_mul_det`).

Over a ring whose unimodular frames complete to invertible matrices, this applies to every frame
`n` with a left inverse when `J` is invertible: completing `n` to an invertible `g` makes
`gᴴ J g` invertible, which supplies `H`. Together with the change of basis
`det ((k C)ᴴ J (k C)) = σ (det C) * det (kᴴ J k) * det C`
(`Matrix.det_transpose_map_mul_mul_mul`) it compares the Gram determinant of a matrix `F` whose
columns are `J`-orthogonal to `n` with that of `n`.

## Main results

* `Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`,
  `Matrix.det_transpose_map_mul_mul_eq_det_mul_det`: Jacobi's identity between the Gram
  determinants of `n` and of `k`, in twisted form and for a hermitian `J`.

## References

* C. G. J. Jacobi, *De formatione et proprietatibus determinantium*, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
-/

public section

open Equiv

namespace Matrix

variable {A : Type*} [CommRing A] {S : Type*} [FunLike S A A] {σ : S}
  {ν β α : Type*} [Fintype ν] [DecidableEq ν] {J g H : Matrix ν ν A}

/-- **Jacobi's identity for the orthogonal complement of a frame, twisted form.** Let `H * G = 1`
for `G = gᴴ J g`, where `Mᴴ = (M.map σ)ᵀ`, and split the columns along `e : β ⊕ α ≃ ν` into the
frame `n = g_{·, β}` and the basis `k = g H_{·, α}` of its `J`-orthogonal complement. Then
`det (kᴴ J k) = σ (det H * det (nᴴ J n))`: `kᴴ J k` is the block `(Hᴴ)_{α, α}`, and Jacobi's
complementary-minor identity gives `det H_{α, α} = det H * det G_{β, β}`. -/
theorem det_transpose_map_mul_mul_eq_map_det_mul_det [RingHomClass S A A] [Fintype β]
    [DecidableEq β] [Fintype α] [DecidableEq α] (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    det (((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr))) =
      σ (H.det *
        det (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * g.submatrix id (e ∘ Sum.inl))) := by
  set G := (g.map σ)ᵀ * J * g with hG_def
  -- `kᴴ J k` is the block `(Hᴴ G H)_{α, α} = (Hᴴ)_{α, α}`, since `G H = 1`.
  have hk : ((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr)) =
      ((H.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).map σ)ᵀ := by
    have h := transpose_map_mul_mul_mul (σ : A →+* A) J g H
    simp only [RingHom.coe_coe] at h
    -- `k` is the block of columns `e (α)` of `g H`
    rw [show g * H.submatrix id (e ∘ Sum.inr) = (g * H).submatrix id (e ∘ Sum.inr) by
        simpa only [Equiv.coe_refl, submatrix_id_id] using
          submatrix_mul_equiv g H id (Equiv.refl ν) (e ∘ Sum.inr),
      transpose_map_submatrix_mul_mul_submatrix, h, ← hG_def,
      Matrix.mul_assoc, mul_eq_one_comm.1 hH, Matrix.mul_one, ← submatrix_map, transpose_submatrix]
  have hJac := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl H G hH e 1 1
  simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Perm.coe_one,
    Function.id_comp] at hJac
  have hdet := RingHom.map_det (σ : A →+* A) (H.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr))
  simp only [RingHom.coe_coe, RingHom.mapMatrix_apply] at hdet
  -- the block `G_{β, β}` is `nᴴ J n`
  rw [hk, det_transpose, ← hdet, hJac, transpose_map_submatrix_mul_mul_submatrix]

/-- **Jacobi's identity for the orthogonal complement of a frame.** Let `σ` be an involution and
`J` be `σ`-hermitian, `Jᴴ = J` for `Mᴴ = (M.map σ)ᵀ`; let `H * G = 1` for `G = gᴴ J g`, and split
the columns along `e : β ⊕ α ≃ ν` into the frame `n = g_{·, β}` and the basis `k = g H_{·, α}` of
its `J`-orthogonal complement. Then `det (kᴴ J k) = det H * det (nᴴ J n)`: the twisted form
`Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`, where both determinants are fixed by `σ`. -/
theorem det_transpose_map_mul_mul_eq_det_mul_det [RingHomClass S A A] [Fintype β] [DecidableEq β]
    [Fintype α] [DecidableEq α]
    (hσ : Function.Involutive σ) (hJ : (J.map σ)ᵀ = J) (hH : H * ((g.map σ)ᵀ * J * g) = 1)
    (e : β ⊕ α ≃ ν) :
    det (((g * H.submatrix id (e ∘ Sum.inr)).map σ)ᵀ * J * (g * H.submatrix id (e ∘ Sum.inr))) =
      H.det * det (((g.submatrix id (e ∘ Sum.inl)).map σ)ᵀ * J * g.submatrix id (e ∘ Sum.inl)) := by
  -- `H` is hermitian: `Hᴴ` is a second left inverse of the hermitian `gᴴ J g`
  have hHh : (H.map σ)ᵀ = H := by
    have hG := transpose_map_transpose_map_mul_mul hσ J g g
    rw [hJ] at hG
    refine left_inv_eq_left_inv ?_ hH
    simpa only [transpose_map, RingHom.coe_coe, hG] using
      transpose_map_mul_transpose_map_eq_one_of_mul_eq_one (σ : A →+* A) (mul_eq_one_comm.1 hH)
  rw [det_transpose_map_mul_mul_eq_map_det_mul_det hH e, map_mul,
    map_det_eq_det_of_transpose_map_eq hHh,
    map_det_eq_det_of_transpose_map_eq (by rw [transpose_map_transpose_map_mul_mul hσ, hJ])]

end Matrix
