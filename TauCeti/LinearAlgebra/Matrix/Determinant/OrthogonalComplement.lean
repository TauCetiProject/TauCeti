/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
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

Over a commutative star ring, the same frames give Jacobi's identity with an added block. For `J`
hermitian with `J J' = 1`, `k` with a left inverse `L`, `n` with `nᴴ J k = 0`, a `ν × ρ` matrix `p`
and a unit `c`, put `Q = J' Lᴴ`, `X = (k - Q | c⁻¹ p)`, `Y = (kᴴ J; pᴴ J (1 - Q kᴴ J))` and
`H = J (1 + X Y)`. Conjugating `H` by `B = (Q | n)` gives `det (nᴴ (J + c⁻¹ J p pᴴ J) n)`, since
`H` is block triangular in the basis `B`, while `det H · c ^ #ρ = det J · det N₀` for the Gram
matrix `N₀ = (k | p)ᴴ J (k | p)` with `c` added on the diagonal of the block of `p`, by
`det (1 + X Y) = det (1 + Y X)`. Here `kᴴ J` is a left inverse of `Q`. Conversely, if such a Gram
matrix `N = (F | p)ᴴ J (F | p)` with an added block has a unit determinant, `F` has a left inverse.

## Main results

* `Matrix.det_transpose_map_mul_mul_eq_map_det_mul_det`,
  `Matrix.det_transpose_map_mul_mul_eq_det_mul_det`: Jacobi's identity between the Gram
  determinants of `n` and of `k`, in twisted form and for a hermitian `J`.
* `Matrix.exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks`: `F` has a left inverse if
  a Gram matrix of `(F | p)` with an added block has a unit determinant.
* `Matrix.det_conjTranspose_fromCols_mul_mul_add_fromBlocks`: a change of basis `k ↦ k C` in a
  Gram matrix with an added block multiplies its determinant by `star (det C) · det C`.
* `Matrix.conjTranspose_mul_mul_mul_conjTranspose_eq_one`: `kᴴ J` is a left inverse of `J' Lᴴ`.
* `Matrix.det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols`,
  `Matrix.det_mul_one_add_fromCols_mul_fromRows_mul_pow`: Jacobi's identity with an added block,
  in matrix form: the two determinant identities for `H = J (1 + X Y)`.

## References

* C. G. J. Jacobi, *De formatione et proprietatibus determinantium*, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
* The added-block identity is adapted from `New.genIndex_det_orthogonal_mul_submoduleIndex_sq` in
  `src/Lib/General/NumberTheory/LatticeCovolumes.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean).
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

omit [DecidableEq ν] in
/-- **A left inverse of a frame from a Gram determinant with an added block.** If the matrix
`R (F | p) + (0 b; 0 d)`, which changes only the columns of `p`, has a unit determinant, then `F`
has a left inverse. In particular this holds for the Gram matrix `(F | p)ᴴ J (F | p)` with `d`
added on the diagonal of the block of `p`. -/
theorem exists_mul_eq_one_of_isUnit_det_mul_fromCols_add_fromBlocks [Fintype α] [DecidableEq α]
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {F : Matrix ν α A} {p : Matrix ν ρ A}
    {R : Matrix (α ⊕ ρ) ν A} {b : Matrix α ρ A} {d : Matrix ρ ρ A}
    (h : IsUnit (det (R * fromCols F p + fromBlocks 0 b 0 d))) :
    ∃ L : Matrix α ν A, L * F = 1 := by
  set N := R * fromCols F p + fromBlocks 0 b 0 d
  -- the columns `α` of `N` are `R F`, so the block `α × α` of `N⁻¹ N = 1` is `N⁻¹_{α, ·} R F`
  have hN : N.submatrix id Sum.inl = R * F := by
    ext i j
    rcases i with i | i <;> simp [N, Matrix.mul_apply]
  refine ⟨N⁻¹.submatrix Sum.inl id * R, ?_⟩
  rw [Matrix.mul_assoc, ← hN, ← submatrix_mul _ _ _ _ _ Function.bijective_id, nonsing_inv_mul N h,
    submatrix_one _ Sum.inl_injective]

section Star

variable [StarRing A] {ρ : Type*} [Fintype β] [DecidableEq β] [Fintype α] [DecidableEq α]
  [Fintype ρ] [DecidableEq ρ]

omit [DecidableEq ν] in
/-- **Change of basis in a Gram matrix with an added block.** For `F = k C` with `C` square, the
Gram matrix `(F | p)ᴴ J (F | p)` with `d` added on the block of `p` has determinant
`star (det C) · det C` times that of `(k | p)ᴴ J (k | p)` with `d` added. -/
theorem det_conjTranspose_fromCols_mul_mul_add_fromBlocks (k : Matrix ν α A) (C : Matrix α α A)
    (p : Matrix ν ρ A) (J : Matrix ν ν A) (d : Matrix ρ ρ A) :
    det ((fromCols (k * C) p)ᴴ * J * fromCols (k * C) p + fromBlocks 0 0 0 d) =
      star (det C) * det C * det ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 d) := by
  -- `(k C | p) = (k | p) D` and `D = diag (C, 1)` fixes the added block: `Dᴴ diag (0, d) D`
  have hD : fromCols (k * C) p = fromCols k p * fromBlocks C 0 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have hd :
      fromBlocks 0 0 0 d = (fromBlocks C 0 0 1)ᴴ * fromBlocks 0 0 0 d * fromBlocks C 0 0 1 := by
    simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  have hN : (fromCols (k * C) p)ᴴ * J * fromCols (k * C) p + fromBlocks 0 0 0 d =
      (fromBlocks C 0 0 1)ᴴ * ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 d) *
        fromBlocks C 0 0 1 := by
    rw [Matrix.mul_add, Matrix.add_mul, ← hd, hD, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hN, det_mul, det_mul, det_conjTranspose, det_fromBlocks_zero₂₁, det_one, mul_one,
    mul_right_comm]

omit [Fintype β] [DecidableEq β] [Fintype α] [Fintype ρ] [DecidableEq ρ] in
/-- If `J J' = 1` and `L k = 1`, then `kᴴ J` is a left inverse of `J' Lᴴ`. -/
theorem conjTranspose_mul_mul_mul_conjTranspose_eq_one {J J' : Matrix ν ν A}
    {k : Matrix ν α A} {L : Matrix α ν A} (hJJ' : J * J' = 1) (hLk : L * k = 1) :
    kᴴ * J * (J' * Lᴴ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, hJJ', Matrix.one_mul, ← conjTranspose_mul, hLk,
    conjTranspose_one]

omit [DecidableEq ρ] in
/-- **Jacobi's identity with an added block, the form on `n`.** Let `J` be hermitian with
`J J' = 1`; let `k : ν × α` have a left inverse `L`, and `n : ν × β` satisfy `nᴴ J k = 0`. For a
`ν × ρ` matrix `p` and a scalar `a`, put `Q = J' Lᴴ`, `X = (k - Q | a p)` and
`Y = (kᴴ J; pᴴ J (1 - Q kᴴ J))`. Then conjugating `H = J (1 + X Y)` by `B = (Q | n)` gives
`det (Bᴴ H B) = det (nᴴ (J + a J p pᴴ J) n)`: in the basis `B`, `H` is block triangular with
diagonal blocks `1` and `nᴴ (J + a J p pᴴ J) n`. -/
theorem det_conjTranspose_fromCols_mul_mul_one_add_mul_mul_fromCols {J J' : Matrix ν ν A}
    {k : Matrix ν α A} {L : Matrix α ν A} {n : Matrix ν β A} (hJ : J.IsHermitian)
    (hJJ' : J * J' = 1) (hLk : L * k = 1) (hnk : nᴴ * J * k = 0) (p : Matrix ν ρ A) (a : A) :
    det ((fromCols (J' * Lᴴ) n)ᴴ * (J * (1 + fromCols (k - J' * Lᴴ) (a • p) *
        fromRows (kᴴ * J) (pᴴ * J * (1 - J' * Lᴴ * (kᴴ * J))))) * fromCols (J' * Lᴴ) n) =
      det (nᴴ * (J + a • (J * p * pᴴ * J)) * n) := by
  set P := kᴴ * J
  set Q := J' * Lᴴ
  set X := fromCols (k - Q) (a • p)
  set Y := fromRows P (pᴴ * J * (1 - Q * P))
  have hPQ : P * Q = 1 := conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' hLk
  have hPn : P * n = 0 := hJ.conjTranspose_mul_mul_eq_zero_of_eq_zero hnk
  have hQk : Qᴴ * J * k = 1 := hJ.conjTranspose_mul_mul_eq_one_of_eq_one hPQ
  -- `H Q = J k` and `H n = (J + a J p pᴴ J) n`
  have hHQ : J * (1 + X * Y) * Q = J * k := by
    simp [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
      hPQ, fromCols_mul_fromRows]
  have hHn : J * (1 + X * Y) * n = (J + a • (J * p * pᴴ * J)) * n := by
    simp [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub,
      hPn, fromCols_mul_fromRows]
  have hB : (fromCols Q n)ᴴ * (J * (1 + X * Y)) * fromCols Q n =
      fromBlocks 1 (Qᴴ * ((J + a • (J * p * pᴴ * J)) * n)) 0
        (nᴴ * ((J + a • (J * p * pᴴ * J)) * n)) := by
    rw [Matrix.mul_assoc, mul_fromCols, hHQ, hHn]
    simp [conjTranspose_fromCols_eq_fromRows_conjTranspose, ← Matrix.mul_assoc, hQk, hnk]
  rw [hB, det_fromBlocks_zero₂₁, det_one, one_mul]
  simp only [Matrix.mul_assoc]

/-- **Jacobi's identity with an added block, the Gram matrix.** Let `J J' = 1` and let `k : ν × α`
have a left inverse `L`. For a `ν × ρ` matrix `p` and a unit `c`, put `Q = J' Lᴴ`,
`X = (k - Q | c⁻¹ p)` and `Y = (kᴴ J; pᴴ J (1 - Q kᴴ J))`. Then `H = J (1 + X Y)` satisfies
`det H · c ^ #ρ = det J · det N₀`, where `N₀` is the Gram matrix `(k | p)ᴴ J (k | p)` with `c`
added on the diagonal of the block of `p`: `det (1 + X Y) = det (1 + Y X)`, and `1 + Y X` is `N₀`
up to block triangular factors of determinants `1` and `c⁻¹ ^ #ρ`. -/
theorem det_mul_one_add_fromCols_mul_fromRows_mul_pow {J J' : Matrix ν ν A} {k : Matrix ν α A}
    {L : Matrix α ν A} (hJJ' : J * J' = 1) (hLk : L * k = 1) (p : Matrix ν ρ A) (c : Aˣ) :
    det (J * (1 + fromCols (k - J' * Lᴴ) (((c⁻¹ : Aˣ) : A) • p) *
        fromRows (kᴴ * J) (pᴴ * J * (1 - J' * Lᴴ * (kᴴ * J))))) * (c : A) ^ Fintype.card ρ =
      det J * det ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1)) := by
  set P := kᴴ * J
  set Q := J' * Lᴴ
  have hPQ : P * Q = 1 := conjTranspose_mul_mul_mul_conjTranspose_eq_one hJJ' hLk
  have hN₀ : (fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1) =
      fromBlocks (P * k) (P * p) (pᴴ * J * k) (pᴴ * J * p + (c : A) • 1) := by
    simp only [P, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols,
      fromCols_fromRows_eq_fromBlocks, fromBlocks_add, add_zero]
  have hYX : 1 + fromRows P (pᴴ * J * (1 - Q * P)) * fromCols (k - Q) (((c⁻¹ : Aˣ) : A) • p) =
      fromBlocks 1 0 (-(pᴴ * J * Q)) 1 *
        ((fromCols k p)ᴴ * J * fromCols k p + fromBlocks 0 0 0 ((c : A) • 1)) *
        fromBlocks 1 0 0 (((c⁻¹ : Aˣ) : A) • 1) := by
    simp only [hN₀, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_multiply,
      fromBlocks_inj]
    refine ⟨by simp [Matrix.mul_sub, hPQ], by simp, ?_, ?_⟩
    · simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPQ]
      abel
    · simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, smul_smul, smul_sub]
      abel
  rw [det_mul, det_one_add_mul_comm, hYX, det_mul, det_mul, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂]
  simp [mul_assoc, ← mul_pow]

end Star

end Matrix
