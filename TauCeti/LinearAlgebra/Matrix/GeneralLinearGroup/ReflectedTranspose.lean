/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner

/-!
# The reflected transpose

Let `A` be a commutative ring. The **reflected transpose** of `g ∈ GL (n + 1) A` is its transpose
followed by the exchange of the first index `0` and the last index `n`, which fixes the interior
indices: its `(i, j)` entry is the `(σ j, σ i)` entry of `g`, for `σ` the transposition of `0`
and `n`. Like the transpose it reverses products, so it is an isomorphism `τ` from `GL (n + 1) A`
onto the opposite group (`TauCeti.reflectedTranspose`), and it is an involution.

Bass, Milnor and Serre use it to exchange the two kinds of corner matrices. The reflected
transpose of a left corner matrix `L(a, y) = [[a, y], [0, 1]]` is the right corner matrix
`R(b, p) = [[1, p], [0, b]]` whose block `b` is the transpose of `a` with its indices rotated by
one, and whose row `p` is the column `y` with the same rotation; symmetrically it sends right
corner matrices to left ones. The rotation comes from the endpoint exchange: the block of
`L(a, y)` occupies the first `n` indices, that of `R(b, p)` the last `n`. The elementary matrix
`e_{i,j}(c)` goes to `e_{σ j, σ i}(c)`. In particular `e_{n,0}(t)` is fixed, so the reflected
transpose of a product `L(a, y) e_{n,0}(t) R(b, p)` has the same shape.

The reflected transpose commutes with ring homomorphisms applied entrywise, so it preserves the
matrices congruent to the identity modulo an ideal; so does the plain transpose.

## Main definitions

* `TauCeti.reflectedTranspose n`: the reflected transpose of `GL (n + 1) A`.

## Main results

* `TauCeti.coe_unop_reflectedTranspose_apply`: the entries of the reflected transpose.
* `TauCeti.reflectedTranspose_symm_apply_op`: the reflected transpose is an involution.
* `TauCeti.unop_reflectedTranspose_transvectionUnit`: the reflected transpose of `e_{i,j}(c)` is
  `e_{σ j, σ i}(c)`.
* `TauCeti.unop_reflectedTranspose_leftCornerGL`, `TauCeti.unop_reflectedTranspose_rightCornerGL`:
  the reflected transpose exchanges left and right corner matrices.
* `TauCeti.map_unop_reflectedTranspose`: compatibility with ring homomorphisms, and
  `TauCeti.unop_reflectedTranspose_mem_ker_map_quotientMk_iff`: the reflected transpose preserves
  congruence to the identity modulo an ideal.
* `TauCeti.map_unop_transposeMulEquiv`, `TauCeti.unop_transposeMulEquiv_mem_ker_map_quotientMk_iff`:
  the same statements for the transpose.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix

namespace TauCeti

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}

/-! ## The transpose modulo an ideal -/

/-- Applying a ring homomorphism entrywise commutes with transposition. -/
theorem map_unop_transposeMulEquiv {m : Type*} [Fintype m] [DecidableEq m] (f : A →+* B)
    (g : GL m A) :
    GeneralLinearGroup.map f (GeneralLinearGroup.transposeMulEquiv m g).unop =
      (GeneralLinearGroup.transposeMulEquiv m (GeneralLinearGroup.map f g)).unop :=
  Units.ext <| Matrix.ext fun _ _ ↦ rfl

/-- The transpose of `g` is congruent to the identity modulo `I` exactly when `g` is. -/
theorem unop_transposeMulEquiv_mem_ker_map_quotientMk_iff {m : Type*} [Fintype m] [DecidableEq m]
    (I : Ideal A) (g : GL m A) :
    (GeneralLinearGroup.transposeMulEquiv m g).unop ∈
        (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker ↔
      g ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker := by
  simp only [MonoidHom.mem_ker, map_unop_transposeMulEquiv]
  constructor <;> intro h
  · simpa using congr_arg (fun x ↦ (GeneralLinearGroup.transposeMulEquiv m x).unop) h
  · rw [h, map_one, MulOpposite.unop_one]

/-! ## The reflected transpose -/

/-- The **reflected transpose** of `GL (n + 1) A`: transposition followed by the exchange of the
first and the last index, which fixes the interior indices. The `(i, j)` entry of the reflected
transpose of `g` is the `(σ j, σ i)` entry of `g`, for `σ` the transposition of `0` and `n`
(`TauCeti.coe_unop_reflectedTranspose_apply`). It reverses products, so it is an isomorphism onto
the opposite group. -/
def reflectedTranspose (n : ℕ) : GL (Fin (n + 1)) A ≃* (GL (Fin (n + 1)) A)ᵐᵒᵖ :=
  (GeneralLinearGroup.transposeMulEquiv (Fin (n + 1))).trans
    (MulEquiv.op (MulAut.conj (permutationGL (Equiv.swap 0 (Fin.last n)))⁻¹))

/-- The `(i, j)` entry of the reflected transpose of `g` is the `(σ j, σ i)` entry of `g`, for
`σ` the transposition of `0` and `n`. -/
theorem coe_unop_reflectedTranspose_apply (g : GL (Fin (n + 1)) A) (i j : Fin (n + 1)) :
    ((reflectedTranspose n g).unop : Matrix (Fin (n + 1)) (Fin (n + 1)) A) i j =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (Equiv.swap 0 (Fin.last n) j)
        (Equiv.swap 0 (Fin.last n) i) := by
  have h : (reflectedTranspose n g).unop = (permutationGL (Equiv.swap 0 (Fin.last n)))⁻¹ *
      (GeneralLinearGroup.transposeMulEquiv (Fin (n + 1)) g).unop *
        permutationGL (Equiv.swap 0 (Fin.last n)) := by
    rw [reflectedTranspose, MulEquiv.trans_apply, MulEquiv.op_apply_apply, Function.comp_apply,
      Function.comp_apply, MulOpposite.unop_op, MulAut.conj_apply, inv_inv]
  rw [h, coe_permutationGL_inv_mul_mul_permutationGL_apply,
    GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_apply]

/-- The reflected transpose is an involution. -/
theorem reflectedTranspose_symm_apply_op (g : GL (Fin (n + 1)) A) :
    (reflectedTranspose n).symm (MulOpposite.op g) = (reflectedTranspose n g).unop := by
  rw [MulEquiv.symm_apply_eq]
  refine MulOpposite.unop_injective (Units.ext <| Matrix.ext fun i j ↦ ?_)
  simp [coe_unop_reflectedTranspose_apply]

/-- Applying the reflected transpose twice gives back the matrix. -/
@[simp]
theorem unop_reflectedTranspose_unop_reflectedTranspose (g : GL (Fin (n + 1)) A) :
    (reflectedTranspose n (reflectedTranspose n g).unop).unop = g := by
  rw [← reflectedTranspose_symm_apply_op, MulOpposite.op_unop, MulEquiv.symm_apply_apply]

/-- The reflected transpose of the elementary matrix `e_{i,j}(c)` is `e_{σ j, σ i}(c)`, for `σ`
the transposition of `0` and `n`. -/
theorem unop_reflectedTranspose_transvectionUnit {i j : Fin (n + 1)} (hij : i ≠ j) (c : A) :
    (reflectedTranspose n (transvectionUnit hij c)).unop =
      transvectionUnit ((Equiv.swap 0 (Fin.last n)).injective.ne hij.symm) c := by
  have key (x y : Fin (n + 1)) :
      x = Equiv.swap 0 (Fin.last n) y ↔ Equiv.swap 0 (Fin.last n) x = y := by
    rw [eq_comm, Equiv.swap_apply_eq_iff, eq_comm]
  refine Units.ext <| Matrix.ext fun k l ↦ ?_
  simp only [coe_unop_reflectedTranspose_apply, coe_transvectionUnit_eq_one_add_single,
    Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
    (Equiv.swap 0 (Fin.last n)).injective.eq_iff]
  congr 1
  · exact if_congr eq_comm rfl rfl
  · exact if_congr (by rw [key i, key j, and_comm]) rfl rfl

/-- The reflected transpose fixes the lower left elementary matrix `e_{n,0}(t)`. -/
theorem unop_reflectedTranspose_transvectionUnit_last_zero (hn : Fin.last n ≠ 0) (t : A) :
    (reflectedTranspose n (transvectionUnit hn t)).unop = transvectionUnit hn t := by
  rw [unop_reflectedTranspose_transvectionUnit]
  exact transvectionUnit_congr _ _ (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) t

/-! ## Corner matrices -/

/-- The transposition of `0` and `n` sends `k + 1` to the rotation of `k`, for `k < n`. -/
private theorem swap_zero_last_succ (k : Fin n) :
    Equiv.swap 0 (Fin.last n) k.succ = (finRotate n k).castSucc := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    rcases eq_or_ne k (Fin.last m) with rfl | hk
    · rw [Fin.succ_last, Equiv.swap_apply_right, finRotate_last, Fin.castSucc_zero]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k)
        (by rwa [Ne, ← Fin.succ_last, Fin.succ_inj])]
      exact Fin.ext (by rw [Fin.val_succ, Fin.val_castSucc, coe_finRotate_of_ne_last hk])

/-- The transposition of `0` and `n` sends `k < n` to the successor of the inverse rotation of
`k`. -/
private theorem swap_zero_last_castSucc (k : Fin n) :
    Equiv.swap 0 (Fin.last n) k.castSucc = ((finRotate n).symm k).succ := by
  rw [Equiv.swap_apply_eq_iff, swap_zero_last_succ, Equiv.apply_symm_apply]

/-- **The reflected transpose of a left corner matrix** is a right corner matrix:
`τ L(a, y) = R(b, p)`, where `b` is the transpose of `a` with its indices rotated by one,
`b i j = a (ρ j) (ρ i)` for the rotation `ρ = finRotate n`, and `p = y ∘ ρ`. -/
theorem unop_reflectedTranspose_leftCornerGL (a : GL (Fin n) A) (y : Fin n → A) :
    (reflectedTranspose n (leftCornerGL a y)).unop =
      rightCornerGL ((permutationGL (finRotate n))⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv (Fin n) a).unop * permutationGL (finRotate n))
        (y ∘ finRotate n) := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [coe_unop_reflectedTranspose_apply]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rw [Equiv.swap_apply_left, coe_leftCornerGL_last_last, coe_rightCornerGL_zero_zero]
    | succ j =>
      rw [Equiv.swap_apply_left, swap_zero_last_succ, coe_leftCornerGL_castSucc_last,
        coe_rightCornerGL_zero_succ, Function.comp_apply]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [Equiv.swap_apply_left, swap_zero_last_succ, coe_leftCornerGL_last_castSucc,
        coe_rightCornerGL_succ_zero]
    | succ j =>
      rw [swap_zero_last_succ, swap_zero_last_succ, coe_leftCornerGL_castSucc_castSucc,
        coe_rightCornerGL_succ_succ, coe_permutationGL_inv_mul_mul_permutationGL_apply,
        GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_apply]

/-- **The reflected transpose of a right corner matrix** is a left corner matrix:
`τ R(b, p) = L(a, y)`, where `a` is the transpose of `b` with its indices rotated back by one,
`a i j = b (ρ⁻¹ j) (ρ⁻¹ i)` for the rotation `ρ = finRotate n`, and `y = p ∘ ρ⁻¹`. -/
theorem unop_reflectedTranspose_rightCornerGL (b : GL (Fin n) A) (p : Fin n → A) :
    (reflectedTranspose n (rightCornerGL b p)).unop =
      leftCornerGL ((permutationGL (finRotate n).symm)⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv (Fin n) b).unop * permutationGL (finRotate n).symm)
        (p ∘ (finRotate n).symm) := by
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [coe_unop_reflectedTranspose_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [Equiv.swap_apply_right, coe_rightCornerGL_zero_zero, coe_leftCornerGL_last_last]
    | cast j =>
      rw [Equiv.swap_apply_right, swap_zero_last_castSucc, coe_rightCornerGL_succ_zero,
        coe_leftCornerGL_last_castSucc]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right, swap_zero_last_castSucc, coe_rightCornerGL_zero_succ,
        coe_leftCornerGL_castSucc_last, Function.comp_apply]
    | cast j =>
      rw [swap_zero_last_castSucc, swap_zero_last_castSucc, coe_rightCornerGL_succ_succ,
        coe_leftCornerGL_castSucc_castSucc, coe_permutationGL_inv_mul_mul_permutationGL_apply,
        GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_apply]

/-! ## Congruence modulo an ideal -/

/-- Applying a ring homomorphism entrywise commutes with the reflected transpose. -/
theorem map_unop_reflectedTranspose (f : A →+* B) (g : GL (Fin (n + 1)) A) :
    GeneralLinearGroup.map f (reflectedTranspose n g).unop =
      (reflectedTranspose n (GeneralLinearGroup.map f g)).unop :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp [coe_unop_reflectedTranspose_apply]

/-- The reflected transpose of `g` is congruent to the identity modulo `I` exactly when `g` is. -/
theorem unop_reflectedTranspose_mem_ker_map_quotientMk_iff (I : Ideal A)
    (g : GL (Fin (n + 1)) A) :
    (reflectedTranspose n g).unop ∈
        (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker ↔
      g ∈ (GeneralLinearGroup.map (n := Fin (n + 1)) (Ideal.Quotient.mk I)).ker := by
  simp only [MonoidHom.mem_ker, map_unop_reflectedTranspose]
  constructor <;> intro h
  · simpa using congr_arg (fun x ↦ (reflectedTranspose n x).unop) h
  · rw [h, map_one, MulOpposite.unop_one]

end TauCeti
