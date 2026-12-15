/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.Matrix.WongSequence
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.LinearAlgebra.End.Fitting.Matrix

/-!
# The Weierstrass form of a regular matrix pencil

A *Weierstrass form* of the pencil `λ B + A` of square matrices over a commutative ring, the
pencil of the linear differential-algebraic equation `B u' + A u = d`, consists of invertible
matrices `P`, `Q`, a splitting `n = r + q` of the indices, a block `C` and a nilpotent block `N`
with

  `P B Q = diag (1, N)` and `P A Q = diag (C, 1)`.

In these coordinates the equation splits into the ordinary differential equation `y' + C y = ·`
and the algebraic part `N w' + w = ·`. Over a field, every regular pencil, one with
`det (λ B + A) ≠ 0` for some `λ`, has a Weierstrass form: with `D = λ B + A` invertible, the
Fitting decomposition of `D⁻¹ B` (`Module.End.exists_basis_toMatrix_eq_fromBlocks`) gives the two
blocks, which are then normalized.

Over a nontrivial coefficient ring, the size `q` of the nilpotent block is independent of the
form. The nilpotency index of `N` is independent of the form even over the trivial ring.
Following the Wong-sequence approach of Berger–Ilchmann–Trenn, in the coordinates of any
Weierstrass form, the `k`-th term of the Wong sequence
`𝒲₀ = 0`, `𝒲ₖ₊₁ = B⁻¹ (A 𝒲ₖ)` of the pencil (`Matrix.wongSequence`) is the kernel of `Nᵏ`,
embedded by the columns of `Q` that belong to the nilpotent block. So the sequence, which is
defined by `B` and `A` alone, becomes stationary exactly at the nilpotency index, and its union
has rank `q` when the coefficient ring is nontrivial.

## Main definitions

* `TauCeti.WeierstrassForm B A`: the data of a Weierstrass form of the pencil `λ B + A`.
* `TauCeti.WeierstrassForm.transpose`: the transposed Weierstrass form, of the pencil
  `λ Bᵀ + Aᵀ`.

## Main results

* `TauCeti.nonempty_weierstrassForm`: a regular pencil has a Weierstrass form.
* `TauCeti.WeierstrassForm.wongSequence_eq`: the Wong sequence of the pencil in the coordinates
  of a Weierstrass form.
* `TauCeti.WeierstrassForm.nilpotencyClass_N`, `TauCeti.WeierstrassForm.q_eq_finrank`: the
  nilpotency index of `N` and the size of the nilpotent block in terms of the Wong sequence.
* `TauCeti.WeierstrassForm.q_eq_and_nilpotencyClass_eq`: any two Weierstrass forms of a pencil
  over a nontrivial commutative ring have nilpotent blocks of the same size and the same
  nilpotency index.

## References

* E. Hairer, G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer, 1996,
  Theorem VII.1.1.
* P. Kunkel, V. Mehrmann, *Differential-Algebraic Equations*, EMS, 2006, Theorem 2.1.7,
  Definition 2.1.9 and Lemma 2.1.10.
* K.-T. Wong, *The eigenvalue problem `λ T x + S x`*, J. Differential Equations 16 (1974),
  270–280.
* T. Berger, A. Ilchmann, S. Trenn, *The quasi-Weierstraß form for regular matrix pencils*,
  Linear Algebra Appl. 436 (2012), 4052–4069.

The existence proof is adapted from `NASC.exists_weierstrassDecomposition` in
`NASC/StiffAndGeometric/StiffEquations.lean` of lean-NASC (https://github.com/bjbraams/lean-NASC).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {K : Type*} {n : ℕ}

/-- A *Weierstrass form* of the pencil `λ B + A`, the pencil of `B u' + A u = d`: invertible `P`,
`Q` and a splitting `n = r + q` of the indices with `P B Q = diag (1, N)` and
`P A Q = diag (C, 1)`, `N` nilpotent. -/
structure WeierstrassForm [CommRing K] (B A : Matrix (Fin n) (Fin n) K) where
  /-- The size of the differential block. -/
  r : ℕ
  /-- The size of the nilpotent block. -/
  q : ℕ
  /-- The splitting of the indices. -/
  e : Fin r ⊕ Fin q ≃ Fin n
  /-- The left transformation. -/
  P : Matrix (Fin n) (Fin n) K
  /-- The right transformation. -/
  Q : Matrix (Fin n) (Fin n) K
  /-- The differential block. -/
  C : Matrix (Fin r) (Fin r) K
  /-- The nilpotent block. -/
  N : Matrix (Fin q) (Fin q) K
  /-- The left transformation is invertible. -/
  isUnit_det_P : IsUnit P.det
  /-- The right transformation is invertible. -/
  isUnit_det_Q : IsUnit Q.det
  /-- The algebraic block is nilpotent. -/
  isNilpotent_N : IsNilpotent N
  /-- The transformed leading matrix is `diag (1, N)`. -/
  eq_B : P * B * Q = reindex e e (fromBlocks 1 0 0 N)
  /-- The transformed matrix `A` is `diag (C, 1)`. -/
  eq_A : P * A * Q = reindex e e (fromBlocks C 0 0 1)

/-- **Existence of the Weierstrass form**: a regular pencil, one with `det (λ B + A) ≠ 0` for
some `λ`, has a Weierstrass form. -/
theorem nonempty_weierstrassForm [Field K] {B A : Matrix (Fin n) (Fin n) K}
    (hreg : ∃ lam : K, (lam • B + A).det ≠ 0) : Nonempty (WeierstrassForm B A) := by
  classical
  obtain ⟨z, hz⟩ := hreg
  set D := z • B + A
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr hz
  obtain ⟨r, s, e, T, Q, R, S, hTQ, hR, hS, hB⟩ := Matrix.exists_mul_mul_eq_reindex_fromBlocks
    (D⁻¹ * B)
  have hre (X Y : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) K) :
      reindex e e X * reindex e e Y = reindex e e (X * Y) := by
    simp only [reindex_apply, submatrix_mul_equiv]
  have hA : T * (D⁻¹ * A) * Q = reindex e e (fromBlocks (1 - z • R) 0 0 (1 - z • S)) := by
    have hDA : D⁻¹ * A = 1 - z • (D⁻¹ * B) := by
      refine eq_sub_of_add_eq' ?_
      simpa only [D, Matrix.mul_add, Matrix.mul_smul] using Matrix.nonsing_inv_mul D hD
    have hblk : fromBlocks (1 - z • R) 0 0 (1 - z • S) = 1 - z • fromBlocks R 0 0 S := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    simp only [hDA, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTQ, Matrix.mul_smul,
      Matrix.smul_mul, hB, hblk]
    ext i j
    simp [Matrix.one_apply]
  -- Normalize the two diagonal blocks of `D⁻¹ B` and `D⁻¹ A`.
  have hM : IsUnit (1 - z • S) := (hS.smul z).isUnit_one_sub
  have hMd : IsUnit (1 - z • S).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  set W := reindex e e (fromBlocks R⁻¹ 0 0 (1 - z • S)⁻¹)
  refine ⟨⟨r, s, e, W * T * D⁻¹, Q, R⁻¹ * (1 - z • R), (1 - z • S)⁻¹ * S, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [det_mul, W, det_reindex_self, det_fromBlocks_zero₂₁] using
      ((isUnit_nonsing_inv_det _ hR).mul (isUnit_nonsing_inv_det _ hMd)).mul
        (isUnit_det_of_right_inverse hTQ) |>.mul (isUnit_nonsing_inv_det _ hD)
  · exact isUnit_det_of_left_inverse hTQ
  · obtain ⟨k, hk⟩ := hS
    have hcomm : Commute (1 - z • S) S :=
      (Commute.one_left S).sub_left ((Commute.refl S).smul_left z)
    obtain ⟨_⟩ := hM.nonempty_invertible
    replace hcomm : Commute (1 - z • S)⁻¹ S := invOf_eq_nonsing_inv (1 - z • S) ▸ hcomm.invOf_left
    exact ⟨k, by rw [hcomm.mul_pow, hk, Matrix.mul_zero]⟩
  · rw [show W * T * D⁻¹ * B * Q = W * (T * (D⁻¹ * B) * Q) by simp only [Matrix.mul_assoc], hB,
      hre, fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ hR]
  · rw [show W * T * D⁻¹ * A * Q = W * (T * (D⁻¹ * A) * Q) by simp only [Matrix.mul_assoc], hA,
      hre, fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ hMd]

namespace WeierstrassForm

variable [CommRing K] {B A : Matrix (Fin n) (Fin n) K} (W : WeierstrassForm B A)

/-- The transpose of a Weierstrass form: from `P B Q = diag (1, N)` and `P A Q = diag (C, 1)`,
`Qᵀ Bᵀ Pᵀ = diag (1, Nᵀ)` and `Qᵀ Aᵀ Pᵀ = diag (Cᵀ, 1)`, a Weierstrass form of the transposed
pencil `λ Bᵀ + Aᵀ`. -/
def transpose : WeierstrassForm Bᵀ Aᵀ where
  r := W.r
  q := W.q
  e := W.e
  P := W.Qᵀ
  Q := W.Pᵀ
  C := W.Cᵀ
  N := W.Nᵀ
  isUnit_det_P := by rw [det_transpose]; exact W.isUnit_det_Q
  isUnit_det_Q := by rw [det_transpose]; exact W.isUnit_det_P
  isNilpotent_N := by exact Matrix.isNilpotent_transpose_iff.mpr W.isNilpotent_N
  eq_B := by
    simpa [Matrix.mul_assoc, transpose_reindex, fromBlocks_transpose] using
      congrArg Matrix.transpose W.eq_B
  eq_A := by
    simpa [Matrix.mul_assoc, transpose_reindex, fromBlocks_transpose] using
      congrArg Matrix.transpose W.eq_A

/-- The differential block of the transposed form has the size of the original one. -/
@[simp] theorem transpose_r : W.transpose.r = W.r := (rfl)

/-- The nilpotent block of the transposed form has the size of the original one. -/
@[simp] theorem transpose_q : W.transpose.q = W.q := (rfl)

/-- The transposed form splits the indices as the original one, after the identification of the
block sizes by `transpose_r` and `transpose_q`. -/
@[simp] theorem transpose_e :
    W.transpose.e = ((finCongr W.transpose_r).sumCongr (finCongr W.transpose_q)).trans W.e :=
  Equiv.ext (by rintro (i | i) <;> rfl)

/-- The left transformation of the transposed form is `Qᵀ`. -/
@[simp] theorem transpose_P : W.transpose.P = W.Qᵀ := (rfl)

/-- The right transformation of the transposed form is `Pᵀ`. -/
@[simp] theorem transpose_Q : W.transpose.Q = W.Pᵀ := (rfl)

/-- The differential block of the transposed form is `Cᵀ`, after the identification of the block
sizes by `transpose_r`. -/
@[simp] theorem transpose_C :
    W.transpose.C = W.Cᵀ.submatrix (Fin.cast W.transpose_r) (Fin.cast W.transpose_r) := (rfl)

/-- The nilpotent block of the transposed form is `Nᵀ`, after the identification of the block
sizes by `transpose_q`. -/
@[simp] theorem transpose_N :
    W.transpose.N = W.Nᵀ.submatrix (Fin.cast W.transpose_q) (Fin.cast W.transpose_q) := (rfl)

/-- Transposing a Weierstrass form twice recovers the original form. -/
@[simp] theorem transpose_transpose : W.transpose.transpose = W := (rfl)

/-! ### The pencil in the coordinates of a Weierstrass form

A vector of `Fin n → K` is written `Q (y ⊕ w)`, with `y` in the differential block and `w` in the
nilpotent block: in Lean, `W.Q *ᵥ (Sum.elim y w ∘ W.e.symm)`. -/

/-- In the coordinates of a Weierstrass form, `B` acts as `diag (1, N)`:
`P B Q (y ⊕ w) = y ⊕ N w`. -/
theorem mulVec_B_mulVec_Q (y : Fin W.r → K) (w : Fin W.q → K) :
    W.P *ᵥ B *ᵥ W.Q *ᵥ (Sum.elim y w ∘ W.e.symm) = Sum.elim y (W.N *ᵥ w) ∘ W.e.symm := by
  rw [mulVec_mulVec, mulVec_mulVec, W.eq_B, reindex_apply, submatrix_mulVec_equiv,
    fromBlocks_mulVec]
  simp [Function.comp_assoc]

/-- In the coordinates of a Weierstrass form, `A` acts as `diag (C, 1)`:
`P A Q (y ⊕ w) = C y ⊕ w`. -/
theorem mulVec_A_mulVec_Q (y : Fin W.r → K) (w : Fin W.q → K) :
    W.P *ᵥ A *ᵥ W.Q *ᵥ (Sum.elim y w ∘ W.e.symm) = Sum.elim (W.C *ᵥ y) w ∘ W.e.symm := by
  rw [mulVec_mulVec, mulVec_mulVec, W.eq_A, reindex_apply, submatrix_mulVec_equiv,
    fromBlocks_mulVec]
  simp [Function.comp_assoc]

/-- In the coordinates of a Weierstrass form, `B Q (y ⊕ w) = A Q (y' ⊕ w')` exactly when
`y = C y'` and `N w = w'`. -/
theorem B_mulVec_eq_A_mulVec_iff {y y' : Fin W.r → K} {w w' : Fin W.q → K} :
    B *ᵥ W.Q *ᵥ (Sum.elim y w ∘ W.e.symm) = A *ᵥ W.Q *ᵥ (Sum.elim y' w' ∘ W.e.symm) ↔
      y = W.C *ᵥ y' ∧ W.N *ᵥ w = w' := by
  have hP : Function.Injective W.P.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr W.isUnit_det_P)
  rw [← hP.eq_iff, mulVec_B_mulVec_Q, mulVec_A_mulVec_Q,
    W.e.symm.surjective.injective_comp_right.eq_iff, Sum.elim_eq_iff]

/-- Every vector has coordinates with respect to a Weierstrass form: it is `Q (y ⊕ w)` for some
`y` in the differential block and `w` in the nilpotent block. -/
theorem exists_eq_Q_mulVec (x : Fin n → K) :
    ∃ (y : Fin W.r → K) (w : Fin W.q → K), x = W.Q *ᵥ (Sum.elim y w ∘ W.e.symm) := by
  refine ⟨(W.Q⁻¹ *ᵥ x) ∘ W.e ∘ Sum.inl, (W.Q⁻¹ *ᵥ x) ∘ W.e ∘ Sum.inr, ?_⟩
  rw [← Function.comp_assoc, ← Function.comp_assoc, Sum.elim_comp_inl_inr]
  simp [Function.comp_assoc, mulVec_mulVec, mul_nonsing_inv _ W.isUnit_det_Q]

/-- The columns of `Q` that belong to the nilpotent block, as a matrix, send `w` to
`Q (0 ⊕ w)`. -/
theorem submatrix_Q_mulVec (w : Fin W.q → K) :
    W.Q.submatrix id (W.e ∘ Sum.inr) *ᵥ w = W.Q *ᵥ (Sum.elim 0 w ∘ W.e.symm) := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  rw [← W.e.sum_comp, Fintype.sum_sum_type]
  simp

/-- The columns of `Q` that belong to the nilpotent block are linearly independent: the map
`w ↦ Q (0 ⊕ w)` is injective. -/
theorem mulVec_submatrix_Q_injective :
    Function.Injective (W.Q.submatrix id (W.e ∘ Sum.inr)).mulVec := by
  intro w w' h
  have hQ : Function.Injective W.Q.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr W.isUnit_det_Q)
  rw [submatrix_Q_mulVec, submatrix_Q_mulVec, hQ.eq_iff,
    W.e.symm.surjective.injective_comp_right.eq_iff, Sum.elim_eq_iff] at h
  exact h.2

/-! ### Invariance of the nilpotent block -/

/-- **The Wong sequence in the coordinates of a Weierstrass form**: its `k`-th term is the kernel
of `Nᵏ`, embedded by the columns of `Q` that belong to the nilpotent block:
`𝒲ₖ = {Q (0 ⊕ w) | Nᵏ w = 0}`. -/
theorem wongSequence_eq (k : ℕ) :
    wongSequence B A k =
      (LinearMap.ker (W.N ^ k).mulVecLin).map (W.Q.submatrix id (W.e ∘ Sum.inr)).mulVecLin := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    simp only [mem_wongSequence_succ, ih, Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply,
      submatrix_Q_mulVec, pow_succ, ← mulVec_mulVec]
    constructor
    · rintro ⟨_, ⟨w', hw', rfl⟩, hz⟩
      obtain ⟨y, w, rfl⟩ := W.exists_eq_Q_mulVec x
      obtain ⟨rfl, rfl⟩ := W.B_mulVec_eq_A_mulVec_iff.mp hz.symm
      exact ⟨w, hw', by simp⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨W.N *ᵥ w, hw, rfl⟩, (W.B_mulVec_eq_A_mulVec_iff.mpr ⟨by simp, rfl⟩).symm⟩

/-- The union of the Wong sequence of a pencil is the space of the nilpotent block of any of its
Weierstrass forms: the span of the columns of `Q` that belong to that block. -/
theorem iSup_wongSequence :
    ⨆ k, wongSequence B A k = LinearMap.range (W.Q.submatrix id (W.e ∘ Sum.inr)).mulVecLin := by
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · rw [W.wongSequence_eq]
    exact LinearMap.map_le_range
  · obtain ⟨k, hk⟩ := W.isNilpotent_N
    refine le_iSup_of_le k ?_
    rw [W.wongSequence_eq, hk, mulVecLin_zero, LinearMap.ker_zero, Submodule.map_top]

/-- `Nᵏ = 0` exactly when the Wong sequence of the pencil has reached its union at `k`. -/
theorem N_pow_eq_zero_iff (k : ℕ) :
    W.N ^ k = 0 ↔ wongSequence B A k = ⨆ j, wongSequence B A j := by
  rw [W.iSup_wongSequence, W.wongSequence_eq, LinearMap.range_eq_map,
    (Submodule.map_injective_of_injective W.mulVec_submatrix_Q_injective).eq_iff,
    LinearMap.ker_eq_top, ← mulVecLin_zero, mulVecLin_inj]

/-- The nilpotency index of the nilpotent block of a Weierstrass form is the first index at which
the Wong sequence of the pencil reaches its union. The right side does not mention the form. -/
theorem nilpotencyClass_N :
    nilpotencyClass W.N = sInf {k | wongSequence B A k = ⨆ j, wongSequence B A j} := by
  simp only [nilpotencyClass, W.N_pow_eq_zero_iff]

/-- Over a nontrivial commutative ring, the size of the nilpotent block of a Weierstrass form is
the rank of the union of the Wong sequence of the pencil. The right side does not mention the
form. -/
theorem q_eq_finrank [Nontrivial K] :
    W.q = Module.finrank K ↥(⨆ k, wongSequence B A k) := by
  rw [W.iSup_wongSequence, LinearMap.finrank_range_of_inj W.mulVec_submatrix_Q_injective,
    Module.finrank_fin_fun]

/-- **Invariance of the Weierstrass form**: any two Weierstrass forms of a pencil over a
nontrivial commutative ring have nilpotent blocks of the same size and of the same nilpotency
index. -/
theorem q_eq_and_nilpotencyClass_eq [Nontrivial K] (W W' : WeierstrassForm B A) :
    W.q = W'.q ∧ nilpotencyClass W.N = nilpotencyClass W'.N :=
  ⟨by rw [W.q_eq_finrank, W'.q_eq_finrank], by rw [W.nilpotencyClass_N, W'.nilpotencyClass_N]⟩

end WeierstrassForm

end TauCeti
