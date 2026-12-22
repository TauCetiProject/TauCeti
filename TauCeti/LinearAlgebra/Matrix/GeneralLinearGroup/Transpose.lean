/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Transposition on the general linear group

Mathlib's transpose equivalence identifies a general linear group with its opposite group.
This file records that applying the equivalence twice recovers the original invertible matrix,
that transposition preserves the determinant and the positive-determinant subgroup `Matrix.GLPos`,
and that it commutes with applying a ring homomorphism `f` entrywise, so that it preserves the
kernel of the induced map `GL n R → GL n S`, the matrices congruent to the identity modulo the
kernel of `f`, and restricts to an anti-automorphism of that kernel. For `f` the reduction modulo an
ideal `I`, the kernel is the group `GL_n(R, I)` of invertible matrices congruent to the identity
modulo `I`.

It also records how an invertible matrix `g` acts by congruence `X ↦ g X gᵀ` on square matrices:
congruence by `g⁻¹` undoes it, so it is injective, and it intertwines conjugation by `g`, in that
`(g N g⁻¹) (g C gᵀ) (g N g⁻¹)ᵀ = g (N C Nᵀ) gᵀ`. When `C B = 1`, `g` preserves `C` under
congruence (`g C gᵀ = C`) exactly when its transpose preserves `B` (`gᵀ B g = B`).

Over a commutative semiring, `ᵀM P X = a P` for `M`, `P` invertible exactly when `P⁻¹` conjugates
`X` to `a • ᵀ(M⁻¹)` (`Matrix.GeneralLinearGroup.transpose_mul_mul_eq_smul_iff`), the form in which
an invariant pairing with invertible Gram matrix `P` conjugates a representation to a twisted
contragredient.

## Main definitions

* `Matrix.GeneralLinearGroup.transposeMulEquivKerMap n f`: transposition, as an anti-automorphism
  of the kernel of `GeneralLinearGroup.map f : GL n R → GL n S`.

## Main results

* `Matrix.GeneralLinearGroup.inv_congruence_congruence`: congruence by `g⁻¹` undoes congruence
  by `g`.
* `Matrix.GeneralLinearGroup.congruence_injective`: congruence by `g` is injective.
* `Matrix.GeneralLinearGroup.conj_congruence_congruence`: congruence by a conjugate `g N g⁻¹` of
  a congruate `g C gᵀ` is the congruate of `N C Nᵀ`.
* `Matrix.GeneralLinearGroup.mul_mul_transpose_eq_iff_transpose_mul_mul_eq`: for `C B = 1`,
  `g C gᵀ = C` exactly when `gᵀ B g = B`.
* `Matrix.GeneralLinearGroup.transpose_mul_mul_eq_smul_iff`: for `M`, `P` invertible,
  `ᵀM P X = a P` exactly when `X P⁻¹ = P⁻¹ (a • ᵀ(M⁻¹))`.
* `Matrix.GeneralLinearGroup.map_unop_transposeMulEquiv`: applying a ring homomorphism entrywise
  commutes with transposition.
* `Matrix.GeneralLinearGroup.unop_transposeMulEquiv_mem_ker_map_iff`: the transpose of `g` lies in
  the kernel of `GeneralLinearGroup.map f` exactly when `g` does.
* `Matrix.GeneralLinearGroup.coe_unop_transposeMulEquivKerMap`: the matrix underlying the transpose
  of an element `x` of the kernel is the transpose of `x`.
* `Matrix.GeneralLinearGroup.unop_transposeMulEquivKerMap_unop_transposeMulEquivKerMap`,
  `Matrix.GeneralLinearGroup.transposeMulEquivKerMap_symm_apply_op`: transposition on the kernel is
  an involution.

## Provenance

The compatibility with ring homomorphisms and the anti-automorphism of the kernel are adapted from
[TauCetiProject/TauCeti#59515](https://github.com/TauCetiProject/TauCeti/pull/59515) (CBirkbeck).
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Transposing an invertible matrix twice is the identity. -/
@[simp] theorem transposeMulEquiv_transposeMulEquiv (g : GL n R) :
    (transposeMulEquiv n (transposeMulEquiv n g).unop).unop = g := by
  have h := (transposeMulEquiv (R := R) n).apply_symm_apply (MulOpposite.op g)
  rw [transposeMulEquiv_symm_apply_op] at h
  exact congrArg MulOpposite.unop h

/-- Transposition preserves the determinant of an invertible matrix. -/
@[simp] theorem det_unop_transposeMulEquiv (g : GL n R) :
    GeneralLinearGroup.det (transposeMulEquiv n g).unop = GeneralLinearGroup.det g :=
  Units.ext <| by simp

/-- Transposition preserves `Matrix.GLPos`. -/
theorem transposeMulEquiv_mem_glpos [LinearOrder R] [IsStrictOrderedRing R]
    {g : GL n R} (hg : g ∈ GLPos n R) :
    (transposeMulEquiv n g).unop ∈ GLPos n R := by
  rw [mem_glpos, val_det_apply] at hg ⊢
  rwa [coe_unop_transposeMulEquiv, Matrix.det_transpose]

/-- The transpose of `g⁻¹` is a right inverse of the transpose of `g`. -/
theorem coe_transpose_mul_coe_inv_transpose (g : GL n R) :
    (g : Matrix n n R)ᵀ * ((g⁻¹ : GL n R) : Matrix n n R)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]

/-- **Congruence by `g⁻¹` undoes congruence by `g`:** `g⁻¹ (g X gᵀ) (g⁻¹)ᵀ = X`. -/
theorem inv_congruence_congruence (g : GL n R) (X : Matrix n n R) :
    ((g⁻¹ : GL n R) : Matrix n n R) * ((g : Matrix n n R) * X * (g : Matrix n n R)ᵀ) *
        ((g⁻¹ : GL n R) : Matrix n n R)ᵀ = X := by
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left, coe_transpose_mul_coe_inv_transpose,
    Matrix.mul_one]

/-- Congruence `X ↦ g X gᵀ` by an invertible matrix `g` is injective. -/
theorem congruence_injective (g : GL n R) :
    Function.Injective fun X : Matrix n n R => (g : Matrix n n R) * X * (g : Matrix n n R)ᵀ :=
  Function.LeftInverse.injective (g := fun Y => ((g⁻¹ : GL n R) : Matrix n n R) * Y *
    ((g⁻¹ : GL n R) : Matrix n n R)ᵀ) (inv_congruence_congruence g)

/-- **Congruence intertwines conjugation.** Congruence by the conjugate `g N g⁻¹` of the congruate
`g C gᵀ` is the congruate of `N C Nᵀ`: `(g N g⁻¹) (g C gᵀ) (g N g⁻¹)ᵀ = g (N C Nᵀ) gᵀ`. -/
theorem conj_congruence_congruence (g N : GL n R) (C : Matrix n n R) :
    ((g * N * g⁻¹ : GL n R) : Matrix n n R) * ((g : Matrix n n R) * C * (g : Matrix n n R)ᵀ) *
        ((g * N * g⁻¹ : GL n R) : Matrix n n R)ᵀ =
      (g : Matrix n n R) * ((N : Matrix n n R) * C * (N : Matrix n n R)ᵀ) *
        (g : Matrix n n R)ᵀ := by
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [← Matrix.mul_assoc (g : Matrix n n R)ᵀ, coe_transpose_mul_coe_inv_transpose,
    Matrix.one_mul]

/-- **Preserving a form versus preserving its inverse.** For `C B = 1`, an invertible matrix `g`
satisfies `g C gᵀ = C` exactly when `gᵀ B g = B`. -/
theorem mul_mul_transpose_eq_iff_transpose_mul_mul_eq {B C : Matrix n n R} (hCB : C * B = 1)
    (g : GL n R) :
    (g : Matrix n n R) * C * (g : Matrix n n R)ᵀ = C ↔
      (g : Matrix n n R)ᵀ * B * (g : Matrix n n R) = B := by
  -- The forward direction, for every invertible matrix and every pair with `C B = 1`.
  have key (g : GL n R) {B C : Matrix n n R} (hCB : C * B = 1)
      (h : (g : Matrix n n R) * C * (g : Matrix n n R)ᵀ = C) :
      (g : Matrix n n R)ᵀ * B * (g : Matrix n n R) = B := by
    set G := (g : Matrix n n R)
    -- `(Gᵀ B G) C Gᵀ = Gᵀ B (G C Gᵀ) = Gᵀ B C = Gᵀ`, so `(Gᵀ B G) C = 1` as `Gᵀ` is invertible.
    have h1 : Gᵀ * B * G * C * Gᵀ = Gᵀ := by
      rw [Matrix.mul_assoc (Gᵀ * B * G), Matrix.mul_assoc (Gᵀ * B), ← Matrix.mul_assoc G, h,
        Matrix.mul_assoc, mul_eq_one_comm.mp hCB, Matrix.mul_one]
    have h2 : Gᵀ * B * G * C = 1 := by
      calc Gᵀ * B * G * C = Gᵀ * B * G * C * (Gᵀ * ((g⁻¹ : GL n R) : Matrix n n R)ᵀ) := by
            rw [coe_transpose_mul_coe_inv_transpose, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.mul_assoc, h1, coe_transpose_mul_coe_inv_transpose]
    calc Gᵀ * B * G = Gᵀ * B * G * C * B := by rw [Matrix.mul_assoc _ C, hCB, Matrix.mul_one]
      _ = B := by rw [h2, Matrix.one_mul]
  -- The reverse direction is the forward one for `gᵀ`, with `B` and `C` exchanged.
  refine ⟨key g hCB, fun h ↦ ?_⟩
  have := key (transposeMulEquiv n g).unop (mul_eq_one_comm.mp hCB)
    (by rwa [coe_unop_transposeMulEquiv, Matrix.transpose_transpose])
  rwa [coe_unop_transposeMulEquiv, Matrix.transpose_transpose] at this

section CommSemiring

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]

/-- **An invertible Gram matrix conjugates to a twisted contragredient.** For `M`, `P ∈ GL_ι(K)`,
a matrix `X` and a scalar `a`, `ᵀM P X = a P` exactly when `X P⁻¹ = P⁻¹ (a • ᵀ(M⁻¹))`. -/
theorem transpose_mul_mul_eq_smul_iff (M P : GL ι K) (X : Matrix ι ι K) (a : K) :
    (M : Matrix ι ι K)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      X * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
        ((P⁻¹ : GL ι K) : Matrix ι ι K) * (a • ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ) := by
  have hQT : ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * (M : Matrix ι ι K)ᵀ = 1 := by
    rw [← transpose_mul, Units.mul_inv, transpose_one]
  have hTQ : (M : Matrix ι ι K)ᵀ * ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ = 1 := by
    rw [← transpose_mul, Units.inv_mul, transpose_one]
  -- both sides say `P X = a • (ᵀ(M⁻¹) P)`
  have key : (M : Matrix ι ι K)ᵀ * P * X = a • (P : Matrix ι ι K) ↔
      (P : Matrix ι ι K) * X = a • (((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * P) := by
    constructor
    · intro h
      calc (P : Matrix ι ι K) * X =
            ((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * ((M : Matrix ι ι K)ᵀ * P * X) := by
            rw [← mul_assoc, ← mul_assoc, hQT, one_mul]
        _ = a • (((M⁻¹ : GL ι K) : Matrix ι ι K)ᵀ * P) := by rw [h, mul_smul_comm]
    · intro h
      rw [mul_assoc, h, mul_smul_comm, ← mul_assoc, hTQ, one_mul]
  rw [key, Units.mul_inv_eq_iff_eq_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, smul_mul_assoc]

end CommSemiring

section Map

variable {S : Type*} [CommRing S]

/-- Applying a ring homomorphism entrywise commutes with transposition. -/
@[simp]
theorem map_unop_transposeMulEquiv (f : R →+* S) (g : GL n R) :
    map f (transposeMulEquiv n g).unop = (transposeMulEquiv n (map f g)).unop :=
  Units.ext <| Matrix.ext fun _ _ ↦ by
    simp only [GeneralLinearGroup.map_apply, coe_unop_transposeMulEquiv, Matrix.transpose_apply]

/-- The transpose of `g` lies in the kernel of `GeneralLinearGroup.map f` exactly when `g` does:
transposition preserves congruence to the identity modulo the kernel of `f`. -/
theorem unop_transposeMulEquiv_mem_ker_map_iff (f : R →+* S) (g : GL n R) :
    (transposeMulEquiv n g).unop ∈ (map (n := n) f).ker ↔ g ∈ (map (n := n) f).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, map_unop_transposeMulEquiv, MulOpposite.unop_eq_one_iff,
    MulEquiv.map_eq_one_iff]

variable (n) in
/-- Transposition, as an anti-automorphism of the kernel of `GeneralLinearGroup.map f`, the group of
invertible matrices congruent to the identity modulo the kernel of `f`. -/
def transposeMulEquivKerMap (f : R →+* S) :
    (map (n := n) f).ker ≃* ((map (n := n) f).ker)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨(transposeMulEquiv n x).unop,
    (unop_transposeMulEquiv_mem_ker_map_iff _ _).2 x.property⟩
  invFun x := ⟨(transposeMulEquiv n x.unop).unop,
    (unop_transposeMulEquiv_mem_ker_map_iff _ _).2 x.unop.property⟩
  left_inv x := Subtype.ext <| by simp
  right_inv x := MulOpposite.unop_injective <| Subtype.ext <| by simp
  map_mul' x y := MulOpposite.unop_injective <| Subtype.ext <| by simp

/-- The matrix underlying the transpose of an element `x` of the kernel of
`GeneralLinearGroup.map f` is the transpose of `x`. -/
@[simp]
theorem coe_unop_transposeMulEquivKerMap (f : R →+* S) (x : (map (n := n) f).ker) :
    ((transposeMulEquivKerMap n f x).unop : GL n R) = (transposeMulEquiv n (x : GL n R)).unop :=
  (rfl)

/-- Transposing an element of the kernel of `GeneralLinearGroup.map f` twice gives it back. -/
@[simp]
theorem unop_transposeMulEquivKerMap_unop_transposeMulEquivKerMap (f : R →+* S)
    (x : (map (n := n) f).ker) :
    (transposeMulEquivKerMap n f (transposeMulEquivKerMap n f x).unop).unop = x :=
  Subtype.ext <| by simp

/-- Transposition on the kernel of `GeneralLinearGroup.map f` is its own inverse. -/
@[simp]
theorem transposeMulEquivKerMap_symm_apply_op (f : R →+* S) (x : (map (n := n) f).ker) :
    (transposeMulEquivKerMap n f).symm (MulOpposite.op x) = (transposeMulEquivKerMap n f x).unop :=
  (rfl)

end Map

end Matrix.GeneralLinearGroup
