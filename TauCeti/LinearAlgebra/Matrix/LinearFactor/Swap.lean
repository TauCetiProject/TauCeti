/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Explicit Sylvester solver and two-factor matrix swap

The determinant `Δ = Matrix.sylvesterDet Y X` and `Matrix.sylvesterAdj Y X` are polynomial in
the entries of the matrices. The normalized solution
`Λ = Matrix.sylvesterSol Y X = Δ⁻¹ • Matrix.sylvesterAdj Y X` solves `Y * Λ - Λ * X = 1`
when `Δ ≠ 0`. On the Zariski-open locus `Matrix.CanSwap X Y`
(`Δ ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0`), `Matrix.factorSwap` preserves the ordered product
`(z I - X) (z I - Y) = (z I - (X + Λ⁻¹)) (z I - (Y - Λ⁻¹))`. On this locus the swap is
involutive and exchanges characteristic polynomials. It commutes with simultaneous conjugation
when `Δ ≠ 0` and acts blockwise on block-diagonal pairs in the swap domain. On diagonal pairs
with disjoint spectra it exchanges the two matrices.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial

namespace Matrix

open scoped Kronecker

section CommRing
variable {R n : Type*} [CommRing R] [DecidableEq n]

/-- The matrix of `A ↦ Y * A - A * X` on `n × n` matrices, indexed by `n × n`. -/
def sylvesterOpMatrix (Y X : Matrix n n R) : Matrix (n × n) (n × n) R :=
  Y ⊗ₖ 1 - 1 ⊗ₖ Xᵀ

/-- The Sylvester operator matrix is a difference of Kronecker products. -/
theorem sylvesterOpMatrix_def (Y X : Matrix n n R) :
    sylvesterOpMatrix Y X = Y ⊗ₖ 1 - 1 ⊗ₖ Xᵀ := (rfl)

variable [Fintype n]

/-- `sylvesterOpMatrix Y X` acts on the vectorized transpose `vec Aᵀ` as the Sylvester operator
`A ↦ Y * A - A * X`. -/
theorem sylvesterOpMatrix_mulVec (Y X A : Matrix n n R) :
    sylvesterOpMatrix Y X *ᵥ vec Aᵀ = vec (Y * A - A * X)ᵀ := by
  rw [sylvesterOpMatrix, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec]
  simp [transpose_mul]

/-- The determinant of the Sylvester operator `A ↦ Y * A - A * X`. -/
def sylvesterDet (Y X : Matrix n n R) : R := (sylvesterOpMatrix Y X).det

/-- The Sylvester determinant is the determinant of `sylvesterOpMatrix`. -/
theorem sylvesterDet_def (Y X : Matrix n n R) :
    sylvesterDet Y X = (sylvesterOpMatrix Y X).det := (rfl)

/-- The adjugate solution to `Y * Λ - Λ * X = sylvesterDet Y X • 1`. -/
def sylvesterAdj (Y X : Matrix n n R) : Matrix n n R :=
  of (Function.curry (cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R))))

/-- The Sylvester adjugate solution is the matrix obtained by applying Cramer's rule to the
vectorized identity, before dividing by the determinant. -/
theorem sylvesterAdj_def (Y X : Matrix n n R) :
    sylvesterAdj Y X =
      of (Function.curry (cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R)))) :=
  (rfl)

end CommRing

end Matrix

namespace RingHom

open Matrix

variable {R S n : Type*} [CommRing R] [CommRing S] [DecidableEq n]

/-- Mapping entries by a ring homomorphism commutes with forming `sylvesterOpMatrix`. -/
@[simp] theorem map_sylvesterOpMatrix (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterOpMatrix Y X).map f = sylvesterOpMatrix (Y.map f) (X.map f) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [sylvesterOpMatrix_def, Matrix.one_apply, apply_ite f]

variable [Fintype n]

/-- Ring homomorphisms commute with `sylvesterDet`. -/
@[simp] theorem map_sylvesterDet (f : R →+* S) (Y X : Matrix n n R) :
    f (sylvesterDet Y X) = sylvesterDet (Y.map f) (X.map f) := by
  simp only [sylvesterDet_def, map_det, mapMatrix_apply, map_sylvesterOpMatrix]

/-- Ring homomorphisms commute with `sylvesterAdj`. -/
@[simp] theorem map_sylvesterAdj (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterAdj Y X).map f = sylvesterAdj (Y.map f) (X.map f) := by
  ext i j
  simp only [sylvesterAdj_def, Matrix.map_apply, of_apply, Function.curry_apply, cramer_apply,
    map_det, mapMatrix_apply, map_updateCol, map_sylvesterOpMatrix]
  congr 2; ext ⟨a, b⟩; simp [Function.uncurry, Matrix.one_apply, apply_ite f]

end RingHom

namespace Matrix

open scoped Kronecker

section CommRing
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- `Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1`. -/
theorem mul_sylvesterAdj_sub_sylvesterAdj_mul (Y X : Matrix n n R) :
    Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1 := by
  apply transpose_injective; rw [← vec_inj, ← sylvesterOpMatrix_mulVec]
  rw [transpose_smul, vec_smul]
  simpa only [vec_eq_uncurry, transpose_apply, sylvesterAdj, of_apply,
    Function.uncurry_curry, sylvesterDet] using
    mulVec_cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R))

/-- The Sylvester determinant is a unit exactly when the Sylvester operator is invertible. -/
theorem isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight (Y X : Matrix n n R) :
    IsUnit (sylvesterDet Y X) ↔ IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
  let e : Matrix n n R ≃ₗ[R] (n × n → R) := (LinearEquiv.curry R R n n).symm
  have he (A : Matrix n n R) : e A = vec Aᵀ := calc
    e A = Function.uncurry A := congrFun (LinearEquiv.coe_curry_symm R R n n) A
    _ = vec Aᵀ := by simp only [vec_eq_uncurry, transpose_apply]
  have hcomp : toLinAlgEquiv' (sylvesterOpMatrix Y X) ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
    refine LinearMap.ext fun A ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, toLinAlgEquiv'_apply,
      LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, he,
      sylvesterOpMatrix_mulVec]
  have hbij : Function.Bijective (toLinAlgEquiv' (sylvesterOpMatrix Y X)) ↔
      Function.Bijective (LinearMap.mulLeft R Y - LinearMap.mulRight R X) :=
    LinearEquiv.bijective_iff_of_comp_eq e e hcomp.symm
  have hu : IsUnit (sylvesterOpMatrix Y X) ↔ IsUnit (toLinAlgEquiv' (sylvesterOpMatrix Y X)) :=
    ⟨fun h ↦ h.map _, fun h ↦ by simpa using h.map (toLinAlgEquiv' (n := n × n) (R := R)).symm⟩
  rw [sylvesterDet, ← isUnit_iff_isUnit_det, hu, Module.End.isUnit_iff, Module.End.isUnit_iff, hbij]

/-- Coprime characteristic polynomials make the Sylvester determinant a unit. -/
theorem isUnit_sylvesterDet_of_isCoprime {X Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) : IsUnit (sylvesterDet Y X) :=
  (isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).2
    (isUnit_mulLeft_sub_mulRight_of_isCoprime h)

/-- Swapping the two arguments of `sylvesterDet` multiplies the determinant by
`(-1) ^ Fintype.card (n × n)`. -/
theorem sylvesterDet_eq_neg_one_pow_mul (X Y : Matrix n n R) :
    sylvesterDet X Y = (-1) ^ Fintype.card (n × n) * sylvesterDet Y X := by
  have hmat : sylvesterOpMatrix X Y =
      -((sylvesterOpMatrix Y X)ᵀ.submatrix (Equiv.prodComm n n) (Equiv.prodComm n n)) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [sylvesterOpMatrix, Matrix.one_apply, eq_comm]
  rw [sylvesterDet, hmat, det_neg, det_submatrix_equiv_self (Equiv.prodComm n n), det_transpose,
    sylvesterDet]

end CommRing

section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The rational candidate `Λ = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X` for `Y * Λ - Λ * X = 1`.
When `sylvesterDet Y X ≠ 0`, it uniquely solves `Y * Λ - Λ * X = 1` (`sylvesterSol_spec`); when
`sylvesterDet Y X = 0`, the totalized formula evaluates to `0`. -/
noncomputable def sylvesterSol (Y X : Matrix n n K) : Matrix n n K :=
  (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X

/-- Unfolding lemma for `sylvesterSol`. -/
theorem sylvesterSol_def (Y X : Matrix n n K) :
    sylvesterSol Y X = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X := by rfl

/-- When `sylvesterDet Y X ≠ 0`, `sylvesterSol Y X` solves `Y * Λ - Λ * X = 1`. -/
theorem sylvesterSol_spec {Y X : Matrix n n K} (h : sylvesterDet Y X ≠ 0) :
    Y * sylvesterSol Y X - sylvesterSol Y X * X = 1 := by
  simp only [sylvesterSol, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    mul_sylvesterAdj_sub_sylvesterAdj_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Uniqueness of the solution to `Y * Λ - Λ * X = 1` when `sylvesterDet Y X ≠ 0`. -/
theorem sylvesterSol_eq_of_mul_sub_mul_eq {Y X Λ : Matrix n n K} (h : sylvesterDet Y X ≠ 0)
    (hΛ : Y * Λ - Λ * X = 1) : Λ = sylvesterSol Y X :=
  ((Module.End.isUnit_iff _).1 ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).1
    (isUnit_iff_ne_zero.2 h))).1 (by simp [hΛ, sylvesterSol_spec h])

/-- Zariski-open condition for reordering `(z I - X) (z I - Y)`: `sylvesterDet Y X ≠ 0` and
`det (sylvesterAdj Y X) ≠ 0`. -/
def CanSwap (X Y : Matrix n n K) : Prop := sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0

/-- Unfolding characterization of `CanSwap X Y`. -/
theorem canSwap_iff (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0 := Iff.rfl

/-- Under `CanSwap X Y`, the Sylvester determinant `sylvesterDet Y X` is nonzero. -/
theorem CanSwap.sylvesterDet_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet Y X ≠ 0 := h.1

/-- Under `CanSwap X Y`, the adjugate solution `sylvesterAdj Y X` has nonzero determinant. -/
theorem CanSwap.det_sylvesterAdj_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterAdj Y X).det ≠ 0 := h.2

/-- Under `CanSwap X Y`, the Sylvester solution `sylvesterSol Y X` has nonzero determinant. -/
theorem CanSwap.det_sylvesterSol_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterSol Y X).det ≠ 0 := by
  rw [sylvesterSol, det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.1)) h.2

/-- `CanSwap X Y` holds if and only if both `sylvesterDet Y X` and `(sylvesterSol Y X).det` are
nonzero. -/
theorem canSwap_iff_det_sylvesterSol_ne_zero (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterSol Y X).det ≠ 0 :=
  and_congr_right fun h ↦ by
    rw [sylvesterSol, det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (inv_ne_zero h))]

/-- For coprime characteristic polynomials, the swap domain is precisely the locus where a
factorization with the two characteristic polynomials exchanged exists. -/
theorem canSwap_iff_exists_charmatrix_mul_charmatrix_eq {X Y : Matrix n n K}
    (hc : IsCoprime X.charpoly Y.charpoly) :
    CanSwap X Y ↔ ∃ S T : Matrix n n K, S.charpoly = Y.charpoly ∧ T.charpoly = X.charpoly ∧
      X.charmatrix * Y.charmatrix = S.charmatrix * T.charmatrix := by
  have h := (isUnit_sylvesterDet_of_isCoprime hc).ne_zero
  rw [canSwap_iff_det_sylvesterSol_ne_zero, and_iff_right h,
    exists_charmatrix_mul_charmatrix_eq_iff_isUnit hc (sylvesterSol_spec h),
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Formula for `(sylvesterSol Y X)⁻¹` in terms of `sylvesterDet Y X` and `sylvesterAdj Y X`. -/
theorem inv_sylvesterSol (Y X : Matrix n n K) :
    (sylvesterSol Y X)⁻¹ = (sylvesterDet Y X * (sylvesterAdj Y X).det⁻¹) •
      (sylvesterAdj Y X).adjugate := by
  rw [sylvesterSol, nonsing_inv_smul, inv_inv, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul]

/-- The pair `(X + Λ⁻¹, Y - Λ⁻¹)` for `Λ = sylvesterSol Y X`, which reorders the two
linear factors on the domain `CanSwap X Y`. -/
noncomputable def factorSwap (X Y : Matrix n n K) : Matrix n n K × Matrix n n K :=
  (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹)

/-- Unfolding lemma for `factorSwap`. -/
theorem factorSwap_def (X Y : Matrix n n K) :
    factorSwap X Y = (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹) := by rfl

private noncomputable def swapUnit {X Y : Matrix n n K} (h : CanSwap X Y) : (Matrix n n K)ˣ :=
  nonsingInvUnit (sylvesterSol Y X) (isUnit_iff_ne_zero.2 h.det_sylvesterSol_ne_zero)

private theorem coe_swapUnit {X Y : Matrix n n K} (h : CanSwap X Y) :
    (swapUnit h : Matrix n n K) = sylvesterSol Y X := rfl

private theorem coe_swapUnit_inv {X Y : Matrix n n K} (h : CanSwap X Y) :
    (↑(swapUnit h)⁻¹ : Matrix n n K) = (sylvesterSol Y X)⁻¹ := by
  rw [coe_units_inv, coe_swapUnit]

private theorem swapUnit_spec {X Y : Matrix n n K} (h : CanSwap X Y) :
    Y * (swapUnit h : Matrix n n K) - (swapUnit h : Matrix n n K) * X = 1 := by
  rw [coe_swapUnit, sylvesterSol_spec h.sylvesterDet_ne_zero]

/-- Under `CanSwap X Y`, `factorSwap X Y` preserves the two-factor characteristic matrix product
`(z I - X) (z I - Y)`. -/
theorem charmatrix_mul_charmatrix_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    X.charmatrix * Y.charmatrix =
      (factorSwap X Y).1.charmatrix * (factorSwap X Y).2.charmatrix := by
  simpa only [factorSwap_def, coe_swapUnit_inv] using
    charmatrix_mul_charmatrix_eq_add_inv (swapUnit_spec h)

/-- Under `CanSwap X Y`, the first output of `factorSwap X Y` has the characteristic polynomial
of `Y`. -/
theorem charpoly_factorSwap_fst {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1.charpoly = Y.charpoly := by
  simpa only [factorSwap_def, coe_swapUnit_inv] using charpoly_add_inv (swapUnit_spec h)

/-- Under `CanSwap X Y`, the second output of `factorSwap X Y` has the characteristic polynomial
of `X`. -/
theorem charpoly_factorSwap_snd {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2.charpoly = X.charpoly := by
  simpa only [factorSwap_def, coe_swapUnit_inv] using charpoly_sub_inv (swapUnit_spec h)

/-- With disjoint spectra, a second factor with the prescribed characteristic polynomial
determines the whole reordered pair. -/
theorem factorSwap_eq_iff {X Y S T : Matrix n n K} (h : CanSwap X Y)
    (hc : IsCoprime X.charpoly Y.charpoly) :
    factorSwap X Y = (S, T) ↔
      X.charmatrix * Y.charmatrix = S.charmatrix * T.charmatrix ∧ T.charpoly = X.charpoly := by
  constructor
  · intro heq
    have hprod := charmatrix_mul_charmatrix_factorSwap h
    have hchar := charpoly_factorSwap_snd h
    rw [heq] at hprod hchar
    exact ⟨hprod, hchar⟩
  · rintro ⟨hprod, hchar⟩
    rw [charmatrix_mul_charmatrix_factorSwap h] at hprod
    obtain ⟨hS, hT⟩ := eq_and_eq_of_charmatrix_mul_charmatrix_eq hprod
      (by rw [hchar, charpoly_factorSwap_fst h]; exact hc)
    exact Prod.ext hS hT

/-- Under `CanSwap X Y`, the first output of `factorSwap X Y` equals `Λ⁻¹ * Y * Λ` for
`Λ = sylvesterSol Y X`. -/
theorem factorSwap_fst_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1 = (sylvesterSol Y X)⁻¹ * Y * sylvesterSol Y X := by
  simpa only [factorSwap_def, coe_swapUnit, coe_swapUnit_inv] using
    ((swapUnit h).inv_mul_mul_eq_add_inv (swapUnit_spec h)).symm

/-- Under `CanSwap X Y`, the second output of `factorSwap X Y` equals `Λ * X * Λ⁻¹` for
`Λ = sylvesterSol Y X`. -/
theorem factorSwap_snd_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2 = sylvesterSol Y X * X * (sylvesterSol Y X)⁻¹ := by
  simpa only [factorSwap_def, coe_swapUnit, coe_swapUnit_inv] using
    ((swapUnit h).mul_mul_inv_eq_sub_inv (swapUnit_spec h)).symm

/-- Independent conjugations of the two matrices preserve nonvanishing of the Sylvester
determinant. -/
theorem sylvesterDet_conj_ne_zero {Y X : Matrix n n K} (P Q : (Matrix n n K)ˣ)
    (h : sylvesterDet Y X ≠ 0) :
    sylvesterDet ((P : Matrix n n K) * Y * (↑P⁻¹ : Matrix n n K))
      ((Q : Matrix n n K) * X * (↑Q⁻¹ : Matrix n n K)) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight,
    Module.End.isUnit_iff]
  have hbij := (Module.End.isUnit_iff _).1
    ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).1 (isUnit_iff_ne_zero.2 h))
  let L := (P.mulLeftLinearEquiv K (Matrix n n K)).trans (Q⁻¹.mulRightLinearEquiv K)
  have hsq : (LinearMap.mulLeft K ((P : Matrix n n K) * Y * (↑P⁻¹ : Matrix n n K)) -
      LinearMap.mulRight K ((Q : Matrix n n K) * X * (↑Q⁻¹ : Matrix n n K))) ∘ₗ L.toLinearMap =
      L.toLinearMap ∘ₗ (LinearMap.mulLeft K Y - LinearMap.mulRight K X) := by
    ext A i j; simp [L, mul_sub, sub_mul, mul_assoc]
  exact (LinearEquiv.bijective_iff_of_comp_eq L L hsq.symm).2 hbij

private theorem sylvesterDet_factorSwap_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet (factorSwap X Y).2 (factorSwap X Y).1 ≠ 0 := by
  have hYX : sylvesterDet X Y ≠ 0 := by
    rw [sylvesterDet_eq_neg_one_pow_mul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h.1
  rw [factorSwap_snd_eq_conj h, factorSwap_fst_eq_conj h]
  simpa only [inv_inv, coe_swapUnit, coe_swapUnit_inv] using
    sylvesterDet_conj_ne_zero (swapUnit h) (swapUnit h)⁻¹ hYX

/-- On the swap domain, the solution for the reordered pair is the negative of the original
Sylvester solution. -/
theorem sylvesterSol_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1 = -sylvesterSol Y X :=
  (sylvesterSol_eq_of_mul_sub_mul_eq (sylvesterDet_factorSwap_ne_zero h) (by
    simpa only [factorSwap_def, Units.val_neg, coe_swapUnit, coe_swapUnit_inv] using
      (swapUnit h).mul_neg_sub_neg_mul_eq_one (swapUnit_spec h))).symm

/-- `CanSwap` is preserved by `factorSwap`, allowing the inverse swap to be applied. -/
theorem canSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    CanSwap (factorSwap X Y).1 (factorSwap X Y).2 := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_factorSwap h, det_neg]
  exact ⟨sylvesterDet_factorSwap_ne_zero h,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) h.det_sylvesterSol_ne_zero⟩

/-- On the open locus `CanSwap X Y`, `factorSwap` is involutive. -/
theorem factorSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    factorSwap (factorSwap X Y).1 (factorSwap X Y).2 = (X, Y) := by
  have hsol : (sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1)⁻¹ = -(sylvesterSol Y X)⁻¹ := by
    rw [sylvesterSol_factorSwap h, ← neg_one_smul K (sylvesterSol Y X), nonsing_inv_smul,
      inv_neg, inv_one, neg_one_smul]
  rw [factorSwap_def, hsol]
  simp [factorSwap_def]

/-- For a nonzero Sylvester determinant, the solution commutes with simultaneous conjugation. -/
theorem sylvesterSol_conj (G : (Matrix n n K)ˣ) {Y X : Matrix n n K} (h : sylvesterDet Y X ≠ 0) :
    sylvesterSol ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K)) =
      (G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K) := by
  refine (sylvesterSol_eq_of_mul_sub_mul_eq (sylvesterDet_conj_ne_zero G G h) ?_).symm
  calc ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) *
        ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K)) -
      ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K)) *
        ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      = (G : Matrix n n K) * (Y * sylvesterSol Y X - sylvesterSol Y X * X) *
          (↑G⁻¹ : Matrix n n K) := by simp [mul_sub, sub_mul, mul_assoc]
    _ = 1 := by rw [sylvesterSol_spec h]; simp

/-- Simultaneous conjugation preserves and reflects membership in the swap domain. -/
theorem canSwap_conj_iff (G : (Matrix n n K)ˣ) (X Y : Matrix n n K) :
    CanSwap ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) ↔ CanSwap X Y := by
  have hforw (H : (Matrix n n K)ˣ) (A B : Matrix n n K) (h : CanSwap A B) :
      CanSwap ((H : Matrix n n K) * A * (↑H⁻¹ : Matrix n n K))
        ((H : Matrix n n K) * B * (↑H⁻¹ : Matrix n n K)) := by
    rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_conj H h.1, det_mul, det_mul]
    exact ⟨sylvesterDet_conj_ne_zero H H h.1, mul_ne_zero (mul_ne_zero
      ((isUnit_iff_isUnit_det _).1 H.isUnit).ne_zero h.det_sylvesterSol_ne_zero)
      ((isUnit_iff_isUnit_det _).1 H⁻¹.isUnit).ne_zero⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using hforw G⁻¹ _ _ h, hforw G X Y⟩

/-- When `sylvesterDet Y X ≠ 0`, `factorSwap` commutes with simultaneous conjugation by
`G : (Matrix n n K)ˣ`. -/
theorem factorSwap_conj (G : (Matrix n n K)ˣ) {X Y : Matrix n n K} (h : sylvesterDet Y X ≠ 0) :
    factorSwap ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) =
      ((G : Matrix n n K) * (factorSwap X Y).1 * (↑G⁻¹ : Matrix n n K),
       (G : Matrix n n K) * (factorSwap X Y).2 * (↑G⁻¹ : Matrix n n K)) := by
  have hinv : ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K))⁻¹ =
      (G : Matrix n n K) * (sylvesterSol Y X)⁻¹ * (↑G⁻¹ : Matrix n n K) := by
    rw [mul_inv_rev, mul_inv_rev, ← coe_units_inv G⁻¹, inv_inv, ← coe_units_inv G, mul_assoc]
  dsimp [factorSwap]; rw [sylvesterSol_conj G h, hinv]
  exact Prod.ext (by simp [mul_add, add_mul, mul_assoc]) (by simp [mul_sub, sub_mul, mul_assoc])

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If the Sylvester determinant of two block-diagonal matrices is nonzero, the Sylvester
determinants of both diagonal block pairs are nonzero. -/
theorem sylvesterDet_ne_zero_of_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    sylvesterDet Y₁ X₁ ≠ 0 ∧ sylvesterDet Y₂ X₂ ≠ 0 := by
  have hker := (LinearMap.isUnit_iff_ker_eq_bot _).1
    ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight _ _).1 (isUnit_iff_ne_zero.2 h))
  have hzero := LinearMap.ker_eq_bot'.1 hker
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hzero
  simp only [← isUnit_iff_ne_zero, isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot', LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  constructor
  · intro A hA
    have hblock := hzero (fromBlocks A 0 0 0) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [sub_eq_zero, sub_eq_zero.1 hA])
    exact (fromBlocks_inj.1 (hblock.trans fromBlocks_zero.symm)).1
  · intro A hA
    have hblock := hzero (fromBlocks 0 0 0 A) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rw [sub_eq_zero, sub_eq_zero.1 hA])
    exact (fromBlocks_inj.1 (hblock.trans fromBlocks_zero.symm)).2.2.2

/-- The Sylvester solution is block diagonal with the two individual solutions when the
combined Sylvester determinant is nonzero. -/
theorem sylvesterSol_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    sylvesterSol (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) =
      fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂) := by
  obtain ⟨h₁, h₂⟩ := sylvesterDet_ne_zero_of_fromBlocks h
  refine (sylvesterSol_eq_of_mul_sub_mul_eq h ?_).symm
  rw [← fromBlocks_one, ← sylvesterSol_spec h₁, ← sylvesterSol_spec h₂, fromBlocks_multiply,
    fromBlocks_multiply]; ext (i | i) (j | j) <;> simp

/-- For a nonzero combined Sylvester determinant, the block-diagonal pair is swappable
exactly when each block pair is swappable. -/
theorem canSwap_fromBlocks_iff {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    CanSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) ↔ CanSwap X₁ Y₁ ∧ CanSwap X₂ Y₂ := by
  obtain ⟨h₁, h₂⟩ := sylvesterDet_ne_zero_of_fromBlocks h
  simp only [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_fromBlocks h,
    det_fromBlocks_zero₂₁, mul_ne_zero_iff, and_iff_right h, and_iff_right h₁, and_iff_right h₂]

/-- On the combined swap domain, `factorSwap` acts blockwise on block-diagonal matrices. -/
theorem factorSwap_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : CanSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂)) :
    factorSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) =
      (fromBlocks (factorSwap X₁ Y₁).1 0 0 (factorSwap X₂ Y₂).1,
       fromBlocks (factorSwap X₁ Y₁).2 0 0 (factorSwap X₂ Y₂).2) := by
  obtain ⟨h₁, h₂⟩ := (canSwap_fromBlocks_iff h.sylvesterDet_ne_zero).1 h
  have hinv : (fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂))⁻¹ =
      fromBlocks (sylvesterSol Y₁ X₁)⁻¹ 0 0 (sylvesterSol Y₂ X₂)⁻¹ := by
    have hu₁ : IsUnit (sylvesterSol Y₁ X₁) :=
      (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h₁.det_sylvesterSol_ne_zero)
    have hu₂ : IsUnit (sylvesterSol Y₂ X₂) :=
      (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h₂.det_sylvesterSol_ne_zero)
    simpa using inv_fromBlocks_zero₂₁_of_isUnit_iff
      (sylvesterSol Y₁ X₁) 0 (sylvesterSol Y₂ X₂) (iff_of_true hu₁ hu₂)
  refine Prod.ext ?_ ?_ <;> (ext (i | i) (j | j) <;>
    simp [factorSwap, sylvesterSol_fromBlocks h.sylvesterDet_ne_zero, hinv])
end Blocks

section Diagonal

/-- The Sylvester determinant of a diagonal pair is the product of all cross differences
of diagonal entries. -/
theorem sylvesterDet_diagonal (b a : n → K) :
    sylvesterDet (diagonal b) (diagonal a) = ∏ p : n × n, (b p.1 - a p.2) := by
  have hmat : sylvesterOpMatrix (diagonal b) (diagonal a) =
      diagonal fun p : n × n ↦ b p.1 - a p.2 := by
    simp [sylvesterOpMatrix, diagonal_transpose, ← diagonal_one, diagonal_kronecker_diagonal,
      ← diagonal_sub]
  rw [sylvesterDet, hmat, det_diagonal]

/-- The diagonal Sylvester determinant is nonzero exactly for disjoint spectra. -/
theorem sylvesterDet_diagonal_ne_zero_iff {a b : n → K} :
    sylvesterDet (diagonal b) (diagonal a) ≠ 0 ↔ ∀ i j, a i ≠ b j := by
  rw [sylvesterDet_diagonal, Finset.prod_ne_zero_iff]
  exact ⟨fun h i j ↦ (sub_ne_zero.mp (h (j, i) (Finset.mem_univ _))).symm,
    fun h p _ ↦ sub_ne_zero.mpr (h p.2 p.1).symm⟩

/-- For a diagonal pair with disjoint spectra, the Sylvester solution has diagonal entries
given by the reciprocals of the differences at matching indices. -/
theorem sylvesterSol_diagonal {b a : n → K} (h : ∀ i j, a i ≠ b j) :
    sylvesterSol (diagonal b) (diagonal a) = diagonal fun i ↦ (b i - a i)⁻¹ := by
  have hdet := sylvesterDet_diagonal_ne_zero_iff.mpr h
  refine (sylvesterSol_eq_of_mul_sub_mul_eq hdet ?_).symm
  ext i j; by_cases hij : i = j
  · subst hij; have hne := sub_ne_zero.2 (h i i).symm; simp; field_simp [hne]
  · simp [hij, diagonal_apply_ne]

/-- Diagonal matrices with disjoint spectra lie in the two-factor swap domain. -/
theorem canSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    CanSwap (diagonal a) (diagonal b) := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterDet_diagonal_ne_zero_iff,
    sylvesterSol_diagonal h, det_diagonal]
  exact ⟨h, Finset.prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (sub_ne_zero.2 (h i i).symm)⟩

/-- On diagonal matrices with disjoint eigenvalue spectra (`∀ i j, a i ≠ b j`), `factorSwap`
simply exchanges the two diagonal factors. -/
theorem factorSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    factorSwap (diagonal a) (diagonal b) = (diagonal b, diagonal a) := by
  have hinv : (diagonal fun i ↦ (b i - a i)⁻¹)⁻¹ = diagonal fun i ↦ b i - a i := by
    rw [inv_diagonal_of_ne_zero fun i ↦ inv_ne_zero (sub_ne_zero.2 (h i i).symm)]
    ext i; simp [Pi.inv_def]
  refine Prod.ext ?_ ?_ <;> (ext i j; by_cases hij : i = j <;>
    simp [factorSwap, sylvesterSol_diagonal h, hinv, hij, diagonal_apply_ne])

end Diagonal
end Field
end Matrix
