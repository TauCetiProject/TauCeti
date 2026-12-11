/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Explicit Sylvester solver and two-factor matrix swap

This module defines the polynomial determinant `Matrix.sylvesterDet` and adjugate solution
`Matrix.sylvesterAdj` of `Y * Λ - Λ * X = Δ • 1`, and the two-factor swap `Matrix.factorSwap`:
`(z I - X) (z I - Y) = (z I - (X + Λ⁻¹)) (z I - (Y - Λ⁻¹))`. On the Zariski-open locus
`Matrix.CanSwap X Y` (`sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0`), `factorSwap` is
involutive, preserves products and characteristic polynomials, and commutes with conjugation,
block-diagonal matrices, and diagonal matrices.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial

namespace Matrix

section CommRing
variable {R n : Type*} [CommRing R] [DecidableEq n]

/-- The matrix of `A ↦ Y * A - A * X` on `n × n` matrices, indexed by `n × n`. -/
def sylvesterMatrix (Y X : Matrix n n R) : Matrix (n × n) (n × n) R :=
  of fun p q ↦ (if p.2 = q.2 then Y p.1 q.1 else 0) - (if p.1 = q.1 then X q.2 p.2 else 0)

@[simp] theorem sylvesterMatrix_apply (Y X : Matrix n n R) (p q : n × n) :
    sylvesterMatrix Y X p q =
      (if p.2 = q.2 then Y p.1 q.1 else 0) - (if p.1 = q.1 then X q.2 p.2 else 0) := (rfl)

@[simp] theorem sylvesterMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterMatrix Y X).map f = sylvesterMatrix (Y.map f) (X.map f) := by
  ext p q; simp [apply_ite f]

variable [Fintype n]

theorem sylvesterMatrix_mulVec (Y X A : Matrix n n R) (i j : n) :
    (sylvesterMatrix Y X).mulVec (Function.uncurry A) (i, j) = (Y * A - A * X) i j := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]; dsimp only [Function.uncurry]
  simp only [sylvesterMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm (X k j) (A i k))

/-- The determinant of the Sylvester operator `A ↦ Y * A - A * X`. -/
def sylvesterDet (Y X : Matrix n n R) : R := (sylvesterMatrix Y X).det

/-- The adjugate solution to `Y * Λ - Λ * X = sylvesterDet Y X • 1`. -/
def sylvesterAdj (Y X : Matrix n n R) : Matrix n n R :=
  of fun i j ↦ ∑ k, (sylvesterMatrix Y X).adjugate (i, j) (k, k)

@[simp] theorem map_sylvesterDet {S : Type*} [CommRing S] (f : R →+* S) (Y X : Matrix n n R) :
    f (sylvesterDet Y X) = sylvesterDet (Y.map f) (X.map f) := by
  simp only [sylvesterDet, RingHom.map_det, RingHom.mapMatrix_apply, sylvesterMatrix_map]

@[simp] theorem sylvesterAdj_map {S : Type*} [CommRing S] (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterAdj Y X).map f = sylvesterAdj (Y.map f) (X.map f) := by
  have hadj : (sylvesterMatrix Y X).adjugate.map f =
      (sylvesterMatrix (Y.map f) (X.map f)).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply,
      sylvesterMatrix_map]
  ext i j; simp [sylvesterAdj, ← hadj]

/-- `Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1`. -/
theorem mul_sylvesterAdj_sub_sylvesterAdj_mul (Y X : Matrix n n R) :
    Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1 := by
  have hadj : Function.uncurry (sylvesterAdj Y X) =
      (sylvesterMatrix Y X).adjugate *ᵥ Function.uncurry (1 : Matrix n n R) := by
    ext ⟨i, j⟩; rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Function.uncurry, sylvesterAdj, of_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext i j; rw [← sylvesterMatrix_mulVec, hadj, mulVec_mulVec, mul_adjugate, smul_mulVec,
    one_mulVec, sylvesterDet]; rfl

private def uncurryLinearEquiv (R n : Type*) [CommRing R] : Matrix n n R ≃ₗ[R] (n × n → R) where
  toFun := Function.uncurry; invFun := Function.curry
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight (Y X : Matrix n n R) :
    IsUnit (sylvesterDet Y X) ↔ IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
  let e := uncurryLinearEquiv R n
  have hcomp : toLinAlgEquiv' (sylvesterMatrix Y X) ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
    ext A ⟨i, j⟩; dsimp [e, toLinAlgEquiv'_apply]; exact sylvesterMatrix_mulVec Y X A i j
  have hbij : Function.Bijective (toLinAlgEquiv' (sylvesterMatrix Y X)) ↔
      Function.Bijective (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
    simpa [Function.Bijective.of_comp_iff, e.bijective] using
      congrArg (fun f : Matrix n n R →ₗ[R] (n × n → R) ↦ Function.Bijective f) hcomp
  have hu : IsUnit (sylvesterMatrix Y X) ↔ IsUnit (toLinAlgEquiv' (sylvesterMatrix Y X)) :=
    ⟨fun h ↦ h.map _, fun h ↦ by simpa using h.map (toLinAlgEquiv' (n := n × n) (R := R)).symm⟩
  rw [sylvesterDet, ← isUnit_iff_isUnit_det, hu, Module.End.isUnit_iff, Module.End.isUnit_iff, hbij]

theorem isUnit_sylvesterDet_of_isCoprime {X Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) : IsUnit (sylvesterDet Y X) :=
  (isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).2
    (isUnit_mulLeft_sub_mulRight_of_isCoprime h)

theorem sylvesterDet_eq_neg_one_pow_mul (X Y : Matrix n n R) :
    sylvesterDet X Y = (-1) ^ Fintype.card (n × n) * sylvesterDet Y X := by
  have hmat : sylvesterMatrix X Y =
      -((sylvesterMatrix Y X)ᵀ.submatrix (Equiv.prodComm n n) (Equiv.prodComm n n)) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [eq_comm]
  rw [sylvesterDet, hmat, det_neg, det_submatrix_equiv_self (Equiv.prodComm n n), det_transpose,
    sylvesterDet]

end CommRing

section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The rational solution `Λ = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X` to `Y * Λ - Λ * X = 1`. -/
noncomputable def sylvesterSol (Y X : Matrix n n K) : Matrix n n K :=
  (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X

theorem sylvesterSol_def (Y X : Matrix n n K) :
    sylvesterSol Y X = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X := by rfl

theorem sylvesterSol_spec {Y X : Matrix n n K} (h : sylvesterDet Y X ≠ 0) :
    Y * sylvesterSol Y X - sylvesterSol Y X * X = 1 := by
  simp only [sylvesterSol, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    mul_sylvesterAdj_sub_sylvesterAdj_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem sylvesterSol_eq_of_mul_sub_mul_eq {Y X Λ : Matrix n n K} (h : sylvesterDet Y X ≠ 0)
    (hΛ : Y * Λ - Λ * X = 1) : Λ = sylvesterSol Y X :=
  ((Module.End.isUnit_iff _).1 ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).1
    (isUnit_iff_ne_zero.2 h))).1 (by simp [hΛ, sylvesterSol_spec h])

/-- Zariski-open condition for reordering `(z I - X) (z I - Y)`: `sylvesterDet Y X ≠ 0` and
`det (sylvesterAdj Y X) ≠ 0`. -/
def CanSwap (X Y : Matrix n n K) : Prop := sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0

theorem canSwap_iff (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0 := Iff.rfl

theorem CanSwap.sylvesterDet_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet Y X ≠ 0 := h.1
theorem CanSwap.det_sylvesterAdj_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterAdj Y X).det ≠ 0 := h.2
theorem CanSwap.det_sylvesterSol_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterSol Y X).det ≠ 0 := by
  rw [sylvesterSol, det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.1)) h.2

theorem canSwap_iff_det_sylvesterSol_ne_zero (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterSol Y X).det ≠ 0 :=
  and_congr_right fun h ↦ by
    rw [sylvesterSol, det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (inv_ne_zero h))]

theorem CanSwap.inv_sylvesterSol {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterSol Y X)⁻¹ = (sylvesterDet Y X * (sylvesterAdj Y X).det⁻¹) •
      (sylvesterAdj Y X).adjugate :=
  inv_eq_left_inv (by simp [sylvesterSol, adjugate_mul, smul_smul, mul_assoc,
    inv_mul_cancel₀ h.1, inv_mul_cancel₀ h.2])

/-- The reordered pair `(X + Λ⁻¹, Y - Λ⁻¹)` for `Λ = sylvesterSol Y X`. -/
noncomputable def factorSwap (X Y : Matrix n n K) : Matrix n n K × Matrix n n K :=
  (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹)

theorem factorSwap_def (X Y : Matrix n n K) :
    factorSwap X Y = (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹) := by rfl

private noncomputable def swapUnit {X Y : Matrix n n K} (h : CanSwap X Y) : (Matrix n n K)ˣ :=
  nonsingInvUnit (sylvesterSol Y X) (isUnit_iff_ne_zero.2 h.det_sylvesterSol_ne_zero)

theorem charmatrix_mul_charmatrix_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    X.charmatrix * Y.charmatrix = (factorSwap X Y).1.charmatrix * (factorSwap X Y).2.charmatrix :=
  charmatrix_mul_charmatrix_eq_add_inv (Λ := swapUnit h) (sylvesterSol_spec h.1)
theorem charpoly_factorSwap_fst {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1.charpoly = Y.charpoly :=
  charpoly_add_inv (Λ := swapUnit h) (sylvesterSol_spec h.1)
theorem charpoly_factorSwap_snd {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2.charpoly = X.charpoly :=
  charpoly_sub_inv (Λ := swapUnit h) (sylvesterSol_spec h.1)
theorem factorSwap_fst_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1 = (sylvesterSol Y X)⁻¹ * Y * sylvesterSol Y X :=
  ((swapUnit h).inv_mul_mul_eq_add_inv (sylvesterSol_spec h.1)).symm
theorem factorSwap_snd_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2 = sylvesterSol Y X * X * (sylvesterSol Y X)⁻¹ :=
  ((swapUnit h).mul_mul_inv_eq_sub_inv (sylvesterSol_spec h.1)).symm

theorem sylvesterDet_conj_ne_zero {Y X : Matrix n n K} (P Q : (Matrix n n K)ˣ)
    (h : sylvesterDet Y X ≠ 0) :
    sylvesterDet ((P : Matrix n n K) * Y * (↑P⁻¹ : Matrix n n K))
      ((Q : Matrix n n K) * X * (↑Q⁻¹ : Matrix n n K)) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight,
    Module.End.isUnit_iff]
  have hbij := (Module.End.isUnit_iff _).1
    ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).1 (isUnit_iff_ne_zero.2 h))
  let L : Matrix n n K ≃ₗ[K] Matrix n n K :=
    { toFun := fun A ↦ (P : Matrix n n K) * A * (↑Q⁻¹ : Matrix n n K)
      invFun := fun A ↦ (↑P⁻¹ : Matrix n n K) * A * (Q : Matrix n n K)
      left_inv := fun A ↦ by simp [mul_assoc]
      right_inv := fun A ↦ by simp [mul_assoc]
      map_add' := fun A B ↦ by simp [mul_add, add_mul]
      map_smul' := fun c A ↦ by simp }
  have hsq : (LinearMap.mulLeft K ((P : Matrix n n K) * Y * (↑P⁻¹ : Matrix n n K)) -
      LinearMap.mulRight K ((Q : Matrix n n K) * X * (↑Q⁻¹ : Matrix n n K))) ∘ₗ L.toLinearMap =
      L.toLinearMap ∘ₗ (LinearMap.mulLeft K Y - LinearMap.mulRight K X) := by
    ext A i j; simp [L, mul_sub, sub_mul, mul_assoc]
  simpa [Function.Bijective.of_comp_iff, L.bijective, hbij] using
    congrArg (fun f : Matrix n n K →ₗ[K] Matrix n n K ↦ Function.Bijective f) hsq

private theorem sylvesterDet_factorSwap_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet (factorSwap X Y).2 (factorSwap X Y).1 ≠ 0 := by
  have hYX : sylvesterDet X Y ≠ 0 := by
    rw [sylvesterDet_eq_neg_one_pow_mul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h.1
  rw [factorSwap_snd_eq_conj h, factorSwap_fst_eq_conj h]
  exact sylvesterDet_conj_ne_zero (swapUnit h) (swapUnit h)⁻¹ hYX

theorem sylvesterSol_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1 = -sylvesterSol Y X :=
  (sylvesterSol_eq_of_mul_sub_mul_eq (sylvesterDet_factorSwap_ne_zero h)
    ((swapUnit h).mul_neg_sub_neg_mul_eq_one (sylvesterSol_spec h.1))).symm

theorem canSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    CanSwap (factorSwap X Y).1 (factorSwap X Y).2 := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_factorSwap h, det_neg]
  exact ⟨sylvesterDet_factorSwap_ne_zero h,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) h.det_sylvesterSol_ne_zero⟩

theorem factorSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    factorSwap (factorSwap X Y).1 (factorSwap X Y).2 = (X, Y) := by
  have hsol : (sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1)⁻¹ = -(sylvesterSol Y X)⁻¹ := by
    rw [sylvesterSol_factorSwap h]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 h.det_sylvesterSol_ne_zero)])
  rw [factorSwap, hsol]; refine Prod.ext ?_ ?_ <;> (ext i j; simp [factorSwap])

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

theorem factorSwap_conj (G : (Matrix n n K)ˣ) {X Y : Matrix n n K} (h : CanSwap X Y) :
    factorSwap ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) =
      ((G : Matrix n n K) * (factorSwap X Y).1 * (↑G⁻¹ : Matrix n n K),
       (G : Matrix n n K) * (factorSwap X Y).2 * (↑G⁻¹ : Matrix n n K)) := by
  have hinv : ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K))⁻¹ =
      (G : Matrix n n K) * (sylvesterSol Y X)⁻¹ * (↑G⁻¹ : Matrix n n K) :=
    inv_eq_left_inv (by
      calc ((G : Matrix n n K) * (sylvesterSol Y X)⁻¹ * (↑G⁻¹ : Matrix n n K)) *
            ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K))
          = (G : Matrix n n K) * ((sylvesterSol Y X)⁻¹ * sylvesterSol Y X) *
              (↑G⁻¹ : Matrix n n K) := by simp [mul_assoc]
        _ = 1 := by rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h.det_sylvesterSol_ne_zero)]; simp)
  dsimp [factorSwap]; rw [sylvesterSol_conj G h.1, hinv]
  exact Prod.ext (by simp [mul_add, add_mul, mul_assoc]) (by simp [mul_sub, sub_mul, mul_assoc])

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem sylvesterSol_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h₁ : sylvesterDet Y₁ X₁ ≠ 0) (h₂ : sylvesterDet Y₂ X₂ ≠ 0)
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    sylvesterSol (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) =
      fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂) := by
  refine (sylvesterSol_eq_of_mul_sub_mul_eq h ?_).symm
  rw [← fromBlocks_one, ← sylvesterSol_spec h₁, ← sylvesterSol_spec h₂, fromBlocks_multiply,
    fromBlocks_multiply]; ext (i | i) (j | j) <;> simp
theorem canSwap_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h₁ : CanSwap X₁ Y₁) (h₂ : CanSwap X₂ Y₂)
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    CanSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_fromBlocks h₁.1 h₂.1 h,
    det_fromBlocks_zero₂₁]
  exact ⟨h, mul_ne_zero h₁.det_sylvesterSol_ne_zero h₂.det_sylvesterSol_ne_zero⟩
theorem factorSwap_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h₁ : CanSwap X₁ Y₁) (h₂ : CanSwap X₂ Y₂)
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    factorSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) =
      (fromBlocks (factorSwap X₁ Y₁).1 0 0 (factorSwap X₂ Y₂).1,
       fromBlocks (factorSwap X₁ Y₁).2 0 0 (factorSwap X₂ Y₂).2) := by
  have hinv : (fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂))⁻¹ =
      fromBlocks (sylvesterSol Y₁ X₁)⁻¹ 0 0 (sylvesterSol Y₂ X₂)⁻¹ := inv_eq_left_inv (by
    simp [fromBlocks_multiply, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h₁.det_sylvesterSol_ne_zero),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h₂.det_sylvesterSol_ne_zero), fromBlocks_one])
  refine Prod.ext ?_ ?_ <;> (ext (i | i) (j | j) <;>
    simp [factorSwap, sylvesterSol_fromBlocks h₁.1 h₂.1 h, hinv])
end Blocks
section Diagonal
theorem sylvesterDet_diagonal (b a : n → K) :
    sylvesterDet (diagonal b) (diagonal a) = ∏ p : n × n, (b p.1 - a p.2) := by
  have hmat : sylvesterMatrix (diagonal b) (diagonal a) =
      diagonal fun p : n × n ↦ b p.1 - a p.2 := by
    ext ⟨i, j⟩ ⟨k, l⟩; by_cases hij : (i, j) = (k, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij; simp
    · rw [diagonal_apply_ne _ hij]; by_cases h1 : i = k <;> by_cases h2 : j = l <;>
        simp [h1, h2, diagonal_apply_ne, Ne.symm] at hij ⊢
  rw [sylvesterDet, hmat, det_diagonal]
theorem sylvesterSol_diagonal {b a : n → K} (h : ∀ i j, a i ≠ b j) :
    sylvesterSol (diagonal b) (diagonal a) = diagonal fun i ↦ (b i - a i)⁻¹ := by
  have hdet : sylvesterDet (diagonal b) (diagonal a) ≠ 0 := by
    rw [sylvesterDet_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun p _ ↦ sub_ne_zero.2 (h p.2 p.1).symm
  refine (sylvesterSol_eq_of_mul_sub_mul_eq hdet ?_).symm
  ext i j; by_cases hij : i = j
  · subst hij; have hne := sub_ne_zero.2 (h i i).symm; simp; field_simp [hne]
  · simp [hij, diagonal_apply_ne]
theorem canSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    CanSwap (diagonal a) (diagonal b) := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterDet_diagonal, sylvesterSol_diagonal h,
    det_diagonal]
  exact ⟨Finset.prod_ne_zero_iff.2 fun p _ ↦ sub_ne_zero.2 (h p.2 p.1).symm,
    Finset.prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (sub_ne_zero.2 (h i i).symm)⟩
theorem factorSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    factorSwap (diagonal a) (diagonal b) = (diagonal b, diagonal a) := by
  have hinv : (diagonal fun i ↦ (b i - a i)⁻¹)⁻¹ = diagonal fun i ↦ b i - a i := by
    refine inv_eq_left_inv ?_
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (sub_ne_zero.2 (h i i).symm)]
    · simp [hij, diagonal_apply_ne]
  refine Prod.ext ?_ ?_ <;> (ext i j; by_cases hij : i = j <;>
    simp [factorSwap, sylvesterSol_diagonal h, hinv, hij, diagonal_apply_ne])

end Diagonal
end Field
end Matrix
