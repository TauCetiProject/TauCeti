/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Basic
import TauCeti.Algebra.Group.Units.Basic

/-!
# Laurent intertwiners of constant q-difference systems

A finitely supported Laurent matrix family is horizontal when its degreewise coefficients
intertwine the constant matrices after twisting by the corresponding power of q.
Horizontal families compose and are preserved by Kronecker products and reindexing.
-/

public noncomputable section

open scoped Kronecker

namespace TauCeti

section Membership

variable {K m n : Type*} [CommSemiring K] [Fintype m] [Fintype n]

/-- The submodule of finitely supported coefficients that intertwine the constant systems
`A` and `B` in each degree. -/
def horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K) :
    Submodule K (ℤ →₀ Matrix m n K) where
  carrier := {F | ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A) = B * F k}
  zero_mem' := by simp
  add_mem' {F G} hF hG k := by
    simp only [add_apply, Matrix.add_mul, Matrix.mul_add, smul_add, hF k, hG k]
  smul_mem' c F hF k := by
    simp only [smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm (((q ^ k : Kˣ) : K)) c, hF k]

/-- Membership in the Laurent submodule is the intertwining equation in every degree. -/
@[simp] theorem mem_horizontalLaurentSubmodule (q : Kˣ) (A : Matrix n n K) (B : Matrix m m K)
    (F : ℤ →₀ Matrix m n K) :
    F ∈ horizontalLaurentSubmodule q A B ↔
      ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A) = B * F k := (Iff.rfl)

end Membership

section Closure

variable {K a b c a' b' : Type*} [CommSemiring K]

/-- Laurent matrix multiplication composes horizontal families. -/
theorem laurentMatrixMul_mem_horizontalLaurentSubmodule [Fintype a] [Fintype b] [Fintype c]
    {q : Kˣ} {A : Matrix a a K} {B : Matrix b b K} {C : Matrix c c K}
    {F : ℤ →₀ Matrix b a K} {G : ℤ →₀ Matrix c b K}
    (hF : F ∈ horizontalLaurentSubmodule q A B) (hG : G ∈ horizontalLaurentSubmodule q B C) :
    G.laurentMatrixMul F ∈ horizontalLaurentSubmodule q A C := by
  rw [mem_horizontalLaurentSubmodule] at hF hG ⊢
  intro k
  simp only [Finsupp.laurentMatrixMul_apply, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ((q ^ k : Kˣ) : K) • (G i * F (k - i) * A)
      = ((q ^ i : Kˣ) : K) • (G i * (((q ^ (k - i) : Kˣ) : K) • (F (k - i) * A))) := by
        rw [Units.val_zpow_eq_val_zpow_mul_val_zpow_sub q k i, mul_smul, Matrix.mul_smul,
          Matrix.mul_assoc]
    _ = ((q ^ i : Kˣ) : K) • (G i * B * F (k - i)) := by rw [hF, Matrix.mul_assoc]
    _ = C * (G i * F (k - i)) := by rw [← Matrix.smul_mul, hG, Matrix.mul_assoc]

/-- The Laurent Kronecker product intertwines the Kronecker products of the constant matrices. -/
theorem laurentKronecker_mem_horizontalLaurentSubmodule
    [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    {q : Kˣ} {A : Matrix a a K} {B : Matrix b b K} {A' : Matrix a' a' K} {B' : Matrix b' b' K}
    {F : ℤ →₀ Matrix b a K} {G : ℤ →₀ Matrix b' a' K}
    (hF : F ∈ horizontalLaurentSubmodule q A B) (hG : G ∈ horizontalLaurentSubmodule q A' B') :
    F.laurentKronecker G ∈ horizontalLaurentSubmodule q (A ⊗ₖ A') (B ⊗ₖ B') := by
  rw [mem_horizontalLaurentSubmodule] at hF hG ⊢
  intro k
  simp only [Finsupp.laurentKronecker_apply, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ((q ^ k : Kˣ) : K) • ((F i ⊗ₖ G (k - i)) * (A ⊗ₖ A')) =
        (((q ^ i : Kˣ) : K) • (F i * A)) ⊗ₖ
          (((q ^ (k - i) : Kˣ) : K) • (G (k - i) * A')) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.smul_kronecker, Matrix.kronecker_smul,
        smul_smul, ← Units.val_zpow_eq_val_zpow_mul_val_zpow_sub q k i]
    _ = (B ⊗ₖ B') * (F i ⊗ₖ G (k - i)) := by
      rw [hF, hG, Matrix.mul_kronecker_mul]

/-- Reindexing the coefficients and the constant matrices together preserves horizontality. -/
theorem mapRange_reindex_mem_horizontalLaurentSubmodule
    [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    (e : a ≃ a') (e' : b ≃ b')
    {q : Kˣ} {A : Matrix a a K} {B : Matrix b b K} {F : ℤ →₀ Matrix b a K}
    (hF : F ∈ horizontalLaurentSubmodule q A B) :
    F.mapRange (Matrix.reindex e' e) (by rfl) ∈
      horizontalLaurentSubmodule q (Matrix.reindex e e A) (Matrix.reindex e' e' B) := by
  rw [mem_horizontalLaurentSubmodule] at hF ⊢
  intro k
  simp only [Finsupp.mapRange_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  ext i j
  exact congrFun (congrFun (hF k) (e'.symm i)) (e.symm j)

end Closure

end TauCeti
