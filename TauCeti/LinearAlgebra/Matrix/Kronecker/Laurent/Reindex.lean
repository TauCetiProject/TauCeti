/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Fin
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reindexing finite Laurent matrix products

The product equivalence flattens pairs of matrix indices. These lemmas describe
how flattening interacts with convolution, permutation matrices, and Kronecker products.
-/

public noncomputable section

open scoped Kronecker
open Equiv TauCeti

namespace Finsupp

open Matrix

variable {K : Type*}

/-- Flatten the row and column pairs of each coefficient. -/
def laurentFlatten [Zero K] {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    ℤ →₀ Matrix (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) K :=
  F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl)

theorem laurentFlatten_eq_mapRange [Zero K] {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    F.laurentFlatten = F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by rfl) := (rfl)

/-- The coefficient of a flattened family is the corresponding reindexed coefficient. -/
@[simp] theorem laurentFlatten_apply [Zero K] {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) (k : ℤ) :
    F.laurentFlatten k = Matrix.reindex finProdFinEquiv finProdFinEquiv (F k) := by
  rw [laurentFlatten_eq_mapRange, mapRange_apply]

/-- Flattening preserves zero. -/
@[simp] theorem laurentFlatten_zero [Zero K] {m₁ m₂ n₁ n₂ : ℕ} :
    (0 : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K).laurentFlatten = 0 :=
  mapRange_zero

/-- Flattening a singleton family reindexes its only potentially nonzero coefficient. -/
@[simp] theorem laurentFlatten_single [Zero K] {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    (Finsupp.single k A).laurentFlatten =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv A) := by
  rw [laurentFlatten_eq_mapRange, Finsupp.mapRange_single]

/-- Flattening preserves addition. -/
@[simp] theorem laurentFlatten_add [AddZeroClass K] {m₁ m₂ n₁ n₂ : ℕ}
    (F G : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    (F + G).laurentFlatten = F.laurentFlatten + G.laurentFlatten :=
  mapRange_add (f := Matrix.reindex finProdFinEquiv finProdFinEquiv) (fun _ _ ↦ rfl) F G

/-- Flattening commutes with scalar multiplication. -/
@[simp] theorem laurentFlatten_smul {S : Type*} [Monoid S] [AddMonoid K] [DistribMulAction S K]
    {m₁ m₂ n₁ n₂ : ℕ} (c : S) (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    (c • F).laurentFlatten = c • F.laurentFlatten :=
  mapRange_smul c F (fun _ ↦ rfl)

/-- Flattened Laurent Kronecker products satisfy the mixed-product identity. -/
theorem laurentFlatten_laurentMatrixMul_laurentKronecker_laurentMatrixMul [CommSemiring K]
    {m₁ m₂ n₁ n₂ l₁ l₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin l₁) (Fin n₁) K)
    (G₁ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) (G₂ : ℤ →₀ Matrix (Fin l₂) (Fin n₂) K) :
    ((F₂.laurentMatrixMul F₁).laurentKronecker (G₂.laurentMatrixMul G₁)).laurentFlatten =
      (F₂.laurentKronecker G₂).laurentFlatten.laurentMatrixMul
        (F₁.laurentKronecker G₁).laurentFlatten := by
  simp only [laurentFlatten_eq_mapRange]
  rw [← mapRange_reindex_laurentMatrixMul, laurentMatrixMul_laurentKronecker_laurentMatrixMul]

theorem laurentFlatten_single_laurentKronecker_single_zero [NonUnitalNonAssocSemiring K]
    {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin m₁) (Fin n₁) K) (B : Matrix (Fin m₂) (Fin n₂) K) :
    ((Finsupp.single k A).laurentKronecker (Finsupp.single 0 B)).laurentFlatten =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  rw [Finsupp.laurentKronecker_single_single, add_zero, laurentFlatten_single]

private theorem reindex_conv [AddCommMonoid K] {M N m n p q : Type*}
    [AddCommMonoid M] [AddCommMonoid N] (e : m ≃ p) (e' : n ≃ q)
    (f : M →+ N →+ Matrix m n K) (F : ℤ →₀ M) (G : ℤ →₀ N) :
    (laurentConv f F G).mapRange (Matrix.reindex e e') (by rfl) =
      laurentConv ((AddMonoidHom.compHom
        (Matrix.reindexAddEquiv K e e').toAddMonoidHom).comp f) F G :=
  mapRange_laurentConv (Matrix.reindexAddEquiv K e e').toAddMonoidHom f F G

theorem mapRange_reindex_laurentFlatten_laurentKronecker_assoc [NonUnitalSemiring K]
    {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K)
    (F₃ : ℤ →₀ Matrix (Fin n₃) (Fin m₃) K) :
    (laurentFlatten ((laurentFlatten (F₁.laurentKronecker F₂)).laurentKronecker F₃)).mapRange
      (Matrix.reindex (finCongr (Nat.mul_assoc n₁ n₂ n₃)) (finCongr (Nat.mul_assoc m₁ m₂ m₃)))
        (by rfl) =
      laurentFlatten (F₁.laurentKronecker (laurentFlatten (F₂.laurentKronecker F₃))) := by
  simp only [laurentFlatten_eq_mapRange, laurentKronecker_eq_laurentConv, reindex_conv]
  refine laurentConv_assoc _ _ _ _ ?_ F₁ F₂ F₃
  intro a b c
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, kroneckerAddMonoidHom_apply]
  exact (Matrix.reindex_finProdFinEquiv_kronecker_assoc a b c).symm

theorem mapRange_reindex_laurentFlatten_single_one_laurentKronecker [NonAssocSemiring K]
    {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (laurentFlatten ((Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)).laurentKronecker F)).mapRange
      (Matrix.reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul m)))
        (by rfl) = F := by
  simp only [laurentFlatten_eq_mapRange, laurentKronecker_eq_laurentConv, reindex_conv]
  refine single_zero_laurentConv _ 1 ?_ F
  intro M
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, kroneckerAddMonoidHom_apply]
  exact Matrix.reindex_finProdFinEquiv_one_kronecker M

theorem mapRange_reindex_laurentFlatten_laurentKronecker_single_one [NonAssocSemiring K]
    {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (laurentFlatten (F.laurentKronecker (Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)))).mapRange
      (Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one m)))
        (by rfl) = F := by
  simp only [laurentFlatten_eq_mapRange, laurentKronecker_eq_laurentConv, reindex_conv]
  refine laurentConv_single_zero_right _ 1 ?_ F
  intro M
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, kroneckerAddMonoidHom_apply]
  exact Matrix.reindex_finProdFinEquiv_kronecker_one M

theorem mapRange_reindex_laurentFlatten_laurentKronecker_comm [NonUnitalNonAssocCommSemiring K]
    {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (G : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) :
    (laurentFlatten (F.laurentKronecker G)).mapRange
      (Matrix.reindex finMulCommEquiv finMulCommEquiv) (by rfl) =
      laurentFlatten (G.laurentKronecker F) := by
  simp only [laurentFlatten_eq_mapRange, laurentKronecker_eq_laurentConv, reindex_conv]
  rw [← laurentConv_flip _ G F]
  congr 1
  ext A B : 2
  simp only [AddMonoidHom.flip_apply, AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply,
    kroneckerAddMonoidHom_apply]
  exact Matrix.reindex_finProdFinEquiv_kronecker_comm A B

theorem laurentFlatten_laurentReindexMatrix_laurentKronecker_laurentReindexMatrix
    [NonAssocSemiring K] {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    ((laurentReindexMatrix (K := K) e₁).laurentKronecker (laurentReindexMatrix e₂)).laurentFlatten =
      laurentReindexMatrix (finProdFinCongr e₁ e₂) := by
  rw [laurentReindexMatrix_eq_single, laurentReindexMatrix_eq_single,
    laurentReindexMatrix_eq_single,
    laurentFlatten_single_laurentKronecker_single_zero,
    Matrix.reindex_finProdFinEquiv_toMatrix_toPEquiv_kronecker]

theorem laurentFlatten_single_one_laurentKronecker_single_one [NonAssocSemiring K] (m n : ℕ) :
    laurentFlatten ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) K)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) K))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [laurentFlatten_single_laurentKronecker_single_zero, Matrix.one_kronecker_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem laurentFlatten_single_one_laurentKronecker_laurentReindexMatrix [NonAssocSemiring K]
    (a : ℕ) {b c : ℕ} (e : Fin b ≃ Fin c) :
    ((single 0 (1 : Matrix (Fin a) (Fin a) K)).laurentKronecker
      (laurentReindexMatrix e)).laurentFlatten =
      laurentReindexMatrix (finProdFinCongr (Equiv.refl (Fin a)) e) := by
  simpa only [laurentReindexMatrix_refl] using
    laurentFlatten_laurentReindexMatrix_laurentKronecker_laurentReindexMatrix
      (K := K) (Equiv.refl (Fin a)) e

theorem laurentFlatten_laurentReindexMatrix_laurentKronecker_single_one [NonAssocSemiring K]
    {a b : ℕ} (e : Fin a ≃ Fin b) (c : ℕ) :
    ((laurentReindexMatrix e).laurentKronecker
      (single 0 (1 : Matrix (Fin c) (Fin c) K))).laurentFlatten =
      laurentReindexMatrix (finProdFinCongr e (Equiv.refl (Fin c))) := by
  simpa only [laurentReindexMatrix_refl] using
    laurentFlatten_laurentReindexMatrix_laurentKronecker_laurentReindexMatrix
      (K := K) e (Equiv.refl (Fin c))

/-- Replace the outer factors of a Laurent matrix product with a fixed permutation factor. -/
theorem comp_perm_congr [NonAssocSemiring K] {a b c d : ℕ}
    {F F' : ℤ →₀ Matrix (Fin d) (Fin c) K} {G G' : ℤ →₀ Matrix (Fin b) (Fin a) K}
    (e : Fin b ≃ Fin c) (hF : F = F') (hG : G = G') :
    (F.laurentMatrixMul (laurentReindexMatrix e)).laurentMatrixMul G =
      (F'.laurentMatrixMul (laurentReindexMatrix e)).laurentMatrixMul G' := by
  rw [hF, hG]

/-- The Laurent matrices of the flattening permutations satisfy the triangle identity. -/
theorem laurentReindexMatrix_triangle [NonAssocSemiring K] (a b : ℕ) :
    (laurentReindexMatrix (K := K)
      (finProdFinCongr (Equiv.refl (Fin a)) (finCongr (Nat.one_mul b)))).laurentMatrixMul
      (laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc a 1 b))) =
      laurentReindexMatrix (finProdFinCongr (finCongr (Nat.mul_one a)) (Equiv.refl (Fin b))) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_triangle a b)

/-- The Laurent matrices of the flattening permutations satisfy the pentagon identity. -/
theorem laurentReindexMatrix_pentagon [NonAssocSemiring K] (w x y z : ℕ) :
    let a1 : Fin (w * x * y * z) ≃ Fin (w * (x * y) * z) :=
      finProdFinCongr (finCongr (Nat.mul_assoc w x y)) (Equiv.refl (Fin z))
    let a2 : Fin (w * (x * y) * z) ≃ Fin (w * (x * y * z)) :=
      finCongr (Nat.mul_assoc w (x * y) z)
    let a3 : Fin (w * (x * y * z)) ≃ Fin (w * (x * (y * z))) :=
      finProdFinCongr (Equiv.refl (Fin w)) (finCongr (Nat.mul_assoc x y z))
    ((laurentReindexMatrix (K := K) a3).laurentMatrixMul
      (laurentReindexMatrix a2)).laurentMatrixMul (laurentReindexMatrix a1) =
      (laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc w x (y * z)))).laurentMatrixMul
        (laurentReindexMatrix (finCongr (Nat.mul_assoc (w * x) y z))) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_pentagon w x y z)

/-- The Laurent matrices of the flattening permutations satisfy the forward hexagon identity. -/
theorem laurentReindexMatrix_hexagon_forward [NonAssocSemiring K] (x y z : ℕ) :
    let b1 : Fin (x * y * z) ≃ Fin (y * x * z) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * y) ≃ Fin (y * x)) (Equiv.refl (Fin z))
    let b2 : Fin (y * (x * z)) ≃ Fin (y * (z * x)) :=
      finProdFinCongr (Equiv.refl (Fin y)) (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x))
    ((laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc y z x))).laurentMatrixMul
        (laurentReindexMatrix
          (finMulCommEquiv : Fin (x * (y * z)) ≃ Fin (y * z * x)))).laurentMatrixMul
      (laurentReindexMatrix (finCongr (Nat.mul_assoc x y z))) =
      ((laurentReindexMatrix (K := K) b2).laurentMatrixMul
          (laurentReindexMatrix (finCongr (Nat.mul_assoc y x z)))).laurentMatrixMul
        (laurentReindexMatrix b1) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_hexagon_forward x y z)

/-- The Laurent matrices of the flattening permutations satisfy the reverse hexagon identity. -/
theorem laurentReindexMatrix_hexagon_reverse [NonAssocSemiring K] (x y z : ℕ) :
    let c1 : Fin (x * (y * z)) ≃ Fin (x * (z * y)) :=
      finProdFinCongr (Equiv.refl (Fin x)) (finMulCommEquiv : Fin (y * z) ≃ Fin (z * y))
    let c2 : Fin (x * z * y) ≃ Fin (z * x * y) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x)) (Equiv.refl (Fin y))
    ((laurentReindexMatrix (K := K) (finCongr (Nat.mul_assoc z x y)).symm).laurentMatrixMul
        (laurentReindexMatrix
          (finMulCommEquiv : Fin (x * y * z) ≃ Fin (z * (x * y))))).laurentMatrixMul
      (laurentReindexMatrix (finCongr (Nat.mul_assoc x y z)).symm) =
      ((laurentReindexMatrix (K := K) c2).laurentMatrixMul
          (laurentReindexMatrix (finCongr (Nat.mul_assoc x z y)).symm)).laurentMatrixMul
        (laurentReindexMatrix c1) := by
  simpa only [laurentReindexMatrix_laurentMatrixMul_laurentReindexMatrix] using
    congrArg (laurentReindexMatrix (K := K)) (finProdFinCongr_hexagon_reverse x y z)

end Finsupp
