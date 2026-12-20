/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Fin
import TauCeti.Logic.Equiv.Fin.Basic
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

/-- Reindexing each coefficient commutes with Laurent matrix multiplication when the two
factors use the same equivalence on their shared index. -/
theorem mapRange_reindex_laurentMatrixMul [NonUnitalNonAssocSemiring K]
    {l m n l' m' n' : Type*} [Fintype m] [Fintype m']
    (e₁ : l ≃ l') (e₂ : m ≃ m') (e₃ : n ≃ n')
    (F : ℤ →₀ Matrix l m K) (G : ℤ →₀ Matrix m n K) :
    (F.laurentMatrixMul G).mapRange (Matrix.reindex e₁ e₃) (by rfl) =
      (F.mapRange (Matrix.reindex e₁ e₂) (by rfl)).laurentMatrixMul
        (G.mapRange (Matrix.reindex e₂ e₃) (by rfl)) := by
  ext k i j
  simp only [mapRange_apply, laurentMatrixMul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, support_mapRange_of_injective _ _ (Matrix.reindex e₁ e₂).injective,
    Matrix.submatrix_mul_equiv]

/-- Flattened Laurent Kronecker products satisfy the mixed-product identity. -/
theorem laurentFlatten_laurentMatrixMul_laurentKronecker_laurentMatrixMul [CommSemiring K]
    {m₁ m₂ n₁ n₂ l₁ l₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin l₁) (Fin n₁) K)
    (G₁ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) (G₂ : ℤ →₀ Matrix (Fin l₂) (Fin n₂) K) :
    (F₂.laurentKronecker G₂).laurentFlatten.laurentMatrixMul
      (F₁.laurentKronecker G₁).laurentFlatten =
      ((F₂.laurentMatrixMul F₁).laurentKronecker (G₂.laurentMatrixMul G₁)).laurentFlatten := by
  simp only [laurentFlatten_eq_mapRange]
  rw [← mapRange_reindex_laurentMatrixMul, laurentMatrixMul_laurentKronecker_laurentMatrixMul]

theorem laurentFlatten_single_laurentKronecker_single_zero [NonUnitalNonAssocSemiring K]
    {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin m₁) (Fin n₁) K) (B : Matrix (Fin m₂) (Fin n₂) K) :
    ((Finsupp.single k A).laurentKronecker (Finsupp.single 0 B)).laurentFlatten =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  rw [laurentFlatten_eq_mapRange, Finsupp.laurentKronecker_single_single, add_zero,
    Finsupp.mapRange_single]

private theorem compHom_apply {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid P] (g : N →+ P) (f : M →+ N) (x : M) :
    AddMonoidHom.compHom g f x = g (f x) := rfl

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
  simp only [AddMonoidHom.comp_apply, compHom_apply, kroneckerAddMonoidHom_apply]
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
  simp only [AddMonoidHom.comp_apply, compHom_apply, kroneckerAddMonoidHom_apply]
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
  simp only [AddMonoidHom.comp_apply, compHom_apply, kroneckerAddMonoidHom_apply]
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
  simp only [AddMonoidHom.flip_apply, AddMonoidHom.comp_apply, compHom_apply,
    kroneckerAddMonoidHom_apply]
  exact Matrix.reindex_finProdFinEquiv_kronecker_comm A B

theorem laurentFlatten_laurentPEquivMatrix_laurentKronecker [NonAssocSemiring K] {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    ((laurentPEquivMatrix (K := K) e₁).laurentKronecker (laurentPEquivMatrix e₂)).laurentFlatten =
      laurentPEquivMatrix (finProdFinCongr e₁ e₂) := by
  rw [laurentPEquivMatrix_eq_single, laurentPEquivMatrix_eq_single,
    laurentPEquivMatrix_eq_single,
    laurentFlatten_single_laurentKronecker_single_zero,
    Matrix.reindex_finProdFinEquiv_toPEquiv_toMatrix_kronecker]

theorem laurentFlatten_single_one_laurentKronecker_single_one [NonAssocSemiring K] (m n : ℕ) :
    laurentFlatten ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) K)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) K))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [laurentFlatten_single_laurentKronecker_single_zero, Matrix.one_kronecker_one,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem whiskerLeft_perm [NonAssocSemiring K] (a : ℕ) {b c : ℕ} (e : Fin b ≃ Fin c) :
    ((single 0 (1 : Matrix (Fin a) (Fin a) K)).laurentKronecker
      (laurentPEquivMatrix e)).laurentFlatten =
      laurentPEquivMatrix (finProdFinCongr (Equiv.refl (Fin a)) e) := by
  simpa only [laurentPEquivMatrix_refl] using
    laurentFlatten_laurentPEquivMatrix_laurentKronecker (K := K) (Equiv.refl (Fin a)) e

theorem whiskerRight_perm [NonAssocSemiring K] {a b : ℕ} (e : Fin a ≃ Fin b) (c : ℕ) :
    ((laurentPEquivMatrix e).laurentKronecker
      (single 0 (1 : Matrix (Fin c) (Fin c) K))).laurentFlatten =
      laurentPEquivMatrix (finProdFinCongr e (Equiv.refl (Fin c))) := by
  simpa only [laurentPEquivMatrix_refl] using
    laurentFlatten_laurentPEquivMatrix_laurentKronecker (K := K) e (Equiv.refl (Fin c))

end Finsupp

namespace TauCeti

open Finsupp

variable {K : Type*} [NonAssocSemiring K]

theorem laurentPEquivMatrix_triangle (a b : ℕ) :
    (laurentPEquivMatrix (K := K)
      (finProdFinCongr (Equiv.refl (Fin a)) (finCongr (Nat.one_mul b)))).laurentMatrixMul
      (laurentPEquivMatrix (K := K) (finCongr (Nat.mul_assoc a 1 b))) =
      laurentPEquivMatrix (finProdFinCongr (finCongr (Nat.mul_one a)) (Equiv.refl (Fin b))) := by
  rw [laurentPEquivMatrix_laurentMatrixMul_laurentPEquivMatrix]
  refine congrArg laurentPEquivMatrix (Equiv.ext fun x ↦ ?_)
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨p', u⟩, rfl⟩ := finProdFinEquiv.surjective p
  fin_cases u
  have h1 : Fin.cast (Nat.one_mul b) (finProdFinEquiv ((0 : Fin 1), q)) = q := by
    ext; simp [finProdFinEquiv_apply_val]
  have h2 : Fin.cast (Nat.mul_one a) (finProdFinEquiv (p', (0 : Fin 1))) = p' := by
    ext; simp [finProdFinEquiv_apply_val]
  simp [Equiv.trans_apply, finCongr_apply, Fin.cast_mul_assoc_finProdFinEquiv,
    h1, h2]

theorem laurentPEquivMatrix_pentagon (w x y z : ℕ) :
    let a1 : Fin (w * x * y * z) ≃ Fin (w * (x * y) * z) :=
      finProdFinCongr (finCongr (Nat.mul_assoc w x y)) (Equiv.refl (Fin z))
    let a2 : Fin (w * (x * y) * z) ≃ Fin (w * (x * y * z)) :=
      finCongr (Nat.mul_assoc w (x * y) z)
    let a3 : Fin (w * (x * y * z)) ≃ Fin (w * (x * (y * z))) :=
      finProdFinCongr (Equiv.refl (Fin w)) (finCongr (Nat.mul_assoc x y z))
    ((laurentPEquivMatrix (K := K) a3).laurentMatrixMul
      (laurentPEquivMatrix a2)).laurentMatrixMul (laurentPEquivMatrix a1) =
      (laurentPEquivMatrix (K := K) (finCongr (Nat.mul_assoc w x (y * z)))).laurentMatrixMul
        (laurentPEquivMatrix (finCongr (Nat.mul_assoc (w * x) y z))) := by
  intro a1 a2 a3
  simp only [laurentPEquivMatrix_laurentMatrixMul_laurentPEquivMatrix]
  refine congrArg laurentPEquivMatrix (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨wxy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨wx, y'⟩, rfl⟩ := finProdFinEquiv.surjective wxy
  obtain ⟨⟨w', x'⟩, rfl⟩ := finProdFinEquiv.surjective wx
  simp [a1, a2, a3, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_finProdFinEquiv]

theorem laurentPEquivMatrix_hexagon_forward (x y z : ℕ) :
    let b1 : Fin (x * y * z) ≃ Fin (y * x * z) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * y) ≃ Fin (y * x)) (Equiv.refl (Fin z))
    let b2 : Fin (y * (x * z)) ≃ Fin (y * (z * x)) :=
      finProdFinCongr (Equiv.refl (Fin y)) (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x))
    ((laurentPEquivMatrix (K := K) (finCongr (Nat.mul_assoc y z x))).laurentMatrixMul
        (laurentPEquivMatrix
          (finMulCommEquiv : Fin (x * (y * z)) ≃ Fin (y * z * x)))).laurentMatrixMul
      (laurentPEquivMatrix (finCongr (Nat.mul_assoc x y z))) =
      ((laurentPEquivMatrix (K := K) b2).laurentMatrixMul
          (laurentPEquivMatrix (finCongr (Nat.mul_assoc y x z)))).laurentMatrixMul
        (laurentPEquivMatrix b1) := by
  intro b1 b2
  simp only [laurentPEquivMatrix_laurentMatrixMul_laurentPEquivMatrix]
  refine congrArg laurentPEquivMatrix (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨xy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨x', y'⟩, rfl⟩ := finProdFinEquiv.surjective xy
  simp [b1, b2, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_finProdFinEquiv, Fin.finMulCommEquiv_finProdFinEquiv]

theorem laurentPEquivMatrix_hexagon_reverse (x y z : ℕ) :
    let c1 : Fin (x * (y * z)) ≃ Fin (x * (z * y)) :=
      finProdFinCongr (Equiv.refl (Fin x)) (finMulCommEquiv : Fin (y * z) ≃ Fin (z * y))
    let c2 : Fin (x * z * y) ≃ Fin (z * x * y) :=
      finProdFinCongr (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x)) (Equiv.refl (Fin y))
    ((laurentPEquivMatrix (K := K) (finCongr (Nat.mul_assoc z x y)).symm).laurentMatrixMul
        (laurentPEquivMatrix
          (finMulCommEquiv : Fin (x * y * z) ≃ Fin (z * (x * y))))).laurentMatrixMul
      (laurentPEquivMatrix (finCongr (Nat.mul_assoc x y z)).symm) =
      ((laurentPEquivMatrix (K := K) c2).laurentMatrixMul
          (laurentPEquivMatrix (finCongr (Nat.mul_assoc x z y)).symm)).laurentMatrixMul
        (laurentPEquivMatrix c1) := by
  intro c1 c2
  simp only [laurentPEquivMatrix_laurentMatrixMul_laurentPEquivMatrix]
  refine congrArg laurentPEquivMatrix (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨x', yz⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨y', z'⟩, rfl⟩ := finProdFinEquiv.surjective yz
  simp [c1, c2, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_symm_finProdFinEquiv, Fin.finMulCommEquiv_finProdFinEquiv]

end TauCeti
