/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Fin
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The category of constant q-difference systems with Laurent morphisms

For a commutative ring `K` and a unit `q : Kˣ`, `TauCeti.ConstantDifferenceSystem q` has
invertible finite square matrices `C ∈ GLₙ(K)` (including `n = 0`) as objects, and finitely
supported Laurent families `F : ℤ →₀ Matrix (Fin m) (Fin n) K` satisfying
`q ^ k • (F k * A) = B * F k` in every degree `k` as morphisms. Composition is Laurent matrix
convolution `Finsupp.laurentMatrixMul`.

This category is `K`-linear and carries a symmetric monoidal structure given by the flattened
Kronecker product (`Matrix.GeneralLinearGroup.kronecker` reindexed by `finProdFinEquiv`) with unit
the `1 × 1` identity matrix, and the tensor product is `K`-bilinear.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  Lemma 2.1.3.2 and §2.1.
-/

public section

noncomputable section

open CategoryTheory Matrix MonoidalCategory
open scoped Kronecker

universe u

namespace TauCeti

/-- A constant `q`-difference system `σ_q Y = C Y` of finite size over a commutative ring `K`. -/
@[ext] structure ConstantDifferenceSystem {K : Type u} [CommRing K] (q : Kˣ) where
  /-- The size of the system. -/
  size : ℕ
  /-- The invertible constant coefficient matrix. -/
  matrix : GL (Fin size) K

namespace ConstantDifferenceSystem

variable {K : Type u} [CommRing K] {q : Kˣ}

section Category

/-- The `K`-submodule of finitely supported Laurent intertwiners from `A` to `B`. -/
@[expose] def homSubmodule (A B : ConstantDifferenceSystem q) :
    Submodule K (ℤ →₀ Matrix (Fin B.size) (Fin A.size) K) where
  carrier := {F | ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A.matrix.val) = B.matrix.val * F k}
  zero_mem' := by simp
  add_mem' {F G} hF hG k := by
    simp only [add_apply, Matrix.add_mul, Matrix.mul_add, smul_add, hF k, hG k]
  smul_mem' c F hF k := by
    simp only [smul_apply, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm ((q ^ k : Kˣ) : K) c, hF k]

/-- Laurent polynomial intertwiners from `A` to `B`. -/
abbrev Hom (A B : ConstantDifferenceSystem q) :=
  {F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) K //
    ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A.matrix.val) = B.matrix.val * F k}

instance : Category (ConstantDifferenceSystem q) where
  Hom := Hom
  id A := ⟨Finsupp.single 0 1, fun k ↦ by by_cases hk : k = 0 <;> simp [hk]⟩
  comp {A B C} f g := ⟨g.val.laurentMatrixMul f.val, fun k ↦ by
    simp only [Finsupp.laurentMatrixMul_apply, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : ((q ^ k : Kˣ) : K) = ((q ^ i : Kˣ) : K) * ((q ^ (k - i) : Kˣ) : K) := by
      rw [← Units.val_mul, ← _root_.zpow_add, add_sub_cancel]
    calc ((q ^ k : Kˣ) : K) • (g.val i * f.val (k - i) * A.matrix.val)
        = ((q ^ i : Kˣ) : K) • (g.val i * (((q ^ (k - i) : Kˣ) : K) •
            (f.val (k - i) * A.matrix.val))) := by
          rw [hq, mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = ((q ^ i : Kˣ) : K) • (g.val i * B.matrix.val * f.val (k - i)) := by
          rw [f.property (k - i), Matrix.mul_assoc]
      _ = C.matrix.val * (g.val i * f.val (k - i)) := by
          rw [← Matrix.smul_mul, g.property i, Matrix.mul_assoc]⟩
  id_comp _ := Subtype.ext (Finsupp.laurentMatrixMul_single_zero_one _)
  comp_id _ := Subtype.ext (Finsupp.single_zero_one_laurentMatrixMul _)
  assoc _ _ _ := Subtype.ext (Finsupp.laurentMatrixMul_assoc _ _ _).symm

/-- Construct a morphism from a finitely supported family satisfying the intertwining law. -/
def homMk {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) K)
    (h : ∀ k : ℤ, ((q ^ k : Kˣ) : K) • (F k * A.matrix.val) = B.matrix.val * F k) : A ⟶ B :=
  ⟨F, h⟩

@[simp] theorem homMk_val {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) K) (h) :
    (homMk (A := A) (B := B) F h).val = F := (rfl)

/-- Two morphisms agree if their underlying Laurent coefficient families agree. -/
@[ext] theorem hom_ext {A B : ConstantDifferenceSystem q} {f g : A ⟶ B}
    (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (A : ConstantDifferenceSystem q) :
    (𝟙 A : A ⟶ A).val = Finsupp.single 0 1 := (rfl)

@[simp] theorem comp_val {A B C : ConstantDifferenceSystem q} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = g.val.laurentMatrixMul f.val := (rfl)

instance : Preadditive (ConstantDifferenceSystem q) where
  homGroup A B := (homSubmodule A B).addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext (Finsupp.laurentMatrixMul_add _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Finsupp.add_laurentMatrixMul _ _ _)

instance : Linear K (ConstantDifferenceSystem q) where
  homModule A B := (homSubmodule A B).module
  smul_comp _ _ _ _ _ _ := hom_ext (Finsupp.laurentMatrixMul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Finsupp.smul_laurentMatrixMul _ _ _)

@[simp] theorem zero_val {A B : ConstantDifferenceSystem q} : (0 : A ⟶ B).val = 0 := (rfl)
@[simp] theorem add_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f + g).val = f.val + g.val := (rfl)
@[simp] theorem neg_val {A B : ConstantDifferenceSystem q} (f : A ⟶ B) :
    (-f).val = -f.val := (rfl)
@[simp] theorem sub_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f - g).val = f.val - g.val := (rfl)
@[simp] theorem smul_val {A B : ConstantDifferenceSystem q} (c : K) (f : A ⟶ B) :
    (c • f).val = c • f.val := (rfl)

/-- A constant matrix intertwining `A` and `B` yields a degree-zero morphism. -/
def ofConstHom {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K)
    (hX : X * A.matrix.val = B.matrix.val * X) : A ⟶ B :=
  homMk (Finsupp.single 0 X) fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simpa using hX
    · simp [hk]

@[simp] theorem ofConstHom_val {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K) (hX) :
    (ofConstHom (A := A) (B := B) X hX).val = Finsupp.single 0 X := (rfl)

theorem ofConstHom_one (A : ConstantDifferenceSystem q) :
    ofConstHom (A := A) (B := A) 1 (by simp) = 𝟙 A := by
  ext; simp

theorem ofConstHom_comp {A B C : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) K) (hX)
    (Y : Matrix (Fin C.size) (Fin B.size) K) (hY) :
    ofConstHom X hX ≫ ofConstHom Y hY =
      ofConstHom (Y * X) (by rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hY, Matrix.mul_assoc]) :=
  by ext; simp

private theorem perm_mul_perm {m n l : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin l) :
    (1 : Matrix (Fin n) (Fin n) K).submatrix e₂.symm id *
      (1 : Matrix (Fin m) (Fin m) K).submatrix e₁.symm id =
      (1 : Matrix (Fin m) (Fin m) K).submatrix (e₁.trans e₂).symm id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]

private abbrev flatProd {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ * m₂) ≃ Fin (n₁ * n₂) :=
  finProdFinEquiv.symm.trans ((e₁.prodCongr e₂).trans finProdFinEquiv)

private theorem reindex_perm_kronecker {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id ⊗ₖ
        (1 : Matrix (Fin m₂) (Fin m₂) K).submatrix e₂.symm id) =
      (1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) K).submatrix (flatProd e₁ e₂).symm id := by
  ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, id_eq, Matrix.one_apply, flatProd, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_symm,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem perm_mul_eq_reindex_mul_perm {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (M : Matrix (Fin n₁) (Fin m₁) K) :
    (1 : Matrix (Fin n₁) (Fin n₁) K).submatrix e₂.symm id * M =
      Matrix.reindex e₂ e₁ M * (1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Matrix.reindex_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single (e₁ j) (fun x _ hx ↦ ite_eq_right fun h ↦ hx (by simp [← h])) (by simp)]
  simp

private theorem reindex_zero_eq {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ) :
    Matrix.reindex e₂ e₁ (0 : Matrix β α K) = 0 := by ext i j; rfl

private theorem single_perm_laurentMatrixMul {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin m₂) (e₂ : Fin n₁ ≃ Fin n₂) (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) :
    (Finsupp.single 0 ((1 : Matrix (Fin n₁) (Fin n₁) K).submatrix e₂.symm id)).laurentMatrixMul F =
      (F.mapRange (Matrix.reindex e₂ e₁) (reindex_zero_eq e₁ e₂)).laurentMatrixMul
        (Finsupp.single 0 ((1 : Matrix (Fin m₁) (Fin m₁) K).submatrix e₁.symm id)) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add F₁ F₂ h₁ h₂ =>
    rw [Finsupp.laurentMatrixMul_add,
      Finsupp.mapRange_add (fun _ _ ↦ by ext i j; rfl),
      Finsupp.add_laurentMatrixMul, h₁, h₂]
  | single k M =>
    rw [Finsupp.mapRange_single]
    simp [perm_mul_eq_reindex_mul_perm e₁ e₂ M]

/-- Reindexing a system along an equivalence of index sets gives an isomorphism. -/
def reindexIso {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : B.matrix = GeneralLinearGroup.reindex K e A.matrix) : A ≅ B where
  hom := ofConstHom ((1 : Matrix (Fin A.size) (Fin A.size) K).submatrix e.symm id) (by
    rw [h, show ((GeneralLinearGroup.reindex K e A.matrix : GL _ K) : Matrix _ _ K) =
      Matrix.reindex e e A.matrix.val from rfl]
    exact perm_mul_eq_reindex_mul_perm e e A.matrix.val)
  inv := ofConstHom ((1 : Matrix (Fin B.size) (Fin B.size) K).submatrix e id) (by
    rw [h, show ((GeneralLinearGroup.reindex K e A.matrix : GL _ K) : Matrix _ _ K) =
      Matrix.reindex e e A.matrix.val from rfl]
    have h1 := perm_mul_eq_reindex_mul_perm e.symm e.symm (Matrix.reindex e e A.matrix.val)
    simpa [Matrix.reindex_apply] using h1)
  hom_inv_id := by rw [ofConstHom_comp]; exact hom_ext (by simp)
  inv_hom_id := by rw [ofConstHom_comp]; exact hom_ext (by simp)

@[simp] theorem reindexIso_hom_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h) :
    (reindexIso (A := A) (B := B) e h).hom.val =
      Finsupp.single 0 ((1 : Matrix (Fin A.size) (Fin A.size) K).submatrix e.symm id) := (rfl)

@[simp] theorem reindexIso_inv_val {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h) :
    (reindexIso (A := A) (B := B) e h).inv.val =
      Finsupp.single 0 ((1 : Matrix (Fin B.size) (Fin B.size) K).submatrix e id) := (rfl)

/-- The morphism `eqToHom` is the degree-zero identity reindexed along the equality of sizes. -/
theorem eqToHom_val {A B : ConstantDifferenceSystem q} (h : A = B) :
    (eqToHom h).val = Finsupp.single 0
      ((1 : Matrix (Fin A.size) (Fin A.size) K).submatrix
        (Fin.cast (congrArg size h).symm) id) := by
  subst h; ext k i j; simp

end Category

section Monoidal

/-- The tensor product of two constant systems, using the flattened Kronecker product. -/
@[expose] def tensorObj (A B : ConstantDifferenceSystem q) : ConstantDifferenceSystem q :=
  ⟨A.size * B.size, GeneralLinearGroup.reindex K finProdFinEquiv (A.matrix.kronecker B.matrix)⟩

/-- The unit constant system of size `1`. -/
@[expose] def tensorUnit (q : Kˣ) : ConstantDifferenceSystem q := ⟨1, 1⟩

/-- The tensor product of two Laurent morphisms. -/
def tensorHom {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    tensorObj A₁ A₂ ⟶ tensorObj B₁ B₂ :=
  homMk ((f.val.laurentKronecker g.val).mapRange
    (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _)) fun k ↦ by
    have hlaw : ∀ (F : ℤ →₀ Matrix (Fin B₁.size) (Fin A₁.size) K)
        (G : ℤ →₀ Matrix (Fin B₂.size) (Fin A₂.size) K),
        (∀ i : ℤ, ((q ^ i : Kˣ) : K) • (F i * A₁.matrix.val) = B₁.matrix.val * F i) →
        (∀ j : ℤ, ((q ^ j : Kˣ) : K) • (G j * A₂.matrix.val) = B₂.matrix.val * G j) →
        ((q ^ k : Kˣ) : K) •
          ((F.laurentKronecker G).mapRange
            (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _) k *
            Matrix.reindex finProdFinEquiv finProdFinEquiv (A₁.matrix.val ⊗ₖ A₂.matrix.val)) =
          Matrix.reindex finProdFinEquiv finProdFinEquiv (B₁.matrix.val ⊗ₖ B₂.matrix.val) *
            (F.laurentKronecker G).mapRange
              (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _) k := by
      intro F G hF hG
      rw [Finsupp.mapRange_apply, Finsupp.laurentKronecker_apply, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
        Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm]
      have hkey : ((q ^ k : Kˣ) : K) •
          ((∑ i ∈ F.support, F i ⊗ₖ G (k - i)) * (A₁.matrix.val ⊗ₖ A₂.matrix.val)) =
          (B₁.matrix.val ⊗ₖ B₂.matrix.val) * (∑ i ∈ F.support, F i ⊗ₖ G (k - i)) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hq : ((q ^ k : Kˣ) : K) = ((q ^ i : Kˣ) : K) * ((q ^ (k - i) : Kˣ) : K) := by
          rw [← Units.val_mul, ← _root_.zpow_add, add_sub_cancel]
        rw [hq, mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← Matrix.kronecker_smul, ← Matrix.smul_kronecker, hF i, hG (k - i)]
      ext r c
      exact congrFun (congrFun hkey (finProdFinEquiv.symm r)) (finProdFinEquiv.symm c)
    exact hlaw f.val g.val f.property g.property

private theorem mapRange_reindex_laurentMatrixMul {m₁ m₂ n₁ n₂ l₁ l₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin l₁) (Fin n₁) K)
    (G₁ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) (G₂ : ℤ →₀ Matrix (Fin l₂) (Fin n₂) K) :
    ((F₂.laurentKronecker G₂).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
        (reindex_zero_eq _ _)).laurentMatrixMul
      ((F₁.laurentKronecker G₁).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
        (reindex_zero_eq _ _)) =
      ((F₂.laurentMatrixMul F₁).laurentKronecker (G₂.laurentMatrixMul G₁)).mapRange
        (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _) := by
  ext k i j
  have hmul := congrFun (congrFun (congrArg DFunLike.coe
    (Finsupp.laurentMatrixMul_laurentKronecker F₂ G₂ F₁ G₁)) k) (finProdFinEquiv.symm i)
  have hmul' := congrFun hmul (finProdFinEquiv.symm j)
  rw [Finsupp.laurentMatrixMul_apply,
    Finsupp.support_mapRange_of_injective _ _
      (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective]
  simp only [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← hmul', Finsupp.laurentMatrixMul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have _ := congrFun (congrFun (Matrix.submatrix_mul_equiv
    (F₂.laurentKronecker G₂ d) (F₁.laurentKronecker G₁ (k - d))
    finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm) i) j
  simp

private theorem tensorHom_comp_eq {A₁ B₁ C₁ A₂ B₂ C₂ : ConstantDifferenceSystem q}
    (f₁ : A₁ ⟶ B₁) (f₂ : B₁ ⟶ C₁) (g₁ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) :
    tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ = tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  hom_ext (mapRange_reindex_laurentMatrixMul f₁.val f₂.val g₁.val g₂.val)

private theorem mapRange_reindex_single {m₁ m₂ n₁ n₂ : ℕ} (k : ℤ)
    (A : Matrix (Fin m₁) (Fin n₁) K) (B : Matrix (Fin m₂) (Fin n₂) K) :
    ((Finsupp.single k A).laurentKronecker (Finsupp.single 0 B)).mapRange
      (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _) =
      Finsupp.single k (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)) := by
  rw [Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]

private theorem mapRange_reindex_add' {α β γ δ : Type*} (e₁ : α ≃ γ) (e₂ : β ≃ δ)
    (F G : ℤ →₀ Matrix β α K) :
    (F + G).mapRange (Matrix.reindex e₂ e₁) (reindex_zero_eq _ _) =
      F.mapRange (Matrix.reindex e₂ e₁) (reindex_zero_eq _ _) +
        G.mapRange (Matrix.reindex e₂ e₁) (reindex_zero_eq _ _) := by
  ext k i j; simp

private abbrev mapFlat {m₁ m₂ n₁ n₂ : ℕ} (F : ℤ →₀ Matrix (Fin n₁ × Fin n₂) (Fin m₁ × Fin m₂) K) :
    ℤ →₀ Matrix (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) K :=
  F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv) (reindex_zero_eq _ _)

private theorem mapRange_reindex_kronecker_assoc {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (F₂ : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K)
    (F₃ : ℤ →₀ Matrix (Fin n₃) (Fin m₃) K) :
    (mapFlat ((mapFlat (F₁.laurentKronecker F₂)).laurentKronecker F₃)).mapRange
      (Matrix.reindex (finCongr (Nat.mul_assoc n₁ n₂ n₃)) (finCongr (Nat.mul_assoc m₁ m₂ m₃)))
        (reindex_zero_eq _ _) =
      mapFlat (F₁.laurentKronecker (mapFlat (F₂.laurentKronecker F₃))) := by
  induction F₁ using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker, mapRange_reindex_add', ha, hb]
  | single _ _ =>
    induction F₂ using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        mapRange_reindex_add', ha, hb]
    | single _ _ =>
      induction F₃ using Finsupp.induction_linear with
      | zero => simp [Finsupp.mapRange_zero]
      | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add, mapRange_reindex_add', ha, hb]
      | single _ _ =>
        simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_assoc]
        exact congrArg (Finsupp.single _)
          (Matrix.reindex_finProdFinEquiv_kronecker_assoc _ _ _).symm

private theorem mapRange_reindex_single_kronecker_left {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (mapFlat ((Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)).laurentKronecker F)).mapRange
      (Matrix.reindex (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul m)))
        (reindex_zero_eq _ _) = F := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.laurentKronecker_add, mapRange_reindex_add', ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, zero_add, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_one_kronecker M)

private theorem mapRange_reindex_single_kronecker_right {m n : ℕ}
    (F : ℤ →₀ Matrix (Fin n) (Fin m) K) :
    (mapFlat (F.laurentKronecker (Finsupp.single 0 (1 : Matrix (Fin 1) (Fin 1) K)))).mapRange
      (Matrix.reindex (finCongr (Nat.mul_one n)) (finCongr (Nat.mul_one m)))
        (reindex_zero_eq _ _) = F := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb => simp only [Finsupp.add_laurentKronecker, mapRange_reindex_add', ha, hb]
  | single k M =>
    simp only [Finsupp.laurentKronecker_single_single, add_zero, Finsupp.mapRange_single]
    exact congrArg (Finsupp.single k) (Matrix.reindex_finProdFinEquiv_kronecker_one M)

private theorem mapRange_reindex_kronecker_comm {m₁ m₂ n₁ n₂ : ℕ}
    (F : ℤ →₀ Matrix (Fin n₁) (Fin m₁) K) (G : ℤ →₀ Matrix (Fin n₂) (Fin m₂) K) :
    (mapFlat (F.laurentKronecker G)).mapRange
      (Matrix.reindex finMulCommEquiv finMulCommEquiv) (reindex_zero_eq _ _) =
      mapFlat (G.laurentKronecker F) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero]
  | add _ _ ha hb =>
    simp only [Finsupp.add_laurentKronecker, Finsupp.laurentKronecker_add,
      mapRange_reindex_add', ha, hb]
  | single _ _ =>
    induction G using Finsupp.induction_linear with
    | zero => simp [Finsupp.mapRange_zero]
    | add _ _ ha hb =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker,
        mapRange_reindex_add', ha, hb]
    | single _ _ =>
      simp only [Finsupp.laurentKronecker_single_single, Finsupp.mapRange_single, add_comm]
      exact congrArg (Finsupp.single _) (Matrix.reindex_finProdFinEquiv_kronecker_comm _ _)

instance : MonoidalCategoryStruct (ConstantDifferenceSystem q) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit q
  associator A B C := reindexIso (finCongr (Nat.mul_assoc A.size B.size C.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_assoc A.matrix.val B.matrix.val _))
  leftUnitor A := reindexIso (finCongr (Nat.one_mul A.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_one_kronecker A.matrix.val).symm)
  rightUnitor A := reindexIso (finCongr (Nat.mul_one A.size))
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_one A.matrix.val).symm)

@[simp] theorem tensorObj_size (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).size = A.size * B.size := (rfl)
@[simp] theorem tensorObj_matrix (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).matrix = GeneralLinearGroup.reindex K finProdFinEquiv (A.matrix.kronecker B.matrix) :=
  (rfl)
@[simp] theorem tensorUnit_size : (𝟙_ (ConstantDifferenceSystem q)).size = 1 := (rfl)
@[simp] theorem tensorUnit_matrix : (𝟙_ (ConstantDifferenceSystem q)).matrix = 1 := (rfl)
@[simp] theorem tensorHom_val {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g).val = (f.val.laurentKronecker g.val).mapRange
      (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by ext i j; rfl) := (rfl)
@[simp] theorem associator_hom_val (A B C : ConstantDifferenceSystem q) :
    (α_ A B C).hom.val = Finsupp.single 0
      ((1 : Matrix (Fin (A.size * B.size * C.size)) (Fin (A.size * B.size * C.size)) K).submatrix
        (finCongr (Nat.mul_assoc A.size B.size C.size)).symm id) := (rfl)
@[simp] theorem leftUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (λ_ A).hom.val = Finsupp.single 0
      ((1 : Matrix (Fin (1 * A.size)) (Fin (1 * A.size)) K).submatrix
        (finCongr (Nat.one_mul A.size)).symm id) := (rfl)
@[simp] theorem rightUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (ρ_ A).hom.val = Finsupp.single 0
      ((1 : Matrix (Fin (A.size * 1)) (Fin (A.size * 1)) K).submatrix
        (finCongr (Nat.mul_one A.size)).symm id) := (rfl)

private abbrev perm {m n : ℕ} (e : Fin m ≃ Fin n) : ℤ →₀ Matrix (Fin n) (Fin m) K :=
  Finsupp.single 0 ((1 : Matrix (Fin m) (Fin m) K).submatrix e.symm id)

private theorem perm_single_mul {m n l : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin l) :
    (perm (K := K) e₂).laurentMatrixMul (perm (K := K) e₁) = perm (e₁.trans e₂) := by
  rw [perm, perm, perm, Finsupp.laurentMatrixMul_single_single, add_zero, perm_mul_perm]

private theorem reindex_single_perm_kronecker {m₁ m₂ n₁ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    mapFlat ((perm (K := K) e₁).laurentKronecker (perm (K := K) e₂)) = perm (flatProd e₁ e₂) := by
  rw [perm, perm, perm, mapFlat, mapRange_reindex_single, reindex_perm_kronecker]

private theorem mapRange_reindex_single_one (m n : ℕ) :
    mapFlat ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) K)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) K))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [mapFlat, mapRange_reindex_single, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

private theorem tensorHom_id_id (A B : ConstantDifferenceSystem q) :
    tensorHom (𝟙 A) (𝟙 B) = 𝟙 (tensorObj A B) :=
  hom_ext (mapRange_reindex_single_one A.size B.size)

private theorem perm_comm_sq (m n : ℕ) :
    (perm (K := K) (finMulCommEquiv : Fin (n * m) ≃ Fin (m * n))).laurentMatrixMul
      (perm (K := K) (finMulCommEquiv : Fin (m * n) ≃ Fin (n * m))) =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) K) := by
  rw [perm_single_mul, perm]
  refine congrArg (Finsupp.single 0) (Matrix.ext fun i j ↦ ?_)
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [Matrix.submatrix_apply, Matrix.one_apply,
    TauCeti.finMulCommEquiv_symm, Fin.finMulCommEquiv_finProdFinEquiv]

private theorem cast_mul_assoc_finProd {m n l : ℕ} (a : Fin m) (b : Fin n) (c : Fin l) :
    Fin.cast (Nat.mul_assoc m n l) (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
  ext; simp only [Fin.val_cast, finProdFinEquiv_apply_val]; ring

private theorem triangle_aux (a b : ℕ) :
    (perm (K := K) (flatProd (Equiv.refl (Fin a)) (finCongr (Nat.one_mul b)))).laurentMatrixMul
      (perm (K := K) (finCongr (Nat.mul_assoc a 1 b))) =
      perm (flatProd (finCongr (Nat.mul_one a)) (Equiv.refl (Fin b))) := by
  rw [perm_single_mul]
  refine congrArg perm (Equiv.ext fun x ↦ ?_)
  obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨p', u⟩, rfl⟩ := finProdFinEquiv.surjective p
  fin_cases u
  have h1 : Fin.cast (Nat.one_mul b) (finProdFinEquiv ((0 : Fin 1), q)) = q := by
    ext; simp [finProdFinEquiv_apply_val]
  have h2 : Fin.cast (Nat.mul_one a) (finProdFinEquiv (p', (0 : Fin 1))) = p' := by
    ext; simp [finProdFinEquiv_apply_val]
  simp [flatProd, Equiv.trans_apply, finCongr_apply, cast_mul_assoc_finProd, h1, h2]

private theorem pentagon_aux (w x y z : ℕ) :
    let a1 : Fin (w * x * y * z) ≃ Fin (w * (x * y) * z) :=
      flatProd (finCongr (Nat.mul_assoc w x y)) (Equiv.refl (Fin z))
    let a2 : Fin (w * (x * y) * z) ≃ Fin (w * (x * y * z)) :=
      finCongr (Nat.mul_assoc w (x * y) z)
    let a3 : Fin (w * (x * y * z)) ≃ Fin (w * (x * (y * z))) :=
      flatProd (Equiv.refl (Fin w)) (finCongr (Nat.mul_assoc x y z))
    ((perm (K := K) a3).laurentMatrixMul (perm a2)).laurentMatrixMul (perm a1) =
      (perm (K := K) (finCongr (Nat.mul_assoc w x (y * z)))).laurentMatrixMul
        (perm (finCongr (Nat.mul_assoc (w * x) y z))) := by
  intro a1 a2 a3; rw [perm_single_mul, perm_single_mul, perm_single_mul]
  refine congrArg perm (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨wxy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨wx, y'⟩, rfl⟩ := finProdFinEquiv.surjective wxy
  obtain ⟨⟨w', x'⟩, rfl⟩ := finProdFinEquiv.surjective wx
  simp [a1, a2, a3, flatProd, Equiv.trans_apply, finCongr_apply, cast_mul_assoc_finProd]

private theorem hexagon_forward_aux (x y z : ℕ) :
    let b1 : Fin (x * y * z) ≃ Fin (y * x * z) :=
      flatProd (finMulCommEquiv : Fin (x * y) ≃ Fin (y * x)) (Equiv.refl (Fin z))
    let b2 : Fin (y * (x * z)) ≃ Fin (y * (z * x)) :=
      flatProd (Equiv.refl (Fin y)) (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x))
    ((perm (K := K) (finCongr (Nat.mul_assoc y z x))).laurentMatrixMul
        (perm (finMulCommEquiv : Fin (x * (y * z)) ≃ Fin (y * z * x)))).laurentMatrixMul
      (perm (finCongr (Nat.mul_assoc x y z))) =
      ((perm (K := K) b2).laurentMatrixMul
          (perm (finCongr (Nat.mul_assoc y x z)))).laurentMatrixMul (perm b1) := by
  intro b1 b2; rw [perm_single_mul, perm_single_mul, perm_single_mul, perm_single_mul]
  refine congrArg perm (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨xy, z'⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨x', y'⟩, rfl⟩ := finProdFinEquiv.surjective xy
  simp [b1, b2, flatProd, Equiv.trans_apply, finCongr_apply, cast_mul_assoc_finProd,
    Fin.finMulCommEquiv_finProdFinEquiv]

private theorem hexagon_reverse_aux (x y z : ℕ) :
    let c1 : Fin (x * (y * z)) ≃ Fin (x * (z * y)) :=
      flatProd (Equiv.refl (Fin x)) (finMulCommEquiv : Fin (y * z) ≃ Fin (z * y))
    let c2 : Fin (x * z * y) ≃ Fin (z * x * y) :=
      flatProd (finMulCommEquiv : Fin (x * z) ≃ Fin (z * x)) (Equiv.refl (Fin y))
    ((perm (K := K) (finCongr (Nat.mul_assoc z x y)).symm).laurentMatrixMul
        (perm (finMulCommEquiv : Fin (x * y * z) ≃ Fin (z * (x * y))))).laurentMatrixMul
      (perm (finCongr (Nat.mul_assoc x y z)).symm) =
      ((perm (K := K) c2).laurentMatrixMul
          (perm (finCongr (Nat.mul_assoc x z y)).symm)).laurentMatrixMul (perm c1) := by
  intro c1 c2; rw [perm_single_mul, perm_single_mul, perm_single_mul, perm_single_mul]
  refine congrArg perm (Equiv.ext fun t ↦ ?_)
  obtain ⟨⟨x', yz⟩, rfl⟩ := finProdFinEquiv.surjective t
  obtain ⟨⟨y', z'⟩, rfl⟩ := finProdFinEquiv.surjective yz
  simp [c1, c2, flatProd, Equiv.trans_apply, finCongr_apply,
    Fin.cast_mul_assoc_symm_finProdFinEquiv, Fin.finMulCommEquiv_finProdFinEquiv]

instance : MonoidalCategory (ConstantDifferenceSystem q) where
  tensorHom_def _ _ := by
    rw [show ∀ {X₁ Y₁ X₂ Y₂ : ConstantDifferenceSystem q} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ▷ X₂) ≫ (Y₁ ◁ g) = tensorHom f (𝟙 X₂) ≫ tensorHom (𝟙 Y₁) g from fun _ _ ↦ rfl,
      tensorHom_comp_eq, Category.comp_id, Category.id_comp]
    rfl
  id_tensorHom_id _ _ := by exact tensorHom_id_id _ _
  tensorHom_comp_tensorHom _ _ _ _ := by exact tensorHom_comp_eq _ _ _ _
  whiskerLeft_id _ _ := by exact tensorHom_id_id _ _
  id_whiskerRight _ _ := by exact tensorHom_id_id _ _
  associator_naturality f₁ f₂ f₃ := by
    apply hom_ext
    refine (single_perm_laurentMatrixMul (finCongr (Nat.mul_assoc _ _ _))
      (finCongr (Nat.mul_assoc _ _ _)) _).trans ?_
    exact congrArg (fun F ↦ F.laurentMatrixMul (perm (finCongr (Nat.mul_assoc _ _ _))))
      (mapRange_reindex_kronecker_assoc f₁.val f₂.val f₃.val)
  leftUnitor_naturality f := by
    apply hom_ext
    refine (single_perm_laurentMatrixMul (finCongr (Nat.one_mul _))
      (finCongr (Nat.one_mul _)) _).trans ?_
    exact congrArg (fun F ↦ F.laurentMatrixMul (perm (finCongr (Nat.one_mul _))))
      (mapRange_reindex_single_kronecker_left f.val)
  rightUnitor_naturality f := by
    apply hom_ext
    refine (single_perm_laurentMatrixMul (finCongr (Nat.mul_one _))
      (finCongr (Nat.mul_one _)) _).trans ?_
    exact congrArg (fun F ↦ F.laurentMatrixMul (perm (finCongr (Nat.mul_one _))))
      (mapRange_reindex_single_kronecker_right f.val)
  triangle A B := by
    apply hom_ext
    have hL := reindex_single_perm_kronecker (K := K) (Equiv.refl (Fin A.size))
      (finCongr (Nat.one_mul B.size))
    have hR := reindex_single_perm_kronecker (K := K) (finCongr (Nat.mul_one A.size))
      (Equiv.refl (Fin B.size))
    exact (congrArg (fun F ↦ F.laurentMatrixMul (perm (finCongr (Nat.mul_assoc A.size 1 B.size))))
      hL).trans ((triangle_aux A.size B.size).trans hR.symm)
  pentagon W X Y Z := by
    apply hom_ext
    have h1 := reindex_single_perm_kronecker (K := K)
      (finCongr (Nat.mul_assoc W.size X.size Y.size)) (Equiv.refl (Fin Z.size))
    have h2 := reindex_single_perm_kronecker (K := K) (Equiv.refl (Fin W.size))
      (finCongr (Nat.mul_assoc X.size Y.size Z.size))
    let hM := perm (K := K) (finCongr (Nat.mul_assoc W.size (X.size * Y.size) Z.size))
    exact (congrArg₂ Finsupp.laurentMatrixMul
      (congrArg (fun F ↦ F.laurentMatrixMul hM) h2) h1).trans
      (pentagon_aux W.size X.size Y.size Z.size)

instance : BraidedCategory (ConstantDifferenceSystem q) where
  braiding A B := reindexIso finMulCommEquiv
    (Units.ext (Matrix.reindex_finProdFinEquiv_kronecker_comm A.matrix.val B.matrix.val).symm)
  braiding_naturality_right X _ _ f := by
    apply hom_ext
    refine (single_perm_laurentMatrixMul finMulCommEquiv finMulCommEquiv _).trans ?_
    exact congrArg (fun F ↦ F.laurentMatrixMul (perm finMulCommEquiv))
      (mapRange_reindex_kronecker_comm (Subtype.val (𝟙 X)) f.val)
  braiding_naturality_left f Y := by
    apply hom_ext
    refine (single_perm_laurentMatrixMul finMulCommEquiv finMulCommEquiv _).trans ?_
    exact congrArg (fun F ↦ F.laurentMatrixMul (perm finMulCommEquiv))
      (mapRange_reindex_kronecker_comm f.val (Subtype.val (𝟙 Y)))
  hexagon_forward X Y Z := by
    apply hom_ext
    have h1 := reindex_single_perm_kronecker (K := K)
      (finMulCommEquiv : Fin (X.size * Y.size) ≃ Fin (Y.size * X.size)) (Equiv.refl (Fin Z.size))
    have h2 := reindex_single_perm_kronecker (K := K) (Equiv.refl (Fin Y.size))
      (finMulCommEquiv : Fin (X.size * Z.size) ≃ Fin (Z.size * X.size))
    let hM := perm (K := K) (finCongr (Nat.mul_assoc Y.size X.size Z.size))
    exact (hexagon_forward_aux X.size Y.size Z.size).trans
      (congrArg₂ Finsupp.laurentMatrixMul (congrArg (fun F ↦ F.laurentMatrixMul hM) h2) h1).symm
  hexagon_reverse X Y Z := by
    apply hom_ext
    have h1 := reindex_single_perm_kronecker (K := K) (Equiv.refl (Fin X.size))
      (finMulCommEquiv : Fin (Y.size * Z.size) ≃ Fin (Z.size * Y.size))
    have h2 := reindex_single_perm_kronecker (K := K)
      (finMulCommEquiv : Fin (X.size * Z.size) ≃ Fin (Z.size * X.size)) (Equiv.refl (Fin Y.size))
    let hM := perm (K := K) (finCongr (Nat.mul_assoc X.size Z.size Y.size)).symm
    exact (hexagon_reverse_aux X.size Y.size Z.size).trans
      (congrArg₂ Finsupp.laurentMatrixMul (congrArg (fun F ↦ F.laurentMatrixMul hM) h2) h1).symm

@[simp] theorem braiding_hom_val (A B : ConstantDifferenceSystem q) :
    (β_ A B).hom.val = Finsupp.single (0 : ℤ)
      ((1 : Matrix (Fin (A.size * B.size)) (Fin (A.size * B.size)) K).submatrix
        (finMulCommEquiv : Fin (A.size * B.size) ≃ Fin (B.size * A.size)).symm id) := (rfl)

instance : SymmetricCategory (ConstantDifferenceSystem q) where
  symmetry A B := by exact hom_ext (perm_comm_sq A.size B.size)

instance : MonoidalPreadditive (ConstantDifferenceSystem q) where
  whiskerLeft_zero := by
    intro X Y Z; exact hom_ext (by
      rw [show (X ◁ (0 : Y ⟶ Z)).val = _ from tensorHom_val _ _, zero_val,
        Finsupp.laurentKronecker_zero, Finsupp.mapRange_zero]; rfl)
  zero_whiskerRight := by
    intro X Y Z; exact hom_ext (by
      rw [show ((0 : Y ⟶ Z) ▷ X).val = _ from tensorHom_val _ _, zero_val,
        Finsupp.zero_laurentKronecker, Finsupp.mapRange_zero]; rfl)
  whiskerLeft_add := by
    intro X Y Z f g; exact hom_ext (by
      rw [show (X ◁ (f + g)).val = _ from tensorHom_val _ _, add_val,
        Finsupp.laurentKronecker_add, mapRange_reindex_add']; rfl)
  add_whiskerRight := by
    intro X Y Z f g; exact hom_ext (by
      rw [show ((f + g) ▷ X).val = _ from tensorHom_val _ _, add_val,
        Finsupp.add_laurentKronecker, mapRange_reindex_add']; rfl)

instance : MonoidalLinear K (ConstantDifferenceSystem q) where
  whiskerLeft_smul := by
    intro X Y Z r f; exact hom_ext (by
      ext k i j
      exact congrFun (congrFun (congrFun (congrArg DFunLike.coe
        (congrArg (fun F ↦ F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
          (reindex_zero_eq _ _)) (Finsupp.laurentKronecker_smul r (Subtype.val (𝟙 X)) f.val)))
        k) i) j)
  smul_whiskerRight := by
    intro r Y Z f X; exact hom_ext (by
      ext k i j
      exact congrFun (congrFun (congrFun (congrArg DFunLike.coe
        (congrArg (fun F ↦ F.mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
          (reindex_zero_eq _ _)) (Finsupp.smul_laurentKronecker r f.val (Subtype.val (𝟙 X)))))
        k) i) j)

end Monoidal

end ConstantDifferenceSystem

end TauCeti
