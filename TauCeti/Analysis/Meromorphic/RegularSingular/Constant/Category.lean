/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Fin
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The category of constant difference systems

For a commutative ring `R` and a unit `q : Rˣ`, `TauCeti.ConstantDifferenceSystem q` has objects
`A ∈ GLₙ(R)` of all finite sizes `n : ℕ`, and morphisms `A ⟶ B` given by finitely supported
Laurent families `F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) R` satisfying
`q ^ k • (F k * A) = B * F k` in every degree `k : ℤ`. Composition is Laurent matrix convolution
`Finsupp.laurentMatrixMul`, with identity `Finsupp.single 0 1`.

The category is `R`-linear and carries a symmetric monoidal structure given on objects by the
reindexed Kronecker product `A ⊗ₖ B` (with unit `1 ∈ GL₁(R)`) and on morphisms by the reindexed
Laurent Kronecker product `Finsupp.laurentKronecker`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  Lemma 2.1.3.2 and §2.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Kronecker

universe u

namespace TauCeti

/-- A constant difference system `A ∈ GLₙ(R)` of finite size over a commutative ring `R`,
for a fixed shift unit `q : Rˣ`. -/
@[ext] structure ConstantDifferenceSystem {R : Type u} [CommRing R] (q : Rˣ) where
  /-- The rank of the constant system. -/
  size : ℕ
  /-- The invertible constant coefficient matrix. -/
  matrix : GL (Fin size) R

namespace ConstantDifferenceSystem

variable {R : Type u} [CommRing R] {q : Rˣ}

/-- Morphisms of constant difference systems: finitely supported Laurent families satisfying
`q ^ k • (F k * A) = B * F k` in every degree `k : ℤ`. -/
abbrev Hom (A B : ConstantDifferenceSystem q) :=
  {F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) R //
    ∀ k : ℤ, ((q ^ k : Rˣ) : R) • (F k * A.matrix.val) = B.matrix.val * F k}
instance : Category (ConstantDifferenceSystem q) where
  Hom := Hom
  id A := ⟨Finsupp.single 0 1, fun k ↦ by by_cases hk : k = 0 <;> [subst hk; skip] <;> simp [*]⟩
  comp f g := ⟨g.val.laurentMatrixMul f.val, fun k ↦ by
    rw [Finsupp.laurentMatrixMul_apply, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : ((q ^ k : Rˣ) : R) = ((q ^ i : Rˣ) : R) * ((q ^ (k - i) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [Matrix.mul_assoc, hq, mul_smul, ← Matrix.mul_smul, f.property (k - i), ← Matrix.mul_assoc,
      ← Matrix.smul_mul, g.property i, Matrix.mul_assoc]⟩
  id_comp f := Subtype.ext (Finsupp.laurentMatrixMul_single_zero_one f.val)
  comp_id f := Subtype.ext (Finsupp.single_zero_one_laurentMatrixMul f.val)
  assoc f g h := Subtype.ext (Finsupp.laurentMatrixMul_assoc h.val g.val f.val).symm

/-- Build a `ConstantDifferenceSystem` morphism from a degreewise-intertwining family. -/
def homMk {A B : ConstantDifferenceSystem q} (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) R)
    (h : ∀ k : ℤ, ((q ^ k : Rˣ) : R) • (F k * A.matrix.val) = B.matrix.val * F k) : A ⟶ B := ⟨F, h⟩
@[simp] theorem homMk_val {A B : ConstantDifferenceSystem q}
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) R) (h) :
    (homMk (A := A) (B := B) F h).val = F := (rfl)
/-- Two morphisms of constant difference systems agree if their Laurent families agree. -/
@[ext] theorem hom_ext {A B : ConstantDifferenceSystem q} {f g : A ⟶ B} (h : f.val = g.val) :
    f = g := Subtype.ext h
@[simp] theorem id_val (A : ConstantDifferenceSystem q) :
    (𝟙 A : A ⟶ A).val = Finsupp.single 0 1 := (rfl)
@[simp] theorem comp_val {A B C : ConstantDifferenceSystem q} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = g.val.laurentMatrixMul f.val := (rfl)
/-- A constant intertwining matrix `X * A = B * X` defines a morphism supported in degree zero. -/
def ofConst {A B : ConstantDifferenceSystem q} (X : Matrix (Fin B.size) (Fin A.size) R)
    (h : X * A.matrix.val = B.matrix.val * X) : A ⟶ B :=
  homMk (Finsupp.single 0 X) fun k ↦ by by_cases hk : k = 0 <;> [subst hk; skip] <;> simp [*]
@[simp] theorem ofConst_val {A B : ConstantDifferenceSystem q}
    (X : Matrix (Fin B.size) (Fin A.size) R) (h : X * A.matrix.val = B.matrix.val * X) :
    (ofConst X h).val = Finsupp.single 0 X := (rfl)

/-- Reindexing a constant difference system along a bijection of coordinate indices produces an
isomorphism supported in degree zero. -/
def reindexIso {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : A.matrix.val.reindex e e = B.matrix.val) : A ≅ B where
  hom := ofConst e.symm.toPEquiv.toMatrix <| by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← h]; ext i j; simp
  inv := ofConst e.toPEquiv.toMatrix <| by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, ← h]; ext i j; simp
  hom_inv_id := hom_ext <| by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  inv_hom_id := hom_ext <| by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
@[simp] theorem reindexIso_hom_val {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : A.matrix.val.reindex e e = B.matrix.val) :
    (reindexIso e h).hom.val = Finsupp.single (0 : ℤ) e.symm.toPEquiv.toMatrix := (rfl)
@[simp] theorem reindexIso_inv_val {A B : ConstantDifferenceSystem q} (e : Fin A.size ≃ Fin B.size)
    (h : A.matrix.val.reindex e e = B.matrix.val) :
    (reindexIso e h).inv.val = Finsupp.single (0 : ℤ) e.toPEquiv.toMatrix := (rfl)

section Linear

/-- The `R`-submodule of finitely supported Laurent families satisfying the degreewise
intertwining equation from `A` to `B`. -/
def homSubmodule (A B : ConstantDifferenceSystem q) :
    Submodule R (ℤ →₀ Matrix (Fin B.size) (Fin A.size) R) where
  carrier := {F | ∀ k : ℤ, ((q ^ k : Rˣ) : R) • (F k * A.matrix.val) = B.matrix.val * F k}
  zero_mem' _ := by simp
  add_mem' {F G} hF hG k := by
    simp only [add_apply, Matrix.add_mul, Matrix.mul_add, smul_add, hF k, hG k]
  smul_mem' r F hF k := by
    simp only [smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_comm ((q ^ k : Rˣ) : R) r, hF k]

@[simp] theorem mem_homSubmodule (A B : ConstantDifferenceSystem q)
    (F : ℤ →₀ Matrix (Fin B.size) (Fin A.size) R) :
    F ∈ homSubmodule A B ↔
      ∀ k : ℤ, ((q ^ k : Rˣ) : R) • (F k * A.matrix.val) = B.matrix.val * F k := Iff.rfl

instance (A B : ConstantDifferenceSystem q) : AddCommGroup (A ⟶ B) :=
  inferInstanceAs (AddCommGroup (homSubmodule A B))
instance (A B : ConstantDifferenceSystem q) : Module R (A ⟶ B) :=
  inferInstanceAs (Module R (homSubmodule A B))
@[simp] theorem zero_val (A B : ConstantDifferenceSystem q) : (0 : A ⟶ B).val = 0 := (rfl)
@[simp] theorem add_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f + g).val = f.val + g.val := (rfl)
@[simp] theorem neg_val {A B : ConstantDifferenceSystem q} (f : A ⟶ B) : (-f).val = -f.val := (rfl)
@[simp] theorem sub_val {A B : ConstantDifferenceSystem q} (f g : A ⟶ B) :
    (f - g).val = f.val - g.val := (rfl)
@[simp] theorem smul_val {A B : ConstantDifferenceSystem q} (r : R) (f : A ⟶ B) :
    (r • f).val = r • f.val := (rfl)
instance : Preadditive (ConstantDifferenceSystem q) where
  add_comp _ _ _ _ _ _ := hom_ext <| by simp only [comp_val, add_val, Finsupp.laurentMatrixMul_add]
  comp_add _ _ _ _ _ _ := hom_ext <| by simp only [comp_val, add_val, Finsupp.add_laurentMatrixMul]
instance : Linear R (ConstantDifferenceSystem q) where
  smul_comp _ _ _ r f g := hom_ext <| Finsupp.ext fun k ↦ by
    simp only [comp_val, smul_val, Finsupp.laurentMatrixMul_apply, smul_apply,
      Finset.smul_sum, Matrix.mul_smul]
  comp_smul _ _ _ f r g := hom_ext <| by
    rw [comp_val, smul_val, smul_val, comp_val]
    induction g.val using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp [smul_add, Finsupp.add_laurentMatrixMul, h₁, h₂]
    | single _ _ => induction f.val using Finsupp.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ =>
        rw [Finsupp.laurentMatrixMul_add, Finsupp.laurentMatrixMul_add, h₁, h₂, smul_add]
      | single _ _ => simp [Matrix.smul_mul]

end Linear

section Monoidal

private abbrev reindexHom {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n') :
    (ℤ →₀ Matrix m n R) →+ (ℤ →₀ Matrix m' n' R) :=
  Finsupp.mapRange.addMonoidHom (Matrix.reindexAddEquiv R e₁ e₂).toAddMonoidHom

private theorem mapRange_reindex_eq {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (F : ℤ →₀ Matrix m n R) (hf : Matrix.reindex e₁ e₂ 0 = 0) :
    F.mapRange (Matrix.reindex e₁ e₂) hf = reindexHom e₁ e₂ F :=
  Finsupp.ext fun _ ↦ (Finsupp.mapRange_apply (hf := hf)).trans
    (Finsupp.mapRange_apply (hf := by simp)).symm
private theorem reindexHom_single {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (k : ℤ) (A : Matrix m n R) :
    reindexHom e₁ e₂ (Finsupp.single k A) = Finsupp.single k (A.reindex e₁ e₂) :=
  Finsupp.mapRange_single (hf := by simp)
private theorem reindexHom_apply {m n m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (F : ℤ →₀ Matrix m n R) (k : ℤ) : reindexHom e₁ e₂ F k = (F k).reindex e₁ e₂ :=
  Finsupp.mapRange_apply (hf := by simp)

private theorem reindexHom_laurentMatrixMul {l₁ m₁ n₁ l₂ m₂ n₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin m₁) (Fin n₁) R) (G₁ : ℤ →₀ Matrix (Fin m₂) (Fin n₂) R)
    (F₂ : ℤ →₀ Matrix (Fin n₁) (Fin l₁) R) (G₂ : ℤ →₀ Matrix (Fin n₂) (Fin l₂) R) :
    (reindexHom finProdFinEquiv finProdFinEquiv (F₁.laurentKronecker G₁)).laurentMatrixMul
      (reindexHom finProdFinEquiv finProdFinEquiv (F₂.laurentKronecker G₂)) =
      reindexHom finProdFinEquiv finProdFinEquiv
        ((F₁.laurentMatrixMul F₂).laurentKronecker (G₁.laurentMatrixMul G₂)) := by
  rw [← Finsupp.laurentKronecker_laurentMatrixMul]
  generalize F₁.laurentKronecker G₁ = A; generalize F₂.laurentKronecker G₂ = B
  induction A using Finsupp.induction_linear with
  | zero => simp | add _ _ h₁ h₂ => simp only [map_add, Finsupp.add_laurentMatrixMul, h₁, h₂]
  | single _ _ => induction B using Finsupp.induction_linear with
    | zero => simp | add _ _ h₁ h₂ => simp only [map_add, Finsupp.laurentMatrixMul_add, h₁, h₂]
    | single _ _ => simp only [reindexHom_single, Finsupp.laurentMatrixMul_single_single,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem reindex_kronecker_toPEquiv {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    reindexHom finProdFinEquiv finProdFinEquiv
      ((Finsupp.single (0 : ℤ) (e₁.toPEquiv.toMatrix : Matrix (Fin m₁) (Fin n₁) R)).laurentKronecker
        (Finsupp.single (0 : ℤ) (e₂.toPEquiv.toMatrix : Matrix (Fin m₂) (Fin n₂) R))) =
      Finsupp.single (0 : ℤ) (finProdFinEquiv.symm.trans
        ((Equiv.prodCongr e₁ e₂).trans finProdFinEquiv)).toPEquiv.toMatrix := by
  rw [Finsupp.laurentKronecker_single_single, add_zero, reindexHom_single]; congr 1; ext i j
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Option.mem_def, Option.some.injEq,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem reindex_equiv_conj {m₁ m₂ n₁ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin m₂)
    (e₂ : Fin n₁ ≃ Fin n₂) (F : ℤ →₀ Matrix (Fin m₁) (Fin n₁) R) :
    (Finsupp.single (0 : ℤ)
      (e₁.symm.toPEquiv.toMatrix : Matrix (Fin m₂) (Fin m₁) R)).laurentMatrixMul F =
      (reindexHom e₁ e₂ F).laurentMatrixMul
        (Finsupp.single (0 : ℤ) (e₂.symm.toPEquiv.toMatrix : Matrix (Fin n₂) (Fin n₁) R)) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hA hB =>
    simp only [map_add, Finsupp.laurentMatrixMul_add, Finsupp.add_laurentMatrixMul, hA, hB]
  | single k A =>
    rw [reindexHom_single, Finsupp.laurentMatrixMul_single_single,
      Finsupp.laurentMatrixMul_single_single, zero_add, add_zero,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    congr 1; ext i j; simp [Matrix.reindex_apply]

private theorem reindex_assoc_single_zero {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin b₁) (Fin a₁) R) (F₂ : ℤ →₀ Matrix (Fin b₂) (Fin a₂) R)
    (F₃ : ℤ →₀ Matrix (Fin b₃) (Fin a₃) R) :
    (Finsupp.single (0 : ℤ)
      (finCongr (Nat.mul_assoc b₁ b₂ b₃)).symm.toPEquiv.toMatrix).laurentMatrixMul
      (reindexHom finProdFinEquiv finProdFinEquiv ((reindexHom finProdFinEquiv finProdFinEquiv
        (F₁.laurentKronecker F₂)).laurentKronecker F₃)) =
      (reindexHom finProdFinEquiv finProdFinEquiv (F₁.laurentKronecker
        (reindexHom finProdFinEquiv finProdFinEquiv (F₂.laurentKronecker F₃)))).laurentMatrixMul
        (Finsupp.single (0 : ℤ) (finCongr (Nat.mul_assoc a₁ a₂ a₃)).symm.toPEquiv.toMatrix) := by
  rw [reindex_equiv_conj (finCongr (Nat.mul_assoc b₁ b₂ b₃)) (finCongr (Nat.mul_assoc a₁ a₂ a₃))]
  congr 1
  induction F₁ using Finsupp.induction_linear with
  | zero => simp | add _ _ hA hB => simp only [Finsupp.add_laurentKronecker, map_add, hA, hB]
  | single _ _ => induction F₂ using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hA hB =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker, map_add, hA, hB]
    | single _ _ => induction F₃ using Finsupp.induction_linear with
      | zero => simp | add _ _ hA hB => simp only [Finsupp.laurentKronecker_add, map_add, hA, hB]
      | single _ _ =>
        simp only [Finsupp.laurentKronecker_single_single, reindexHom_single, add_assoc]
        congr 1; exact (Matrix.reindex_finProdFinEquiv_kronecker_assoc _ _ _).symm

private theorem reindex_braiding_single_zero {a₁ a₂ b₁ b₂ : ℕ}
    (F₁ : ℤ →₀ Matrix (Fin b₁) (Fin a₁) R) (F₂ : ℤ →₀ Matrix (Fin b₂) (Fin a₂) R) :
    (Finsupp.single (0 : ℤ) (TauCeti.finMulCommEquiv :
        Fin (b₁ * b₂) ≃ Fin (b₂ * b₁)).symm.toPEquiv.toMatrix).laurentMatrixMul
      (reindexHom finProdFinEquiv finProdFinEquiv (F₁.laurentKronecker F₂)) =
      (reindexHom finProdFinEquiv finProdFinEquiv (F₂.laurentKronecker F₁)).laurentMatrixMul
        (Finsupp.single (0 : ℤ) (TauCeti.finMulCommEquiv :
          Fin (a₁ * a₂) ≃ Fin (a₂ * a₁)).symm.toPEquiv.toMatrix) := by
  rw [reindex_equiv_conj TauCeti.finMulCommEquiv TauCeti.finMulCommEquiv]; congr 1
  induction F₁ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hA hB =>
    simp only [Finsupp.add_laurentKronecker, Finsupp.laurentKronecker_add, map_add, hA, hB]
  | single i₁ _ => induction F₂ using Finsupp.induction_linear with
    | zero => simp | add _ _ hA hB =>
      simp only [Finsupp.laurentKronecker_add, Finsupp.add_laurentKronecker, map_add, hA, hB]
    | single i₂ _ =>
      simp only [Finsupp.laurentKronecker_single_single, reindexHom_single, add_comm i₁ i₂]
      congr 1; exact Matrix.reindex_finProdFinEquiv_kronecker_comm _ _

private theorem reindex_laurentKronecker_intertwine {A₁ A₂ B₁ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : ℤ) :
    ((q ^ k : Rˣ) : R) •
      (reindexHom finProdFinEquiv finProdFinEquiv (f.val.laurentKronecker g.val) k *
        (Equiv.reindexGL finProdFinEquiv R
          (Matrix.GeneralLinearGroup.kroneckerHom (A₁.matrix, A₂.matrix))).val) =
      (Equiv.reindexGL finProdFinEquiv R
        (Matrix.GeneralLinearGroup.kroneckerHom (B₁.matrix, B₂.matrix))).val *
        reindexHom finProdFinEquiv finProdFinEquiv (f.val.laurentKronecker g.val) k := by
  have hmul : ((q ^ k : Rˣ) : R) •
      (f.val.laurentKronecker g.val k * (A₁.matrix.val ⊗ₖ A₂.matrix.val)) =
      (B₁.matrix.val ⊗ₖ B₂.matrix.val) * f.val.laurentKronecker g.val k := by
    rw [Finsupp.laurentKronecker_apply, Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hq : ((q ^ k : Rˣ) : R) = ((q ^ i : Rˣ) : R) * ((q ^ (k - i) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hq, mul_smul,
      ← Matrix.kronecker_smul, g.property (k - i), ← Matrix.smul_kronecker, f.property i]
  have hk := congrArg (Matrix.reindex finProdFinEquiv finProdFinEquiv) hmul
  rw [reindexHom_apply, Equiv.coe_reindexGL, Equiv.coe_reindexGL,
    Matrix.GeneralLinearGroup.coe_kroneckerHom, Matrix.GeneralLinearGroup.coe_kroneckerHom]
  ext i j
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_mul_equiv,
    Matrix.smul_apply] using congrFun (congrFun hk i) j

instance : MonoidalCategoryStruct (ConstantDifferenceSystem q) where
  tensorObj A B := ⟨A.size * B.size, Equiv.reindexGL finProdFinEquiv R
    (Matrix.GeneralLinearGroup.kroneckerHom (A.matrix, B.matrix))⟩
  tensorHom f g := ⟨(f.val.laurentKronecker g.val).mapRange
    (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by simp), fun k ↦ by
      rw [mapRange_reindex_eq]; exact reindex_laurentKronecker_intertwine f g k⟩
  whiskerLeft A _ _ g := ⟨((𝟙 A : A ⟶ A).val.laurentKronecker g.val).mapRange
    (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by simp), fun k ↦ by
      rw [mapRange_reindex_eq]; exact reindex_laurentKronecker_intertwine (𝟙 A) g k⟩
  whiskerRight f B := ⟨(f.val.laurentKronecker (𝟙 B : B ⟶ B).val).mapRange
    (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by simp), fun k ↦ by
      rw [mapRange_reindex_eq]; exact reindex_laurentKronecker_intertwine f (𝟙 B) k⟩
  tensorUnit := ⟨1, 1⟩
  associator A B C := reindexIso (finCongr (Nat.mul_assoc A.size B.size C.size)) <| by
    simp only [Equiv.coe_reindexGL, Matrix.GeneralLinearGroup.coe_kroneckerHom]
    exact (Matrix.reindex_finProdFinEquiv_kronecker_assoc _ _ _).symm
  leftUnitor A := reindexIso (finCongr (Nat.one_mul A.size)) <| by
    simp only [Equiv.coe_reindexGL, Matrix.GeneralLinearGroup.coe_kroneckerHom, Units.val_one]
    exact Matrix.reindex_finProdFinEquiv_one_kronecker _
  rightUnitor A := reindexIso (finCongr (Nat.mul_one A.size)) <| by
    simp only [Equiv.coe_reindexGL, Matrix.GeneralLinearGroup.coe_kroneckerHom, Units.val_one]
    exact Matrix.reindex_finProdFinEquiv_kronecker_one _

@[simp] theorem tensorObj_size (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).size = A.size * B.size := (rfl)
@[simp] theorem tensorObj_matrix_val (A B : ConstantDifferenceSystem q) :
    (A ⊗ B).matrix.val =
      (A.matrix.val ⊗ₖ B.matrix.val).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  (Equiv.coe_reindexGL finProdFinEquiv R _).trans <|
    congrArg (fun M ↦ M.submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      (Matrix.GeneralLinearGroup.coe_kroneckerHom (A.matrix, B.matrix))
@[simp] theorem tensorUnit_size : (𝟙_ (ConstantDifferenceSystem q)).size = 1 := (rfl)
@[simp] theorem tensorUnit_matrix : (𝟙_ (ConstantDifferenceSystem q)).matrix = 1 := (rfl)
@[simp] theorem tensorHom_val {A₁ A₂ B₁ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁)
    (g : A₂ ⟶ B₂) : (f ⊗ₘ g).val =
      (f.val.laurentKronecker g.val).mapRange
        (Matrix.reindex finProdFinEquiv finProdFinEquiv) (by simp) := (rfl)
@[simp] theorem whiskerLeft_val (A : ConstantDifferenceSystem q)
    {B₁ B₂ : ConstantDifferenceSystem q} (g : B₁ ⟶ B₂) :
    (A ◁ g).val = (𝟙 A ⊗ₘ g).val := (rfl)
@[simp] theorem whiskerRight_val {A₁ A₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ A₂)
    (B : ConstantDifferenceSystem q) : (f ▷ B).val = (f ⊗ₘ 𝟙 B).val := (rfl)
@[simp] theorem associator_hom_val (A B C : ConstantDifferenceSystem q) :
    (α_ A B C).hom.val = Finsupp.single (0 : ℤ)
      (finCongr (Nat.mul_assoc A.size B.size C.size)).symm.toPEquiv.toMatrix := (rfl)
@[simp] theorem associator_inv_val (A B C : ConstantDifferenceSystem q) :
    (α_ A B C).inv.val = Finsupp.single (0 : ℤ)
      (finCongr (Nat.mul_assoc A.size B.size C.size)).toPEquiv.toMatrix := (rfl)
@[simp] theorem leftUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (λ_ A).hom.val =
      Finsupp.single (0 : ℤ) (finCongr (Nat.one_mul A.size)).symm.toPEquiv.toMatrix := (rfl)
@[simp] theorem rightUnitor_hom_val (A : ConstantDifferenceSystem q) :
    (ρ_ A).hom.val =
      Finsupp.single (0 : ℤ) (finCongr (Nat.mul_one A.size)).symm.toPEquiv.toMatrix := (rfl)

private theorem reindex_id_kronecker_id (m n : ℕ)
    (hf : Matrix.reindex (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)) finProdFinEquiv 0 = 0) :
    ((Finsupp.single (0 : ℤ) (1 : Matrix (Fin m) (Fin m) R)).laurentKronecker
      (Finsupp.single (0 : ℤ) (1 : Matrix (Fin n) (Fin n) R))).mapRange
      (Matrix.reindex finProdFinEquiv finProdFinEquiv) hf =
      Finsupp.single (0 : ℤ) (1 : Matrix (Fin (m * n)) (Fin (m * n)) R) := by
  rw [mapRange_reindex_eq, Finsupp.laurentKronecker_single_zero_one, reindexHom_single,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]
private theorem pentagon_aux (W X Y Z : ConstantDifferenceSystem q) :
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := hom_ext <| by
  simp only [comp_val, whiskerRight_val, whiskerLeft_val, tensorHom_val, id_val,
    associator_hom_val, mapRange_reindex_eq, ← PEquiv.toMatrix_refl, ← Equiv.toPEquiv_refl,
    reindex_kronecker_toPEquiv, Finsupp.laurentMatrixMul_single_single, add_zero,
    ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
  congr 2; ext x
  obtain ⟨⟨w, xyz⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨x', yz⟩, rfl⟩ := finProdFinEquiv.surjective xyz
  obtain ⟨⟨y, z⟩, rfl⟩ := finProdFinEquiv.surjective yz
  simp [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.ext_iff, Nat.mod_add_div,
    mul_assoc]

instance : MonoidalCategory (ConstantDifferenceSystem q) where
  tensorHom_def _ _ := hom_ext <| by
    simp only [comp_val, whiskerRight_val, whiskerLeft_val, tensorHom_val, id_val,
      mapRange_reindex_eq]
    rw [reindexHom_laurentMatrixMul, Finsupp.laurentMatrixMul_single_zero_one,
      Finsupp.single_zero_one_laurentMatrixMul]
  id_tensorHom_id _ _ := hom_ext <| by
    simp only [tensorHom_val, id_val]; exact reindex_id_kronecker_id _ _ _
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext <| by
    simp only [comp_val, tensorHom_val, mapRange_reindex_eq]; exact reindexHom_laurentMatrixMul ..
  whiskerLeft_id _ _ := hom_ext <| by
    simp only [whiskerLeft_val, tensorHom_val, id_val]; exact reindex_id_kronecker_id _ _ _
  id_whiskerRight _ _ := hom_ext <| by
    simp only [whiskerRight_val, tensorHom_val, id_val]; exact reindex_id_kronecker_id _ _ _
  associator_naturality _ _ _ := hom_ext <| by
    simp only [comp_val, tensorHom_val, associator_hom_val, mapRange_reindex_eq]
    exact reindex_assoc_single_zero _ _ _
  leftUnitor_naturality f := hom_ext <| by
    simp only [comp_val, whiskerLeft_val, tensorHom_val, id_val, leftUnitor_hom_val,
      mapRange_reindex_eq]
    rw [reindex_equiv_conj (finCongr (Nat.one_mul _)) (finCongr (Nat.one_mul _))]; congr 1
    induction f.val using Finsupp.induction_linear with
    | zero => simp | add _ _ hA hB => simp only [Finsupp.laurentKronecker_add, map_add, hA, hB]
    | single _ _ => simp only [Finsupp.laurentKronecker_single_single, reindexHom_single, zero_add]
                    congr 1; exact Matrix.reindex_finProdFinEquiv_one_kronecker _
  rightUnitor_naturality f := hom_ext <| by
    simp only [comp_val, whiskerRight_val, tensorHom_val, id_val, rightUnitor_hom_val,
      mapRange_reindex_eq]
    rw [reindex_equiv_conj (finCongr (Nat.mul_one _)) (finCongr (Nat.mul_one _))]; congr 1
    induction f.val using Finsupp.induction_linear with
    | zero => simp | add _ _ hA hB => simp only [Finsupp.add_laurentKronecker, map_add, hA, hB]
    | single _ _ => simp only [Finsupp.laurentKronecker_single_single, reindexHom_single, add_zero]
                    congr 1; exact Matrix.reindex_finProdFinEquiv_kronecker_one _
  pentagon _ _ _ _ := by exact pentagon_aux _ _ _ _
  triangle _ _ := hom_ext <| by
    simp only [comp_val, associator_hom_val, whiskerLeft_val, whiskerRight_val, tensorHom_val,
      id_val, leftUnitor_hom_val, rightUnitor_hom_val, mapRange_reindex_eq,
      ← PEquiv.toMatrix_refl, ← Equiv.toPEquiv_refl, reindex_kronecker_toPEquiv,
      Finsupp.laurentMatrixMul_single_single, add_zero, ← PEquiv.toMatrix_trans,
      ← Equiv.toPEquiv_trans]
    congr 2; ext x; obtain ⟨⟨x', y⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Fin.ext_iff]

private theorem finMulCommEquiv_symm_finProd {m n : ℕ} (a : Fin m) (b : Fin n) :
    (TauCeti.finMulCommEquiv : Fin (n * m) ≃ Fin (m * n)).symm (finProdFinEquiv (a, b)) =
      finProdFinEquiv (b, a) := by
  rw [TauCeti.finMulCommEquiv_symm]; exact Fin.finMulCommEquiv_finProdFinEquiv a b

private theorem finCast_finProd_assoc {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c) (finProdFinEquiv (finProdFinEquiv (i, j), k)) =
      finProdFinEquiv (i, finProdFinEquiv (j, k)) := by
  ext; simp; ring

instance : BraidedCategory (ConstantDifferenceSystem q) where
  braiding A B := reindexIso TauCeti.finMulCommEquiv <| by
    simp only [tensorObj_matrix_val]; exact Matrix.reindex_finProdFinEquiv_kronecker_comm _ _
  braiding_naturality_right _ _ _ _ := hom_ext <| by
    simp only [comp_val, whiskerLeft_val, whiskerRight_val, tensorHom_val, id_val,
      reindexIso_hom_val, mapRange_reindex_eq]
    exact reindex_braiding_single_zero _ _
  braiding_naturality_left _ _ := hom_ext <| by
    simp only [comp_val, whiskerRight_val, whiskerLeft_val, tensorHom_val, id_val,
      reindexIso_hom_val, mapRange_reindex_eq]
    exact reindex_braiding_single_zero _ _
  hexagon_forward _ _ _ := hom_ext <| by
    simp only [comp_val, associator_hom_val, whiskerRight_val, whiskerLeft_val, tensorHom_val,
      id_val, reindexIso_hom_val, mapRange_reindex_eq (R := R), ← PEquiv.toMatrix_refl,
      ← Equiv.toPEquiv_refl, reindex_kronecker_toPEquiv, Finsupp.laurentMatrixMul_single_single,
      add_zero, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    refine congrArg (Finsupp.single (0 : ℤ)) <| congrArg PEquiv.toMatrix <|
      congrArg Equiv.toPEquiv <| Equiv.ext fun x ↦ ?_
    obtain ⟨⟨y, zx⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨z, x'⟩, rfl⟩ := finProdFinEquiv.surjective zx
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, finCongr_symm_apply]
    rw [Fin.cast_mul_assoc_symm_finProdFinEquiv y z x', finMulCommEquiv_symm_finProd _ x',
      Fin.cast_mul_assoc_symm_finProdFinEquiv x' y z, finMulCommEquiv_symm_finProd z x',
      Fin.cast_mul_assoc_symm_finProdFinEquiv y x' z, Equiv.symm_apply_apply, Prod.map_apply,
      Equiv.refl_apply, finMulCommEquiv_symm_finProd y x']
  hexagon_reverse _ _ _ := hom_ext <| by
    simp only [comp_val, associator_inv_val, whiskerRight_val, whiskerLeft_val, tensorHom_val,
      id_val, reindexIso_hom_val, mapRange_reindex_eq (R := R), ← PEquiv.toMatrix_refl,
      ← Equiv.toPEquiv_refl, reindex_kronecker_toPEquiv, Finsupp.laurentMatrixMul_single_single,
      add_zero, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    refine congrArg (Finsupp.single (0 : ℤ)) <| congrArg PEquiv.toMatrix <|
      congrArg Equiv.toPEquiv <| Equiv.ext fun x ↦ ?_
    obtain ⟨⟨zx, y⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨z, x'⟩, rfl⟩ := finProdFinEquiv.surjective zx
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, finCongr_apply]
    rw [finCast_finProd_assoc z x' y, finMulCommEquiv_symm_finProd z _,
      finCast_finProd_assoc x' y z, finMulCommEquiv_symm_finProd z x',
      finCast_finProd_assoc x' z y, Equiv.symm_apply_apply, Prod.map_apply,
      Equiv.refl_apply, finMulCommEquiv_symm_finProd z y]

@[simp] theorem braiding_hom_val (A B : ConstantDifferenceSystem q) :
    (β_ A B).hom.val = Finsupp.single (0 : ℤ)
      (TauCeti.finMulCommEquiv :
        Fin (A.size * B.size) ≃ Fin (B.size * A.size)).symm.toPEquiv.toMatrix := (rfl)
@[simp] theorem braiding_inv_val (A B : ConstantDifferenceSystem q) :
    (β_ A B).inv.val = Finsupp.single (0 : ℤ)
      (TauCeti.finMulCommEquiv :
        Fin (A.size * B.size) ≃ Fin (B.size * A.size)).toPEquiv.toMatrix := (rfl)

instance : SymmetricCategory (ConstantDifferenceSystem q) where
  symmetry _ _ := hom_ext <| by
    simp only [comp_val, id_val, braiding_hom_val, Finsupp.laurentMatrixMul_single_single,
      add_zero, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
    congr 1; ext x j
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp [TauCeti.finMulCommEquiv_symm, Matrix.one_apply]

end Monoidal

end ConstantDifferenceSystem

end TauCeti
