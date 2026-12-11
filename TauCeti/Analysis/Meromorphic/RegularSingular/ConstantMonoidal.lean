/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.Analysis.Meromorphic.RegularSingular.ConstantCategory
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker

/-!
# Symmetric monoidal structure on constant q-difference systems

Kronecker tensor products of invertible matrices and of finitely supported Laurent matrix
intertwiners endow `ConstantDifferenceSystem q` with a symmetric monoidal category structure for
which the realization functor `ConstantDifferenceSystem.toRegularSingular q` is strong monoidal
and braided, and hence for `‖q‖ < 1` the quasi-inverse of `ConstantDifferenceSystem.equivalence`
is strong monoidal.

## Main declarations

* `TauCeti.ConstantDifferenceSystem.kroneckerSystem`,
  `TauCeti.ConstantDifferenceSystem.kroneckerHom`: Kronecker tensor products of constant
  `q`-difference systems and finite-Laurent morphisms.
* `TauCeti.ConstantDifferenceSystem.inducingFunctorData`: compatibility of `toRegularSingular q`
  with the induced monoidal structure on `ConstantDifferenceSystem q`.
* `TauCeti.ConstantDifferenceSystem.swapIso`,
  `TauCeti.ConstantDifferenceSystem.braiding_toRegularSingular_compat`: the symmetry isomorphism
  and braided structure for `ConstantDifferenceSystem q`.
* `TauCeti.ConstantDifferenceSystem.inverseMonoidal`: strong monoidality of the quasi-inverse
  equivalence for `‖q‖ < 1`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Module Matrix MonoidalCategory
open TauCeti.FrobeniusModuleCat
open scoped Kronecker ModuleCat.Algebra

namespace TauCeti

open holomorphicStructureSheaf meromorphicGerms

/-- Kronecker product of finitely supported Laurent matrix families. -/
def laurentKronecker {m₁ n₁ m₂ n₂ : Type*}
    (F : ℤ →₀ Matrix m₁ n₁ ℂ) (G : ℤ →₀ Matrix m₂ n₂ ℂ) :
    ℤ →₀ Matrix (m₁ × m₂) (n₁ × n₂) ℂ :=
  F.sum fun i A ↦ G.sum fun j B ↦ Finsupp.single (i + j) (A ⊗ₖ B)

private theorem matrixOfLaurentCoeffs_laurentKronecker {m₁ n₁ m₂ n₂ : Type*}
    (F : ℤ →₀ Matrix m₁ n₁ ℂ) (G : ℤ →₀ Matrix m₂ n₂ ℂ) :
    matrixOfLaurentCoeffs (laurentKronecker F G) =
      matrixOfLaurentCoeffs F ⊗ₖ matrixOfLaurentCoeffs G := by
  classical
  rw [laurentKronecker, Finsupp.sum, map_sum]
  simp only [Finsupp.sum, map_sum, matrixOfLaurentCoeffs_single,
    _root_.zpow_add₀ (coordinate_ne_zero (0 : ℂ)), mul_smul]
  rw [matrixOfLaurentCoeffs_eq_sum F, matrixOfLaurentCoeffs_eq_sum G]
  apply Matrix.ext
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul]
  ring

private theorem laurentKronecker_intertwines {q : ℂˣ} {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℂ} {B₁ : Matrix m₁ m₁ ℂ} {A₂ : Matrix n₂ n₂ ℂ} {B₂ : Matrix m₂ m₂ ℂ}
    {F : ℤ →₀ Matrix m₁ n₁ ℂ} {G : ℤ →₀ Matrix m₂ n₂ ℂ}
    (hF : F ∈ horizontalLaurentSubmodule q A₁ B₁)
    (hG : G ∈ horizontalLaurentSubmodule q A₂ B₂) :
    laurentKronecker F G ∈ horizontalLaurentSubmodule q (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  rw [mem_horizontalLaurentSubmodule]
  intro k
  rw [← meromorphicLaurentCoeff_matrixOfLaurentCoeffs (laurentKronecker F G) k]
  refine (horizontal_iff_forall_meromorphicLaurentCoeff q (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) _).mp ?_ k
  rw [matrixOfLaurentCoeffs_laurentKronecker]
  have hkr : ∀ (M₁ : Matrix m₁ n₁ (meromorphicGerms ℂ 0))
      (M₂ : Matrix m₂ n₂ (meromorphicGerms ℂ 0)),
      (M₁ ⊗ₖ M₂).map ⇑(meromorphicGerms.rescale q) =
        M₁.map ⇑(meromorphicGerms.rescale q) ⊗ₖ M₂.map ⇑(meromorphicGerms.rescale q) := by
    intro M₁ M₂
    apply Matrix.ext
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.kroneckerMap_apply]
  have hkrA : (A₁ ⊗ₖ A₂).map (algebraMap ℂ (meromorphicGerms ℂ 0)) =
      A₁.map (algebraMap ℂ _) ⊗ₖ A₂.map (algebraMap ℂ _) := by
    apply Matrix.ext; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]
  have hkrB : (B₁ ⊗ₖ B₂).map (algebraMap ℂ (meromorphicGerms ℂ 0)) =
      B₁.map (algebraMap ℂ _) ⊗ₖ B₂.map (algebraMap ℂ _) := by
    apply Matrix.ext; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]
  rw [hkr, hkrA, hkrB, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hF' : (matrixOfLaurentCoeffs F).map (meromorphicGerms.rescale q) *
      A₁.map (algebraMap ℂ _) =
      B₁.map (algebraMap ℂ _) * matrixOfLaurentCoeffs F :=
    (horizontal_iff_forall_meromorphicLaurentCoeff q A₁ B₁ _).mpr fun j ↦ by
      rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
      exact (mem_horizontalLaurentSubmodule q A₁ B₁ F).mp hF j
  have hG' : (matrixOfLaurentCoeffs G).map (meromorphicGerms.rescale q) *
      A₂.map (algebraMap ℂ _) =
      B₂.map (algebraMap ℂ _) * matrixOfLaurentCoeffs G :=
    (horizontal_iff_forall_meromorphicLaurentCoeff q A₂ B₂ _).mpr fun j ↦ by
      rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
      exact (mem_horizontalLaurentSubmodule q A₂ B₂ G).mp hG j
  rw [hF', hG']

namespace ConstantDifferenceSystem

section Monoidal

/-- Kronecker tensor product of two constant `q`-difference systems. -/
@[expose] def kroneckerSystem (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    ConstantDifferenceSystem q :=
  ⟨A.size * B.size,
    Units.map (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMonoidHom (A.matrix.kronecker B.matrix)⟩

private theorem kroneckerHom_spec {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (k : ℤ) :
    (q : ℂ) ^ k •
        (((laurentKronecker f.val g.val).mapRange
            (Matrix.reindex finProdFinEquiv finProdFinEquiv)
            (Matrix.ext fun _ _ ↦ rfl)) k *
          (A₁.matrix.val ⊗ₖ A₂.matrix.val).reindex finProdFinEquiv finProdFinEquiv) =
      (B₁.matrix.val ⊗ₖ B₂.matrix.val).reindex finProdFinEquiv finProdFinEquiv *
        ((laurentKronecker f.val g.val).mapRange
            (Matrix.reindex finProdFinEquiv finProdFinEquiv)
            (Matrix.ext fun _ _ ↦ rfl)) k := by
  have hk := (mem_horizontalLaurentSubmodule q (A₁.matrix.val ⊗ₖ A₂.matrix.val)
    (B₁.matrix.val ⊗ₖ B₂.matrix.val) _).mp (laurentKronecker_intertwines f.property g.property) k
  rw [Finsupp.mapRange_apply]
  ext i j
  have hijk := congrArg (fun M ↦ M (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)) hk
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    smul_eq_mul] at hijk ⊢
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun x ↦
      (laurentKronecker f.val g.val k) (finProdFinEquiv.symm i) x *
        (A₁.matrix.val ⊗ₖ A₂.matrix.val) x (finProdFinEquiv.symm j)) (fun _ ↦ rfl),
    Fintype.sum_equiv finProdFinEquiv.symm _ (fun x ↦
      (B₁.matrix.val ⊗ₖ B₂.matrix.val) (finProdFinEquiv.symm i) x *
        (laurentKronecker f.val g.val k) x (finProdFinEquiv.symm j)) (fun _ ↦ rfl)]
  exact hijk

/-- Kronecker product of morphisms of constant `q`-difference systems. -/
def kroneckerHom {q : ℂˣ} {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) : kroneckerSystem q A₁ A₂ ⟶ kroneckerSystem q B₁ B₂ :=
  homMk ((laurentKronecker f.val g.val).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
      (Matrix.ext fun _ _ ↦ rfl)) fun k ↦ kroneckerHom_spec f g k

@[simp] private theorem matrixOfLaurentCoeffs_kroneckerHom {q : ℂˣ}
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    matrixOfLaurentCoeffs (kroneckerHom f g).val =
      (matrixOfLaurentCoeffs f.val ⊗ₖ matrixOfLaurentCoeffs g.val).reindex
        finProdFinEquiv finProdFinEquiv := by
  classical
  have hzero : Matrix.reindex finProdFinEquiv finProdFinEquiv
      (0 : Matrix (Fin B₁.size × Fin B₂.size) (Fin A₁.size × Fin A₂.size) ℂ) = 0 :=
    Matrix.ext fun _ _ ↦ rfl
  apply Matrix.ext
  intro i j
  have hk : (kroneckerHom f g).val =
      (laurentKronecker f.val g.val).mapRange (Matrix.reindex finProdFinEquiv finProdFinEquiv)
        hzero := by
    dsimp only [kroneckerHom]
    exact homMk_val _ _
  let i' : Fin (B₁.size * B₂.size) := i
  let j' : Fin (A₁.size * A₂.size) := j
  have h1 : matrixOfLaurentCoeffs ((laurentKronecker f.val g.val).mapRange
      (Matrix.reindex finProdFinEquiv finProdFinEquiv) hzero) i' j' =
      ((matrixOfLaurentCoeffs f.val ⊗ₖ matrixOfLaurentCoeffs g.val).reindex
        finProdFinEquiv finProdFinEquiv) i' j' := by
    rw [← matrixOfLaurentCoeffs_laurentKronecker f.val g.val,
      matrixOfLaurentCoeffs_eq_sum ((laurentKronecker f.val g.val).mapRange _ hzero),
      matrixOfLaurentCoeffs_eq_sum (laurentKronecker f.val g.val)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    rw [Finsupp.support_mapRange_of_injective hzero _
      (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Finsupp.mapRange_apply, Matrix.reindex_apply]
  exact (congrArg (fun M ↦ matrixOfLaurentCoeffs M i' j') hk).trans h1

private theorem finProdFinEquiv_assoc (m n l : ℕ) (a : Fin m) (b : Fin n) (c : Fin l) :
    finCongr (Nat.mul_assoc m n l) (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
  ext
  simp [finProdFinEquiv]
  ring

private theorem finProdFinEquiv_zero_left (n : ℕ) (a : Fin n) :
    finCongr (Nat.one_mul n) (finProdFinEquiv ((0 : Fin 1), a)) = a := by
  ext
  simp [finProdFinEquiv]

private theorem finProdFinEquiv_zero_right (n : ℕ) (a : Fin n) :
    finCongr (Nat.mul_one n) (finProdFinEquiv (a, (0 : Fin 1))) = a := by
  ext
  simp [finProdFinEquiv]

private theorem kronecker_assoc_reindex (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin l) (Fin l) ℂ) :
    (A ⊗ₖ ((B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv)).reindex
        finProdFinEquiv finProdFinEquiv =
      ((((A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv) ⊗ₖ C).reindex
          finProdFinEquiv finProdFinEquiv).reindex
        (finCongr (Nat.mul_assoc m n l)) (finCongr (Nat.mul_assoc m n l)) := by
  ext i j
  rcases hi1 : finProdFinEquiv.symm i with ⟨a, bc⟩
  rcases hi2 : finProdFinEquiv.symm bc with ⟨b, c⟩
  rcases hj1 : finProdFinEquiv.symm j with ⟨a', bc'⟩
  rcases hj2 : finProdFinEquiv.symm bc' with ⟨b', c'⟩
  have hi : i = finProdFinEquiv (a, finProdFinEquiv (b, c)) := by
    rw [← hi2, Equiv.apply_symm_apply, ← hi1, Equiv.apply_symm_apply]
  have hj : j = finProdFinEquiv (a', finProdFinEquiv (b', c')) := by
    rw [← hj2, Equiv.apply_symm_apply, ← hj1, Equiv.apply_symm_apply]
  rw [hi, hj]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv_assoc, ← finProdFinEquiv_assoc]
  simp only [Equiv.symm_apply_apply, mul_assoc]

private theorem kronecker_one_left_reindex (B : Matrix (Fin n) (Fin n) ℂ) :
    B = (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv).reindex
      (finCongr (Nat.one_mul n)) (finCongr (Nat.one_mul n)) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finCongr (Nat.one_mul n)).symm i = finProdFinEquiv ((0 : Fin 1), i) :=
    (Equiv.symm_apply_eq _).mpr (finProdFinEquiv_zero_left n i).symm
  have h2 : (finCongr (Nat.one_mul n)).symm j = finProdFinEquiv ((0 : Fin 1), j) :=
    (Equiv.symm_apply_eq _).mpr (finProdFinEquiv_zero_left n j).symm
  rw [h1, h2]
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

private theorem kronecker_one_right_reindex (A : Matrix (Fin m) (Fin m) ℂ) :
    A = ((A ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)).reindex finProdFinEquiv finProdFinEquiv).reindex
      (finCongr (Nat.mul_one m)) (finCongr (Nat.mul_one m)) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (finCongr (Nat.mul_one m)).symm i = finProdFinEquiv (i, (0 : Fin 1)) :=
    (Equiv.symm_apply_eq _).mpr (finProdFinEquiv_zero_right m i).symm
  have h2 : (finCongr (Nat.mul_one m)).symm j = finProdFinEquiv (j, (0 : Fin 1)) :=
    (Equiv.symm_apply_eq _).mpr (finProdFinEquiv_zero_right m j).symm
  rw [h1, h2]
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

/-- Index equivalence for swapping the factors of a Kronecker tensor product. -/
def swapEquiv (m n : ℕ) : Fin (m * n) ≃ Fin (n * m) :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv

private theorem kronecker_swap_reindex (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ((B ⊗ₖ A).reindex finProdFinEquiv finProdFinEquiv) =
      ((A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv).reindex
        (swapEquiv m n) (swapEquiv m n) := by
  ext i j
  rcases hi0 : finProdFinEquiv.symm i with ⟨b, a⟩
  rcases hj0 : finProdFinEquiv.symm j with ⟨b', a'⟩
  have hi : i = finProdFinEquiv (b, a) := by rw [← hi0, Equiv.apply_symm_apply]
  have hj : j = finProdFinEquiv (b', a') := by rw [← hj0, Equiv.apply_symm_apply]
  rw [hi, hj]
  simp only [swapEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.fst_swap, Prod.snd_swap, Matrix.kroneckerMap_apply, mul_comm]

instance (q : ℂˣ) : MonoidalCategoryStruct (ConstantDifferenceSystem q) where
  tensorObj A B := kroneckerSystem q A B
  whiskerLeft X {_ _} g := kroneckerHom (𝟙 X) g
  whiskerRight f Y := kroneckerHom f (𝟙 Y)
  tensorHom f g := kroneckerHom f g
  tensorUnit := ⟨1, 1⟩
  associator A B C := ofPermIso (finCongr (Nat.mul_assoc A.size B.size C.size))
    (by exact kronecker_assoc_reindex A.matrix.val B.matrix.val C.matrix.val)
  leftUnitor A := ofPermIso (finCongr (Nat.one_mul A.size))
    (by exact kronecker_one_left_reindex A.matrix.val)
  rightUnitor A := ofPermIso (finCongr (Nat.mul_one A.size))
    (by exact kronecker_one_right_reindex A.matrix.val)

private def unitFin1Equiv : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := (Fin.eq_zero i).symm

private noncomputable def stdBasis (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size) (meromorphicGerms ℂ 0) ((toRegularSingular q).obj A).obj.carrier :=
  Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size)

private noncomputable def unitBasis (q : ℂˣ) :
    Module.Basis Unit (meromorphicGerms ℂ 0)
      (𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier :=
  Module.Basis.singleton Unit (meromorphicGerms ℂ 0)

private noncomputable def tensorBasis {q : ℂˣ} (A B : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size × Fin B.size) (meromorphicGerms ℂ 0)
      ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier :=
  (stdBasis q A).tensorProduct (stdBasis q B)

private noncomputable def tripleTensorBasis {q : ℂˣ} (A B C : ConstantDifferenceSystem q) :
    Module.Basis ((Fin A.size × Fin B.size) × Fin C.size) (meromorphicGerms ℂ 0)
      (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B) ⊗
        (toRegularSingular q).obj C).obj.carrier :=
  (tensorBasis A B).tensorProduct (stdBasis q C)

private noncomputable def leftUnitTensorBasis {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Module.Basis (Unit × Fin A.size) (meromorphicGerms ℂ 0)
      (𝟙_ (isRegularSingular q).FullSubcategory ⊗ (toRegularSingular q).obj A).obj.carrier :=
  (unitBasis q).tensorProduct (stdBasis q A)

private noncomputable def rightUnitTensorBasis {q : ℂˣ} (A : ConstantDifferenceSystem q) :
    Module.Basis (Fin A.size × Unit) (meromorphicGerms ℂ 0)
      ((toRegularSingular q).obj A ⊗ 𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier :=
  (stdBasis q A).tensorProduct (unitBasis q)

private noncomputable def tmulC {X Y : (isRegularSingular q).FullSubcategory}
    (x : X.obj.carrier) (y : Y.obj.carrier) : (X ⊗ Y).obj.carrier :=
  x ⊗ₜ[meromorphicGerms ℂ 0] y

private def assocEquiv (A B C : ConstantDifferenceSystem q) :
    Fin ((A ⊗ B) ⊗ C).size ≃ Fin (A ⊗ (B ⊗ C)).size :=
  finCongr (Nat.mul_assoc A.size B.size C.size)

private def leftUnitEquiv (A : ConstantDifferenceSystem q) :
    Fin (𝟙_ (ConstantDifferenceSystem q) ⊗ A).size ≃ Fin A.size :=
  finCongr (Nat.one_mul A.size)

private def rightUnitEquiv (A : ConstantDifferenceSystem q) :
    Fin (A ⊗ 𝟙_ (ConstantDifferenceSystem q)).size ≃ Fin A.size :=
  finCongr (Nat.mul_one A.size)

private def tensorProdEquiv (A B : ConstantDifferenceSystem q) :
    Fin A.size × Fin B.size ≃ Fin (A ⊗ B).size :=
  finProdFinEquiv

private theorem tensorBasis_apply {q : ℂˣ} (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    tensorBasis A B (a, b) = tmulC (stdBasis q A a) (stdBasis q B b) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem tripleTensorBasis_apply {q : ℂˣ} (A B C : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) (c : Fin C.size) :
    tripleTensorBasis A B C ((a, b), c) =
      tmulC (tmulC (stdBasis q A a) (stdBasis q B b)) (stdBasis q C c) :=
  (Basis.tensorProduct_apply (tensorBasis A B) (stdBasis q C) (a, b) c).trans
    (congrArg (fun u ↦ tmulC u (stdBasis q C c)) (tensorBasis_apply A B a b))

private theorem leftUnitTensorBasis_apply {q : ℂˣ} (A : ConstantDifferenceSystem q)
    (a : Fin A.size) :
    leftUnitTensorBasis A ((), a) = tmulC (unitBasis q ()) (stdBasis q A a) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem rightUnitTensorBasis_apply {q : ℂˣ} (A : ConstantDifferenceSystem q)
    (a : Fin A.size) :
    rightUnitTensorBasis A (a, ()) = tmulC (stdBasis q A a) (unitBasis q ()) :=
  Basis.tensorProduct_apply _ _ _ _

private theorem whiskerRight_tmulC {X X' Y : (isRegularSingular q).FullSubcategory}
    (f : X ⟶ X') (x : X.obj.carrier) (y : Y.obj.carrier) :
    (f ▷ Y).hom.hom.f.hom (tmulC x y) = tmulC (f.hom.hom.f.hom x) y := by
  change ((f.hom ▷ Y.obj).hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y)) = _
  rw [FrobeniusModuleCat.whiskerRight_hom_f]
  exact ModuleCat.MonoidalCategory.whiskerRight_apply f.hom.hom.f Y.obj.carrier x y

private theorem whiskerLeft_tmulC (X : (isRegularSingular q).FullSubcategory)
    {Y Y' : (isRegularSingular q).FullSubcategory} (g : Y ⟶ Y')
    (x : X.obj.carrier) (y : Y.obj.carrier) :
    (X ◁ g).hom.hom.f.hom (tmulC x y) = tmulC x (g.hom.hom.f.hom y) := by
  change ((X.obj ◁ g.hom).hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y)) = _
  rw [FrobeniusModuleCat.whiskerLeft_hom_f]
  exact ModuleCat.MonoidalCategory.whiskerLeft_apply X.obj.carrier g.hom.hom.f x y

private theorem associator_tmulC (X Y Z : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) (y : Y.obj.carrier) (z : Z.obj.carrier) :
    (α_ X Y Z).hom.hom.hom.f.hom (tmulC (tmulC x y) z) = tmulC x (tmulC y z) := by
  change (α_ X.obj Y.obj Z.obj).hom.hom.f.hom
    ((x ⊗ₜ[meromorphicGerms ℂ 0] y) ⊗ₜ[meromorphicGerms ℂ 0] z) = _
  rw [FrobeniusModuleCat.associator_hom_hom_f]
  rfl

private theorem leftUnitor_tmulC (X : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) :
    (λ_ X).hom.hom.hom.f.hom (tmulC (unitBasis q ()) x) = x := by
  let u : meromorphicGerms ℂ 0 := 1
  have hu : unitBasis q () = u := by
    change Module.Basis.singleton Unit (meromorphicGerms ℂ 0) () = 1
    simp
  change (λ_ X.obj).hom.hom.f.hom (unitBasis q () ⊗ₜ[meromorphicGerms ℂ 0] x) = _
  rw [FrobeniusModuleCat.leftUnitor_hom_hom_f, hu]
  exact (ModuleCat.MonoidalCategory.leftUnitor_hom_apply u x).trans
    (one_smul (meromorphicGerms ℂ 0) x)

private theorem rightUnitor_tmulC (X : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) :
    (ρ_ X).hom.hom.hom.f.hom (tmulC x (unitBasis q ())) = x := by
  let u : meromorphicGerms ℂ 0 := 1
  have hu : unitBasis q () = u := by
    change Module.Basis.singleton Unit (meromorphicGerms ℂ 0) () = 1
    simp
  change (ρ_ X.obj).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] unitBasis q ()) = _
  rw [FrobeniusModuleCat.rightUnitor_hom_hom_f, hu]
  exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply x u).trans
    (one_smul (meromorphicGerms ℂ 0) x)

private theorem braiding_tmulC (X Y : (isRegularSingular q).FullSubcategory)
    (x : X.obj.carrier) (y : Y.obj.carrier) :
    (β_ X Y).hom.hom.hom.f.hom (tmulC x y) = tmulC y x := by
  change (β_ X.obj Y.obj).hom.hom.f.hom (x ⊗ₜ[meromorphicGerms ℂ 0] y) = _
  rw [FrobeniusModuleCat.braiding_hom_hom_f]
  exact ModuleCat.MonoidalCategory.braiding_hom_apply x y

private theorem tensorUnitIso_frobenius (q : ℂˣ)
    (x : (𝟙_ (isRegularSingular q).FullSubcategory).obj.carrier) :
    let e := (unitBasis q).equiv (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
      (unitFin1Equiv : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
    e ((𝟙_ (isRegularSingular q).FullSubcategory).obj.frobenius x) =
      ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius (e x) := by
  let b0 := unitBasis q
  let b1 := stdBasis q (𝟙_ (ConstantDifferenceSystem q))
  let e := b0.equiv b1 (unitFin1Equiv : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
  let r : meromorphicGerms ℂ 0 := x
  have hfr : (𝟙_ (isRegularSingular q).FullSubcategory).obj.frobenius x =
      (𝟙_ (FrobeniusModuleCat (meromorphicGerms.rescale q).toRingEquiv.toRingHom)).frobenius r :=
    rfl
  rw [hfr, FrobeniusModuleCat.tensorUnit_frobenius_apply]
  have hx : x = r • b0 () := by
    change r = r • Module.Basis.singleton Unit (meromorphicGerms ℂ 0) ()
    simp
  have hxσ : (meromorphicGerms.rescale q) r = (meromorphicGerms.rescale q) r • b0 () := by
    change (meromorphicGerms.rescale q) r =
      (meromorphicGerms.rescale q) r • Module.Basis.singleton Unit (meromorphicGerms ℂ 0) ()
    simp
  have h1 : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
      (b1 0) = b1 0 := by
    rw [FrobeniusModuleCat.frobenius_basis _ b1 0]
    have hsys : ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.systemMatrix b1 =
        1 := by
      change (MatrixDifferenceSystem.ofConstant q
        (𝟙_ (ConstantDifferenceSystem q)).matrix).toFrobeniusModule.systemMatrix
        (Pi.basisFun (meromorphicGerms ℂ 0) _) = 1
      rw [MatrixDifferenceSystem.systemMatrix_toFrobeniusModule]
      apply Units.ext; apply Matrix.ext; intro i j
      simp [MonoidalCategoryStruct.tensorUnit, MatrixDifferenceSystem.ofConstant]; rfl
    rw [hsys]; simp [Matrix.one_apply]
  have he : e (b0 ()) = b1 0 := by dsimp [e]; simp [unitFin1Equiv]
  calc
    e ((meromorphicGerms.rescale q) r)
      = e ((meromorphicGerms.rescale q) r • b0 ()) := by rw [← hxσ]
    _ = (meromorphicGerms.rescale q) r • e (b0 ()) := map_smul e _ _
    _ = (meromorphicGerms.rescale q) r •
        ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
          (e (b0 ())) := by rw [he, h1]
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
        (r • e (b0 ())) := (map_smulₛₗ _ r (e (b0 ()))).symm
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius
        (e (r • b0 ())) := by rw [← map_smul e r (b0 ())]
    _ = ((toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q))).obj.frobenius (e x) := by
      rw [← hx]

private def tensorUnitIso (q : ℂˣ) :
    𝟙_ (isRegularSingular q).FullSubcategory ≅
      (toRegularSingular q).obj (𝟙_ (ConstantDifferenceSystem q)) :=
  let e := (unitBasis q).equiv (stdBasis q (𝟙_ (ConstantDifferenceSystem q)))
    (unitFin1Equiv : Unit ≃ Fin (𝟙_ (ConstantDifferenceSystem q)).size)
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMkOfFrobenius e.toModuleIso
    fun x ↦ tensorUnitIso_frobenius q x)

private theorem stdBasis_systemMatrix (q : ℂˣ) (X : ConstantDifferenceSystem q) :
    ((toRegularSingular q).obj X).obj.systemMatrix (stdBasis q X) =
      (MatrixDifferenceSystem.ofConstant q X.matrix).matrix := by
  change (MatrixDifferenceSystem.ofConstant q X.matrix).toFrobeniusModule.systemMatrix
    (Pi.basisFun (meromorphicGerms ℂ 0) _) = _
  exact MatrixDifferenceSystem.systemMatrix_toFrobeniusModule _

private theorem stdBasis_inv_systemMatrix_const (q : ℂˣ) (X : ConstantDifferenceSystem q)
    (i j : Fin X.size) :
    ((((toRegularSingular q).obj X).obj.systemMatrix (stdBasis q X))⁻¹).val i j =
      algebraMap ℂ (meromorphicGerms ℂ 0) ((X.matrix⁻¹).val i j) := by
  rw [stdBasis_systemMatrix]
  simp [MatrixDifferenceSystem.ofConstant, ← map_inv, Matrix.GeneralLinearGroup.map_apply]

private theorem stdBasis_inv_systemMatrix_kronecker (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a' a : Fin A.size) (b' b : Fin B.size) :
    ((((toRegularSingular q).obj (A ⊗ B)).obj.systemMatrix
        (stdBasis q (A ⊗ B)))⁻¹).val (tensorProdEquiv A B (a', b')) (tensorProdEquiv A B (a, b)) =
      algebraMap ℂ (meromorphicGerms ℂ 0) ((A.matrix⁻¹).val a' a * (B.matrix⁻¹).val b' b) := by
  let G := Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0))
    (Units.map (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMonoidHom
      (A.matrix.kronecker B.matrix))
  have hst : ((((toRegularSingular q).obj (A ⊗ B)).obj.systemMatrix
      (stdBasis q (A ⊗ B)))⁻¹).val (tensorProdEquiv A B (a', b'))
      (tensorProdEquiv A B (a, b)) =
      (G⁻¹).val (finProdFinEquiv (a', b')) (finProdFinEquiv (a, b)) := by
    rw [stdBasis_systemMatrix]; rfl
  have hGinv : G⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0))
      (Units.map (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMonoidHom
        (A.matrix.kronecker B.matrix)⁻¹) := by
    dsimp only [G]
    rw [← map_inv (Matrix.GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0))),
      ← map_inv (Units.map (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMonoidHom)]
  have hre : (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMonoidHom
      ((A.matrix.kronecker B.matrix)⁻¹).val (finProdFinEquiv (a', b'))
      (finProdFinEquiv (a, b)) = (A.matrix⁻¹).val a' a * (B.matrix⁻¹).val b' b := by
    change (Matrix.reindex finProdFinEquiv finProdFinEquiv
      ((A.matrix⁻¹).val ⊗ₖ (B.matrix⁻¹).val))
      (finProdFinEquiv (a', b')) (finProdFinEquiv (a, b)) = _
    simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]
  rw [hst, hGinv, Matrix.GeneralLinearGroup.map_apply, Units.coe_map]
  exact congrArg (algebraMap ℂ (meromorphicGerms ℂ 0)) hre

private theorem tensorObjIso_frobenius_basis (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    let bAB := stdBasis q (A ⊗ B)
    let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
    let M := ((toRegularSingular q).obj A).obj
    let N := ((toRegularSingular q).obj B).obj
    let P := ((toRegularSingular q).obj (A ⊗ B)).obj
    e ((M ⊗ N).frobenius (tensorBasis A B (a, b))) = P.frobenius (e (tensorBasis A B (a, b))) := by
  intro bAB e M N P
  let bA := stdBasis q A
  let bB := stdBasis q B
  have hE : ∀ a' b', e (bA a' ⊗ₜ[meromorphicGerms ℂ 0] bB b') =
      bAB (tensorProdEquiv A B (a', b')) := fun a' b' ↦
    (congrArg e (Basis.tensorProduct_apply bA bB a' b').symm).trans (Basis.equiv_apply _ _ _ _)
  rw [tensorBasis_apply A B a b]
  change e ((M ⊗ N).frobenius (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b)) =
    P.frobenius (e (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b))
  rw [hE a b, FrobeniusModuleCat.frobenius_basis P bAB,
    FrobeniusModuleCat.tensor_frobenius_tmul, FrobeniusModuleCat.frobenius_basis M bA a,
    FrobeniusModuleCat.frobenius_basis N bB b]
  have hsum : (∑ x, ((M.systemMatrix bA)⁻¹).val x a • bA x) ⊗ₜ[meromorphicGerms ℂ 0]
      (∑ x, ((N.systemMatrix bB)⁻¹).val x b • bB x) =
      ∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          (bA p.1 ⊗ₜ[meromorphicGerms ℂ 0] bB p.2) := by
    rw [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm]
  have hmap : e (∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          (bA p.1 ⊗ₜ[meromorphicGerms ℂ 0] bB p.2)) =
      ∑ p : Fin A.size × Fin B.size,
        (((M.systemMatrix bA)⁻¹).val p.1 a * ((N.systemMatrix bB)⁻¹).val p.2 b) •
          bAB (tensorProdEquiv A B p) :=
    (map_sum e _ Finset.univ).trans (Finset.sum_congr rfl fun p _ ↦
      (map_smul e _ _).trans (congrArg _ (hE p.1 p.2)))
  change e ((∑ x, _) ⊗ₜ[meromorphicGerms ℂ 0] (∑ x, _)) = _
  rw [hsum]
  refine hmap.trans (Fintype.sum_equiv (tensorProdEquiv A B) _ _ fun ⟨a', b'⟩ ↦ ?_)
  dsimp only
  refine congrArg (fun c : meromorphicGerms ℂ 0 ↦ c • bAB (tensorProdEquiv A B (a', b'))) ?_
  rw [stdBasis_inv_systemMatrix_const q A a' a, stdBasis_inv_systemMatrix_const q B b' b,
    stdBasis_inv_systemMatrix_kronecker q A B a' a b' b, map_mul]

private theorem tensorObjIso_frobenius (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (m : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier) :
    let bAB := stdBasis q (A ⊗ B)
    let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
    e (((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.frobenius m) =
      ((toRegularSingular q).obj (A ⊗ B)).obj.frobenius (e m) := by
  intro bAB e
  let P := ((toRegularSingular q).obj (A ⊗ B)).obj
  let M := ((toRegularSingular q).obj A).obj
  let N := ((toRegularSingular q).obj B).obj
  change e ((M ⊗ N).frobenius m) = P.frobenius (e m)
  rw [← (tensorBasis A B).sum_repr m]
  rw [map_sum (M ⊗ N).frobenius, map_sum e, map_sum e, map_sum P.frobenius]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨a, b⟩
  rw [map_smulₛₗ (M ⊗ N).frobenius, map_smul e, map_smul e, map_smulₛₗ P.frobenius,
    tensorObjIso_frobenius_basis q A B a b]

private def tensorObjIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    (toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B ≅
      (toRegularSingular q).obj (A ⊗ B) :=
  let bAB := stdBasis q (A ⊗ B)
  let e := (tensorBasis A B).equiv bAB (tensorProdEquiv A B)
  ObjectProperty.isoMk _ (FrobeniusModuleCat.isoMkOfFrobenius e.toModuleIso
    fun m ↦ by exact tensorObjIso_frobenius q A B m)

private theorem tensorObjIso_hom_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (m : ((toRegularSingular q).obj A ⊗ (toRegularSingular q).obj B).obj.carrier) :
    (tensorObjIso q A B).hom.hom.hom.f.hom m =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)) m := by
  have hf : (tensorObjIso q A B).hom.hom.hom.f =
      ((tensorBasis A B).equiv (stdBasis q (A ⊗ B)) (tensorProdEquiv A B)).toModuleIso.hom :=
    FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _
  rw [hf]
  rfl

private theorem tensorUnitIso_hom_basis (q : ℂˣ) :
    (tensorUnitIso q).hom.hom.hom.f.hom (unitBasis q ()) =
      stdBasis q (𝟙_ (ConstantDifferenceSystem q)) 0 := by
  simp only [tensorUnitIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  simp [unitFin1Equiv]

private theorem tensorObjIso_hom_tmul_apply (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (v : ((toRegularSingular q).obj A).obj.carrier)
    (w : ((toRegularSingular q).obj B).obj.carrier)
    (i : Fin A.size) (j : Fin B.size) :
    let v' : Fin A.size → meromorphicGerms ℂ 0 := v
    let w' : Fin B.size → meromorphicGerms ℂ 0 := w
    let res : Fin (A ⊗ B).size → meromorphicGerms ℂ 0 :=
      (tensorObjIso q A B).hom.hom.hom.f.hom (tmulC v w)
    res (tensorProdEquiv A B (i, j)) = v' i * w' j := by
  intro v' w' res
  let bA := stdBasis q A
  let bB := stdBasis q B
  let bAB := stdBasis q (A ⊗ B)
  let vF : Fin A.size → meromorphicGerms ℂ 0 := v
  let wF : Fin B.size → meromorphicGerms ℂ 0 := w
  have hv : v' = ∑ a, v' a • bA a := (bA.sum_equivFun vF).symm
  have hw : w' = ∑ b, w' b • bB b := (bB.sum_equivFun wF).symm
  have hE : ∀ a b, ((bA.tensorProduct bB).equiv bAB (tensorProdEquiv A B))
      (bA a ⊗ₜ[meromorphicGerms ℂ 0] bB b) = bAB (tensorProdEquiv A B (a, b)) :=
    fun a b ↦ by rw [← Basis.tensorProduct_apply]; exact Basis.equiv_apply _ _ _ _
  have he : ∀ z, res z = ((tensorBasis A B).equiv bAB (tensorProdEquiv A B)) (tmulC v w) z :=
    fun z ↦ congrFun (tensorObjIso_hom_apply q A B (tmulC v w)) z
  rw [he]
  change ((bA.tensorProduct bB).equiv bAB (tensorProdEquiv A B)) (v' ⊗ₜ w')
    (tensorProdEquiv A B (i, j)) = v' i * w' j
  conv_lhs => rw [hv, hw, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    smul_smul, map_smul, hE]
  change (∑ x, ∑ x_1, (w' x_1 * v' x) •
      Pi.basisFun (meromorphicGerms ℂ 0) (Fin (A ⊗ B).size) (tensorProdEquiv A B (x, x_1)))
      (tensorProdEquiv A B (i, j)) = v' i * w' j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [mul_comm]

private theorem tensorObjIso_hom_tmul_basis (q : ℂˣ) (A B : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) :
    (tensorObjIso q A B).hom.hom.hom.f.hom (tmulC (stdBasis q A a) (stdBasis q B b)) =
      stdBasis q (A ⊗ B) (tensorProdEquiv A B (a, b)) := by
  rw [← tensorBasis_apply A B a b, tensorObjIso_hom_apply, Basis.equiv_apply]

private theorem ofPermIso_hom_basis (q : ℂˣ) {A B : ConstantDifferenceSystem q}
    (e : Fin A.size ≃ Fin B.size) (h : B.matrix.val = A.matrix.val.reindex e e)
    (a : Fin A.size) :
    ((toRegularSingular q).map (ofPermIso e h).hom).hom.hom.f.hom (stdBasis q A a) =
      stdBasis q B (e a) := by
  funext j
  let j' : Fin B.size := j
  change ((toRegularSingular q).map (ofPermIso e h).hom).hom.hom.f.hom
      (Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) a) j' =
    Pi.basisFun (meromorphicGerms ℂ 0) (Fin B.size) (e a) j'
  rw [toRegularSingular_map_apply (ofPermIso e h).hom
    (Pi.basisFun (meromorphicGerms ℂ 0) (Fin A.size) a) j']
  simp only [ofPermIso_hom_val, matrixOfLaurentCoeffs_single, zpow_zero, one_smul,
    Pi.basisFun_apply, Matrix.mulVec, _root_.dotProduct_single, mul_one,
    Matrix.map_apply, equivMatrix_apply, Pi.single_apply, apply_ite, map_one, map_zero]
  by_cases hja : j' = e a
  · simp [hja]
  · simp [hja, Ne.symm hja]

private theorem toRegularSingular_map_stdBasis_entry (q : ℂˣ)
    {X Y : ConstantDifferenceSystem q} (u : X ⟶ Y) (s : Fin X.size) (t : Fin Y.size) :
    (((toRegularSingular q).map u).hom.hom.f.hom (stdBasis q X s) :
      Fin Y.size → meromorphicGerms ℂ 0) t = matrixOfLaurentCoeffs u.val t s :=
  (toRegularSingular_map_apply u (Pi.basisFun _ _ s) t).trans
    (by simp [Pi.basisFun_apply, Matrix.mulVec_single])

private theorem tensorHom_toRegularSingular_compat (q : ℂˣ)
    {A₁ B₁ A₂ B₂ : ConstantDifferenceSystem q} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (toRegularSingular q).map (f ⊗ₘ g) =
      (tensorObjIso q A₁ A₂).inv ≫
        ((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫
        (tensorObjIso q B₁ B₂).hom := by
  rw [Iso.eq_inv_comp]
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tensorBasis A₁ A₂).ext fun ⟨a, b⟩ ↦ ?_
  have hB : tensorBasis A₁ A₂ (a, b) = tmulC (stdBasis q A₁ a) (stdBasis q A₂ b) :=
    tensorBasis_apply A₁ A₂ a b
  have hL : ((tensorObjIso q A₁ A₂).hom ≫ (toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
      (tensorBasis A₁ A₂ (a, b)) =
      ((toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
        (stdBasis q (A₁ ⊗ A₂) (tensorProdEquiv A₁ A₂ (a, b))) := by
    change ((toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
      ((tensorObjIso q A₁ A₂).hom.hom.hom.f.hom (tensorBasis A₁ A₂ (a, b))) = _
    rw [hB, tensorObjIso_hom_tmul_basis]
  have hR : (((toRegularSingular q).map f ⊗ₘ (toRegularSingular q).map g) ≫
        (tensorObjIso q B₁ B₂).hom).hom.hom.f.hom (tensorBasis A₁ A₂ (a, b)) =
      (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
        (tmulC (((toRegularSingular q).map f).hom.hom.f.hom (stdBasis q A₁ a))
          (((toRegularSingular q).map g).hom.hom.f.hom (stdBasis q A₂ b))) := by
    change (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
      ((((toRegularSingular q).map f).hom ⊗ₘ ((toRegularSingular q).map g).hom).hom.f.hom
        (tensorBasis A₁ A₂ (a, b))) = _
    rw [hB, FrobeniusModuleCat.tensorHom_hom_f]
    exact congrArg (tensorObjIso q B₁ B₂).hom.hom.hom.f.hom
      (ModuleCat.MonoidalCategory.tensorHom_tmul
        ((toRegularSingular q).map f).hom.hom.f ((toRegularSingular q).map g).hom.hom.f
        (stdBasis q A₁ a) (stdBasis q A₂ b))
  rw [hL, hR]
  funext p
  obtain ⟨⟨i, j⟩, rfl⟩ := (tensorProdEquiv B₁ B₂).surjective p
  have hrv := tensorObjIso_hom_tmul_apply q B₁ B₂
    (((toRegularSingular q).map f).hom.hom.f.hom (stdBasis q A₁ a))
    (((toRegularSingular q).map g).hom.hom.f.hom (stdBasis q A₂ b)) i j
  change (((toRegularSingular q).map (f ⊗ₘ g)).hom.hom.f.hom
      (stdBasis q (A₁ ⊗ A₂) (tensorProdEquiv A₁ A₂ (a, b))) :
      Fin (B₁ ⊗ B₂).size → meromorphicGerms ℂ 0) (tensorProdEquiv B₁ B₂ (i, j)) = _
  rw [hrv, toRegularSingular_map_stdBasis_entry, toRegularSingular_map_stdBasis_entry,
    toRegularSingular_map_stdBasis_entry]
  change matrixOfLaurentCoeffs (kroneckerHom f g).val (finProdFinEquiv (i, j))
      (finProdFinEquiv (a, b)) = _
  rw [matrixOfLaurentCoeffs_kroneckerHom]
  simp [Matrix.reindex_apply, Matrix.kroneckerMap_apply]

private theorem associator_hom_basis (q : ℂˣ) (A B C : ConstantDifferenceSystem q)
    (a : Fin A.size) (b : Fin B.size) (c : Fin C.size) :
    ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (stdBasis q ((A ⊗ B) ⊗ C) (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))) =
      stdBasis q (A ⊗ (B ⊗ C)) (tensorProdEquiv A (B ⊗ C) (a, tensorProdEquiv B C (b, c))) :=
  (ofPermIso_hom_basis q (A := (A ⊗ B) ⊗ C) (B := A ⊗ (B ⊗ C)) (assocEquiv A B C)
    (by dsimp only [MonoidalCategoryStruct.tensorObj, kroneckerSystem]
        exact kronecker_assoc_reindex A.matrix.val B.matrix.val C.matrix.val)
    (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))).trans
    (congrArg (stdBasis q (A ⊗ (B ⊗ C))) (finProdFinEquiv_assoc A.size B.size C.size a b c))

private theorem leftUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (stdBasis q (𝟙_ (ConstantDifferenceSystem q) ⊗ A)
          (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))) =
      stdBasis q A a :=
  (ofPermIso_hom_basis q (A := 𝟙_ (ConstantDifferenceSystem q) ⊗ A) (B := A) (leftUnitEquiv A)
    (by dsimp only [MonoidalCategoryStruct.tensorObj, kroneckerSystem,
          MonoidalCategoryStruct.tensorUnit]
        exact kronecker_one_left_reindex A.matrix.val)
    (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))).trans
    (congrArg (stdBasis q A) (finProdFinEquiv_zero_left A.size a))

private theorem rightUnitor_hom_basis (q : ℂˣ) (A : ConstantDifferenceSystem q) (a : Fin A.size) :
    ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ 𝟙_ (ConstantDifferenceSystem q))
          (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))) =
      stdBasis q A a :=
  (ofPermIso_hom_basis q (A := A ⊗ 𝟙_ (ConstantDifferenceSystem q)) (B := A) (rightUnitEquiv A)
    (by dsimp only [MonoidalCategoryStruct.tensorObj, kroneckerSystem,
          MonoidalCategoryStruct.tensorUnit]
        exact kronecker_one_right_reindex A.matrix.val)
    (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))).trans
    (congrArg (stdBasis q A) (finProdFinEquiv_zero_right A.size a))

private theorem associator_toRegularSingular_compat (q : ℂˣ)
    (A B C : ConstantDifferenceSystem q) :
    (toRegularSingular q).map (α_ A B C).hom =
      (((tensorObjIso q (A ⊗ B) C).symm ≪≫
          tensorIso (tensorObjIso q A B).symm (Iso.refl ((toRegularSingular q).obj C))) ≪≫
        α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
          ((toRegularSingular q).obj C) ≪≫
        tensorIso (Iso.refl ((toRegularSingular q).obj A)) (tensorObjIso q B C) ≪≫
          tensorObjIso q A (B ⊗ C)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    id_tensorHom, Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C),
    hom_inv_whiskerRight_assoc]
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tripleTensorBasis A B C).ext fun ⟨⟨a, b⟩, c⟩ ↦ ?_
  have hL :
      (((tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C) ≫
        (tensorObjIso q (A ⊗ B) C).hom ≫
        (toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (tripleTensorBasis A B C ((a, b), c)) =
      ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
        (stdBasis q ((A ⊗ B) ⊗ C)
          (tensorProdEquiv (A ⊗ B) C (tensorProdEquiv A B (a, b), c))) := by
    change ((toRegularSingular q).map (α_ A B C).hom).hom.hom.f.hom
      ((tensorObjIso q (A ⊗ B) C).hom.hom.hom.f.hom
        ((((tensorObjIso q A B).hom ▷ (toRegularSingular q).obj C).hom.hom.f.hom
          (tripleTensorBasis A B C ((a, b), c))))) = _
    rw [tripleTensorBasis_apply, whiskerRight_tmulC, tensorObjIso_hom_tmul_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      ((α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
            ((toRegularSingular q).obj C)).hom ≫
          ((toRegularSingular q).obj A ◁ (tensorObjIso q B C).hom) ≫
          (tensorObjIso q A (B ⊗ C)).hom).hom.hom.f.hom
        (tripleTensorBasis A B C ((a, b), c)) =
      stdBasis q (A ⊗ (B ⊗ C))
        (tensorProdEquiv A (B ⊗ C) (a, tensorProdEquiv B C (b, c))) := by
    change (tensorObjIso q A (B ⊗ C)).hom.hom.hom.f.hom
      ((((toRegularSingular q).obj A ◁ (tensorObjIso q B C).hom).hom.hom.f.hom
        ((α_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)
          ((toRegularSingular q).obj C)).hom.hom.hom.f.hom
          (tripleTensorBasis A B C ((a, b), c))))) = _
    rw [tripleTensorBasis_apply, associator_tmulC, whiskerLeft_tmulC,
      tensorObjIso_hom_tmul_basis, tensorObjIso_hom_tmul_basis]
  rw [hL, hR, associator_hom_basis]

private theorem leftUnitor_toRegularSingular_compat (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (toRegularSingular q).map (λ_ A).hom =
      (((tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).symm ≪≫
          tensorIso (tensorUnitIso q).symm (Iso.refl ((toRegularSingular q).obj A))) ≪≫
        λ_ ((toRegularSingular q).obj A)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((tensorUnitIso q).hom ▷ (toRegularSingular q).obj A),
    hom_inv_whiskerRight_assoc]
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (leftUnitTensorBasis A).ext fun ⟨⟨⟩, a⟩ ↦ ?_
  have hL :
      (((tensorUnitIso q).hom ▷ (toRegularSingular q).obj A) ≫
        (tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).hom ≫
        (toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (leftUnitTensorBasis A ((), a)) =
      ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
        (stdBasis q (𝟙_ (ConstantDifferenceSystem q) ⊗ A)
          (tensorProdEquiv (𝟙_ (ConstantDifferenceSystem q)) A (0, a))) := by
    change ((toRegularSingular q).map (λ_ A).hom).hom.hom.f.hom
      ((tensorObjIso q (𝟙_ (ConstantDifferenceSystem q)) A).hom.hom.hom.f.hom
        ((((tensorUnitIso q).hom ▷ (toRegularSingular q).obj A).hom.hom.f.hom
          (leftUnitTensorBasis A ((), a))))) = _
    rw [leftUnitTensorBasis_apply, whiskerRight_tmulC, tensorUnitIso_hom_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      (λ_ ((toRegularSingular q).obj A)).hom.hom.hom.f.hom (leftUnitTensorBasis A ((), a)) =
        stdBasis q A a := by
    rw [leftUnitTensorBasis_apply, leftUnitor_tmulC]
  rw [hL, hR, leftUnitor_hom_basis]

private theorem rightUnitor_toRegularSingular_compat (q : ℂˣ) (A : ConstantDifferenceSystem q) :
    (toRegularSingular q).map (ρ_ A).hom =
      (((tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).symm ≪≫
          tensorIso (Iso.refl ((toRegularSingular q).obj A)) (tensorUnitIso q).symm) ≪≫
        ρ_ ((toRegularSingular q).obj A)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom,
    Category.assoc]
  rw [Iso.eq_inv_comp, ← cancel_epi ((toRegularSingular q).obj A ◁ (tensorUnitIso q).hom),
    whiskerLeft_hom_inv_assoc]
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (rightUnitTensorBasis A).ext fun ⟨a, ⟨⟩⟩ ↦ ?_
  have hL :
      (((toRegularSingular q).obj A ◁ (tensorUnitIso q).hom) ≫
        (tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).hom ≫
        (toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (rightUnitTensorBasis A (a, ())) =
      ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ 𝟙_ (ConstantDifferenceSystem q))
          (tensorProdEquiv A (𝟙_ (ConstantDifferenceSystem q)) (a, 0))) := by
    change ((toRegularSingular q).map (ρ_ A).hom).hom.hom.f.hom
      ((tensorObjIso q A (𝟙_ (ConstantDifferenceSystem q))).hom.hom.hom.f.hom
        ((((toRegularSingular q).obj A ◁ (tensorUnitIso q).hom).hom.hom.f.hom
          (rightUnitTensorBasis A (a, ()))))) = _
    rw [rightUnitTensorBasis_apply, whiskerLeft_tmulC, tensorUnitIso_hom_basis,
      tensorObjIso_hom_tmul_basis]
  have hR :
      (ρ_ ((toRegularSingular q).obj A)).hom.hom.hom.f.hom (rightUnitTensorBasis A (a, ())) =
        stdBasis q A a := by
    rw [rightUnitTensorBasis_apply, rightUnitor_tmulC]
  rw [hL, hR, rightUnitor_hom_basis]

/-- The realization functor `toRegularSingular q` preserves tensor products, unit and structure
isomorphisms via the standard product bases. -/
def inducingFunctorData (q : ℂˣ) :
    Monoidal.InducingFunctorData (toRegularSingular q) where
  μIso A B := tensorObjIso q A B
  εIso := tensorUnitIso q
  whiskerLeft_eq X {_ _} g := by
    have h := tensorHom_toRegularSingular_compat q (𝟙 X) g
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
    exact h
  whiskerRight_eq {_ _} f Y := by
    have h := tensorHom_toRegularSingular_compat q f (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, tensorHom_id] at h
    exact h
  tensorHom_eq f g := tensorHom_toRegularSingular_compat q f g
  associator_eq A B C := associator_toRegularSingular_compat q A B C
  leftUnitor_eq A := leftUnitor_toRegularSingular_compat q A
  rightUnitor_eq A := rightUnitor_toRegularSingular_compat q A

instance (q : ℂˣ) : MonoidalCategory (ConstantDifferenceSystem q) :=
  Monoidal.induced (toRegularSingular q) (inducingFunctorData q)

instance (q : ℂˣ) : (toRegularSingular q).Monoidal :=
  Monoidal.fromInducedMonoidal (toRegularSingular q) (inducingFunctorData q)

private def swapProdEquiv (A B : ConstantDifferenceSystem q) :
    Fin (A ⊗ B).size ≃ Fin (B ⊗ A).size :=
  swapEquiv A.size B.size

/-- Permutation isomorphism swapping factors in a Kronecker tensor product. -/
def swapIso (q : ℂˣ) (A B : ConstantDifferenceSystem q) : A ⊗ B ≅ B ⊗ A :=
  ofPermIso (swapProdEquiv A B)
    (by
      dsimp only [MonoidalCategoryStruct.tensorObj, kroneckerSystem]
      exact kronecker_swap_reindex A.matrix.val B.matrix.val)

theorem braiding_toRegularSingular_compat (q : ℂˣ) (A B : ConstantDifferenceSystem q) :
    Functor.LaxMonoidal.μ (toRegularSingular q) A B ≫
      (toRegularSingular q).map (swapIso q A B).hom =
      (β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom ≫
        Functor.LaxMonoidal.μ (toRegularSingular q) B A := by
  apply ObjectProperty.hom_ext
  apply FrobeniusModuleCat.hom_ext
  apply ModuleCat.hom_ext
  refine (tensorBasis A B).ext fun ⟨a, b⟩ ↦ ?_
  rw [show Functor.LaxMonoidal.μ (toRegularSingular q) A B = (tensorObjIso q A B).hom from rfl,
    show Functor.LaxMonoidal.μ (toRegularSingular q) B A = (tensorObjIso q B A).hom from rfl]
  have hB : tensorBasis A B (a, b) = tmulC (stdBasis q A a) (stdBasis q B b) :=
    tensorBasis_apply A B a b
  have hL :
      ((tensorObjIso q A B).hom ≫ (toRegularSingular q).map (swapIso q A B).hom).hom.hom.f.hom
        (tensorBasis A B (a, b)) =
      ((toRegularSingular q).map (swapIso q A B).hom).hom.hom.f.hom
        (stdBasis q (A ⊗ B) (tensorProdEquiv A B (a, b))) := by
    change ((toRegularSingular q).map (swapIso q A B).hom).hom.hom.f.hom
      ((tensorObjIso q A B).hom.hom.hom.f.hom (tensorBasis A B (a, b))) = _
    rw [hB, tensorObjIso_hom_tmul_basis]
  have hR :
      ((β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom ≫
        (tensorObjIso q B A).hom).hom.hom.f.hom (tensorBasis A B (a, b)) =
      stdBasis q (B ⊗ A) (tensorProdEquiv B A (b, a)) := by
    change (tensorObjIso q B A).hom.hom.hom.f.hom
      ((β_ ((toRegularSingular q).obj A) ((toRegularSingular q).obj B)).hom.hom.hom.f.hom
        (tensorBasis A B (a, b))) = _
    rw [hB, braiding_tmulC]
    exact tensorObjIso_hom_tmul_basis q B A b a
  rw [hL, hR]
  dsimp only [swapIso, MonoidalCategoryStruct.tensorObj]
  rw [ofPermIso_hom_basis]
  exact congrArg (stdBasis q (kroneckerSystem q B A)) (by
    change ((finProdFinEquiv.symm.trans (Equiv.prodComm (Fin A.size) (Fin B.size))).trans
      finProdFinEquiv) (finProdFinEquiv (a, b)) = finProdFinEquiv (b, a)
    simp)

instance (q : ℂˣ) : BraidedCategory (ConstantDifferenceSystem q) :=
  BraidedCategory.ofFaithful (toRegularSingular q)
    (fun A B ↦ swapIso q A B)
    (fun A B ↦ braiding_toRegularSingular_compat q A B)

instance (q : ℂˣ) : (toRegularSingular q).Braided where
  braided A B := braiding_toRegularSingular_compat q A B

instance (q : ℂˣ) : SymmetricCategory (ConstantDifferenceSystem q) :=
  SymmetricCategory.ofFaithful (toRegularSingular q)

/-- For `‖q‖ < 1`, the quasi-inverse of `equivalence hq` is strong monoidal. -/
@[instance_reducible]
def inverseMonoidal {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) : (equivalence hq).inverse.Monoidal :=
  letI : (equivalence hq).functor.Monoidal := inferInstanceAs ((toRegularSingular q).Monoidal)
  (equivalence hq).inverseMonoidal

end Monoidal

end ConstantDifferenceSystem

end TauCeti
