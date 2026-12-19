/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent
public import TauCeti.LinearAlgebra.Matrix.Laurent
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent coefficients of meromorphic germ matrices

Laurent expansion at zero is taken entrywise. Finitely supported families of coefficient
matrices evaluate to Laurent polynomial matrices via
`TauCeti.meromorphicGerms.matrixOfLaurentCoeffs`, and evaluation is injective, commutes with
coefficientwise reindexing, and carries `Finsupp.laurentMatrixMul` and `Finsupp.laurentKronecker`
to the matrix and Kronecker products of Laurent sums.
-/

public noncomputable section

open scoped Kronecker
open TauCeti meromorphicGerms

namespace Matrix

variable {K m n : Type*} [NontriviallyNormedField K]

/-- The matrix of Laurent coefficients in degree `k` of a matrix of meromorphic germs at zero. -/
def meromorphicLaurentCoeff (H : Matrix m n (meromorphicGerms K 0)) (k : ℤ) : Matrix m n K :=
  H.map fun h ↦ (laurentSeries 0 h).coeff k

/-- Laurent coefficients of a germ matrix are taken entry by entry. -/
@[simp] theorem meromorphicLaurentCoeff_apply (H : Matrix m n (meromorphicGerms K 0))
    (k : ℤ) (i : m) (j : n) :
    meromorphicLaurentCoeff H k i j = (laurentSeries 0 (H i j)).coeff k := (rfl)

/-- A germ matrix is determined by the matrices of all its Laurent coefficients. -/
theorem meromorphicLaurentCoeff_injective :
    Function.Injective (meromorphicLaurentCoeff (K := K) (m := m) (n := n)) := by
  intro H G h
  apply Matrix.ext
  intro i j
  apply laurentSeries_injective
  exact HahnSeries.ext (funext fun k ↦ congrArg (fun f : ℤ → Matrix m n K ↦ f k i j) h)

/-- The Laurent coefficients of the zero germ matrix vanish. -/
@[simp] theorem meromorphicLaurentCoeff_zero (k : ℤ) :
    (0 : Matrix m n (meromorphicGerms K 0)).meromorphicLaurentCoeff k = 0 := by
  ext i j
  simp

/-- Taking Laurent coefficients commutes with addition of germ matrices. -/
@[simp] theorem meromorphicLaurentCoeff_add (H G : Matrix m n (meromorphicGerms K 0)) (k : ℤ) :
    (H + G).meromorphicLaurentCoeff k =
      H.meromorphicLaurentCoeff k + G.meromorphicLaurentCoeff k := by
  ext i j
  simp [HahnSeries.coeff_add]

/-- Taking Laurent coefficients commutes with scalar multiplication by a constant. -/
@[simp] theorem meromorphicLaurentCoeff_smul
    (c : K) (H : Matrix m n (meromorphicGerms K 0)) (k : ℤ) :
    (c • H).meromorphicLaurentCoeff k = c • H.meromorphicLaurentCoeff k := by
  ext i j
  simp only [meromorphicLaurentCoeff_apply, Matrix.smul_apply, Algebra.smul_def c (H i j),
    map_mul, AlgHom.commutes, laurentSeries_algebraMap_mul_eq_smul, HahnSeries.coeff_smul]

/-- Taking Laurent coefficients commutes with finite sums of germ matrices. -/
@[simp] theorem meromorphicLaurentCoeff_sum {ι : Type*} (s : Finset ι)
    (H : ι → Matrix m n (meromorphicGerms K 0)) (k : ℤ) :
    (∑ i ∈ s, H i).meromorphicLaurentCoeff k = ∑ i ∈ s, (H i).meromorphicLaurentCoeff k := by
  apply Matrix.ext
  intro i j
  simp only [meromorphicLaurentCoeff_apply, Matrix.sum_apply, map_sum, HahnSeries.coeff_sum]

end Matrix

open Matrix (meromorphicLaurentCoeff meromorphicLaurentCoeff_apply
  meromorphicLaurentCoeff_injective meromorphicLaurentCoeff_sum)

namespace TauCeti.meromorphicGerms

variable {K m n : Type*} [NontriviallyNormedField K]

/-- Evaluate a finitely supported family of coefficient matrices as a Laurent sum at zero,
as a linear map over the constant field. -/
def matrixOfLaurentCoeffs : (ℤ →₀ Matrix m n K) →ₗ[K] Matrix m n (meromorphicGerms K 0) :=
  Finsupp.lsum K fun k ↦ coordinate (0 : K) ^ k • (Algebra.linearMap K _).mapMatrix

/-- Evaluation is the sum of the coefficient matrices scaled by their coordinate powers. -/
theorem matrixOfLaurentCoeffs_eq_sum (F : ℤ →₀ Matrix m n K) :
    matrixOfLaurentCoeffs F =
      ∑ k ∈ F.support, coordinate (0 : K) ^ k • (F k).map (algebraMap K _) := (rfl)

/-- A Laurent monomial matrix has its only possibly nonzero coefficient at its own degree. -/
@[simp] theorem meromorphicLaurentCoeff_coordinate_zpow_smul_map
    (d k : ℤ) (X : Matrix m n K) :
    (coordinate (0 : K) ^ d • X.map (algebraMap K _)).meromorphicLaurentCoeff k =
      if k = d then X else 0 := by
  apply Matrix.ext
  intro i j
  simp only [meromorphicLaurentCoeff_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    map_mul, map_zpow₀, laurentSeries_coordinate, ← RatFunc.single_zpow, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
    HahnSeries.coeff_single]
  split_ifs <;> simp

/-- A constant germ matrix has the given matrix in degree zero and zero in every other degree. -/
@[simp] theorem _root_.Matrix.meromorphicLaurentCoeff_map_algebraMap (X : Matrix m n K) (k : ℤ) :
    (X.map (algebraMap K (meromorphicGerms K 0))).meromorphicLaurentCoeff k =
      if k = 0 then X else 0 := by
  simpa only [zpow_zero, one_smul] using
    meromorphicLaurentCoeff_coordinate_zpow_smul_map 0 k X

/-- Multiplication on the left by a Laurent polynomial matrix gives finite convolution on
Laurent coefficients. -/
theorem meromorphicLaurentCoeff_matrixOfLaurentCoeffs_mul {l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n K) (H : Matrix n l (meromorphicGerms K 0)) (k : ℤ) :
    meromorphicLaurentCoeff (matrixOfLaurentCoeffs F * H) k =
      ∑ d ∈ F.support, F d * meromorphicLaurentCoeff H (k - d) := by
  rw [matrixOfLaurentCoeffs_eq_sum, Matrix.sum_mul, meromorphicLaurentCoeff_sum]
  refine Finset.sum_congr rfl fun d _ ↦ Matrix.ext fun i j ↦ ?_
  simp only [Matrix.smul_mul, meromorphicLaurentCoeff_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, map_zpow₀,
    laurentSeries_coordinate, ← RatFunc.single_zpow, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_sum,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]

/-- A family supported in one degree evaluates to the corresponding Laurent monomial. -/
@[simp] theorem matrixOfLaurentCoeffs_single (k : ℤ) (X : Matrix m n K) :
    matrixOfLaurentCoeffs (Finsupp.single k X) =
      coordinate (0 : K) ^ k • X.map (algebraMap K _) := by
  exact Finsupp.lsum_single K _ k X

/-- The Laurent sum of a finite family has the prescribed coefficient in every degree. -/
@[simp] theorem meromorphicLaurentCoeff_matrixOfLaurentCoeffs (F : ℤ →₀ Matrix m n K) (k : ℤ) :
    meromorphicLaurentCoeff (matrixOfLaurentCoeffs F) k = F k := by
  rw [matrixOfLaurentCoeffs_eq_sum, meromorphicLaurentCoeff_sum]
  simp only [meromorphicLaurentCoeff_coordinate_zpow_smul_map, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hk).symm

/-- A finitely supported Laurent family of matrices is determined by its Laurent sum. -/
theorem matrixOfLaurentCoeffs_injective :
    Function.Injective (matrixOfLaurentCoeffs (K := K) (m := m) (n := n)) := by
  intro F G h
  ext k i j
  have hk := congrArg (fun M ↦ Matrix.meromorphicLaurentCoeff M k i j) h
  simpa only [meromorphicLaurentCoeff_matrixOfLaurentCoeffs] using hk

@[simp] theorem matrixOfLaurentCoeffs_inj {F G : ℤ →₀ Matrix m n K} :
    matrixOfLaurentCoeffs F = matrixOfLaurentCoeffs G ↔ F = G :=
  matrixOfLaurentCoeffs_injective.eq_iff

/-- Laurent sums turn Laurent convolution into matrix multiplication. -/
@[simp]
theorem matrixOfLaurentCoeffs_laurentMatrixMul {l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n K) (G : ℤ →₀ Matrix n l K) :
    matrixOfLaurentCoeffs (F.laurentMatrixMul G) =
      matrixOfLaurentCoeffs F * matrixOfLaurentCoeffs G := by
  apply Matrix.meromorphicLaurentCoeff_injective
  funext k
  rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs, Finsupp.laurentMatrixMul_apply,
    meromorphicLaurentCoeff_matrixOfLaurentCoeffs_mul]
  simp only [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]

/-- Laurent sums turn the Laurent Kronecker product into the Kronecker product. -/
@[simp]
theorem matrixOfLaurentCoeffs_laurentKronecker {m' n' : Type*}
    (F : ℤ →₀ Matrix m n K) (G : ℤ →₀ Matrix m' n' K) :
    matrixOfLaurentCoeffs (F.laurentKronecker G) =
      matrixOfLaurentCoeffs F ⊗ₖ matrixOfLaurentCoeffs G := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp [Finsupp.add_laurentKronecker, Matrix.add_kronecker, h₁, h₂]
  | single i A =>
    induction G using Finsupp.induction_linear with
    | zero => simp
    | add G₁ G₂ h₁ h₂ => simp [Finsupp.laurentKronecker_add, Matrix.kronecker_add, h₁, h₂]
    | single j B =>
      simp only [Finsupp.laurentKronecker_single_single, matrixOfLaurentCoeffs_single,
        _root_.zpow_add₀ (coordinate_ne_zero (0 : K)), Matrix.smul_kronecker,
        Matrix.kronecker_smul, Matrix.map_kronecker, mul_smul]
      exact smul_comm _ _ _

/-- Evaluating a Laurent family reindexed coefficientwise is the reindexed evaluation. -/
@[simp↓]
theorem matrixOfLaurentCoeffs_mapRange_reindex {m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (F : ℤ →₀ Matrix m n K) :
    matrixOfLaurentCoeffs (F.mapRange (Matrix.reindexLinearEquiv K K e₁ e₂) (map_zero _)) =
      (matrixOfLaurentCoeffs F).reindex e₁ e₂ := by
  classical
  rw [matrixOfLaurentCoeffs_eq_sum, matrixOfLaurentCoeffs_eq_sum,
    Finsupp.support_mapRange_of_injective _ _ (Matrix.reindexLinearEquiv K K e₁ e₂).injective]
  ext i j
  simp [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply]

end TauCeti.meromorphicGerms
