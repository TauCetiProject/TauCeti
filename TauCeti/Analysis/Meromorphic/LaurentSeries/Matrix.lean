/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Meromorphic.LaurentSeries
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent coefficients of meromorphic germ matrices

Laurent expansion at zero is taken entrywise. Finitely supported families of coefficient
matrices evaluate to Laurent polynomial matrices, whose products act on coefficients by
finite convolution.

`Finsupp.laurentMul` and `Finsupp.laurentKronecker` are the convolution and Kronecker products of
finitely supported Laurent families `ℤ →₀ Matrix m n R` over any semiring, with coefficient
formulas `Finsupp.laurentMul_apply` and `Finsupp.laurentKronecker_apply`. Evaluation
`TauCeti.meromorphicGerms.matrixOfLaurentCoeffs` is injective and carries them to the matrix and
Kronecker products of Laurent sums.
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

namespace Finsupp

variable {R m n l : Type*}

/-- Convolution of finitely supported Laurent families of matrices: the coefficient family of the
product of the corresponding Laurent polynomial matrices. -/
def laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) : ℤ →₀ Matrix m l R :=
  F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A * B)

/-- Formula for the degree-`k` matrix coefficient of the Laurent convolution `F.laurentMul G`. -/
theorem laurentMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMul G k = ∑ i ∈ F.support, F i * G (k - i) := by
  classical
  simp only [laurentMul, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ j, (i + j = k) ↔ (k - i = j) from fun j ↦ by omega]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, Matrix.mul_zero]

/-- Kronecker product of finitely supported Laurent families of matrices: the coefficient family
of the Kronecker product of the corresponding Laurent polynomial matrices. -/
def laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) : ℤ →₀ Matrix (m × m') (n × n') R :=
  F.sum fun i A ↦ G.sum fun j B ↦ single (i + j) (A ⊗ₖ B)

/-- Formula for the degree-`k` matrix coefficient of the Laurent Kronecker product. -/
theorem laurentKronecker_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) (k : ℤ) :
    F.laurentKronecker G k = ∑ i ∈ F.support, F i ⊗ₖ G (k - i) := by
  classical
  simp only [laurentKronecker, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ j, (i + j = k) ↔ (k - i = j) from fun j ↦ by omega]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, Matrix.kronecker_zero]

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentMul_add [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix n l R) :
    F.laurentMul (G + H) = F.laurentMul G + F.laurentMul H := by
  ext k : 1
  simp only [laurentMul_apply, Finsupp.add_apply, Matrix.mul_add, Finset.sum_add_distrib]

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix n l R) :
    (F + G).laurentMul H = F.laurentMul H + G.laurentMul H := by
  classical
  ext k : 1
  have h {F' : ℤ →₀ Matrix m n R} {s : Finset ℤ} (hs : F'.support ⊆ s) :
      F'.laurentMul H k = ∑ i ∈ s, F' i * H (k - i) := by
    rw [laurentMul_apply]
    exact Finset.sum_subset hs fun i _ hi ↦ by rw [notMem_support_iff.mp hi, Matrix.zero_mul]
  rw [Finsupp.add_apply, h (Finsupp.support_add (g₁ := F) (g₂ := G)),
    h (Finset.subset_union_left (s₂ := G.support)), h (Finset.subset_union_right (s₁ := F.support)),
    ← Finset.sum_add_distrib]
  simp only [Finsupp.add_apply, Matrix.add_mul]

end Finsupp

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

/-- Laurent sums turn Laurent convolution into matrix multiplication. -/
theorem matrixOfLaurentCoeffs_laurentMul {l : Type*} [Fintype n]
    (F : ℤ →₀ Matrix m n K) (G : ℤ →₀ Matrix n l K) :
    matrixOfLaurentCoeffs (F.laurentMul G) =
      matrixOfLaurentCoeffs F * matrixOfLaurentCoeffs G := by
  apply Matrix.meromorphicLaurentCoeff_injective
  funext k
  rw [meromorphicLaurentCoeff_matrixOfLaurentCoeffs, Finsupp.laurentMul_apply,
    meromorphicLaurentCoeff_matrixOfLaurentCoeffs_mul]
  simp only [meromorphicLaurentCoeff_matrixOfLaurentCoeffs]

/-- Laurent sums turn the Laurent Kronecker product into the Kronecker product. -/
theorem matrixOfLaurentCoeffs_laurentKronecker {m' n' : Type*}
    (F : ℤ →₀ Matrix m n K) (G : ℤ →₀ Matrix m' n' K) :
    matrixOfLaurentCoeffs (F.laurentKronecker G) =
      matrixOfLaurentCoeffs F ⊗ₖ matrixOfLaurentCoeffs G := by
  classical
  rw [Finsupp.laurentKronecker, Finsupp.sum, map_sum]
  simp only [Finsupp.sum, map_sum, matrixOfLaurentCoeffs_single,
    _root_.zpow_add₀ (coordinate_ne_zero (0 : K)), mul_smul]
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

/-- Laurent convolution is associative. -/
theorem _root_.Finsupp.laurentMul_assoc {l p : Type*} [Fintype n] [Fintype l]
    (F : ℤ →₀ Matrix m n K) (G : ℤ →₀ Matrix n l K) (H : ℤ →₀ Matrix l p K) :
    (F.laurentMul G).laurentMul H = F.laurentMul (G.laurentMul H) := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, Matrix.mul_assoc]

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem _root_.Finsupp.laurentMul_single_zero_one [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n K) : F.laurentMul (Finsupp.single 0 1) = F := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, matrixOfLaurentCoeffs_single, zpow_zero,
    Matrix.map_one _ (map_zero _) (map_one _), one_smul, Matrix.mul_one]

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem _root_.Finsupp.single_zero_one_laurentMul [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n K) : (Finsupp.single 0 1).laurentMul F = F := by
  apply matrixOfLaurentCoeffs_injective
  simp only [matrixOfLaurentCoeffs_laurentMul, matrixOfLaurentCoeffs_single, zpow_zero,
    Matrix.map_one _ (map_zero _) (map_one _), one_smul, Matrix.one_mul]

end TauCeti.meromorphicGerms
