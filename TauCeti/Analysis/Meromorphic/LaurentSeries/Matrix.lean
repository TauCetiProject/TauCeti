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
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent coefficients of meromorphic germ matrices

Laurent expansion at zero is taken entrywise. Finitely supported families of coefficient
matrices evaluate to Laurent polynomial matrices, whose products act on coefficients by
finite convolution.

`Finsupp.laurentConv f` is the convolution of finitely supported Laurent families `ℤ →₀ M` and
`ℤ →₀ N` along a biadditive pairing `f : M →+ N →+ P`, with coefficient formula
`Finsupp.laurentConv_apply` and associativity `Finsupp.laurentConv_assoc`. Its specializations
`Finsupp.laurentMul` and `Finsupp.laurentKronecker` are the convolution and Kronecker products of
Laurent families of matrices over any semiring; Laurent convolution is associative and unital.
Evaluation `TauCeti.meromorphicGerms.matrixOfLaurentCoeffs` is injective, commutes with
coefficientwise reindexing, and carries these products to the matrix and Kronecker products of
Laurent sums.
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

section Conv

variable {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- Convolution of finitely supported Laurent families along a biadditive pairing `f`: the
coefficient family of the product of the corresponding Laurent polynomials. -/
def laurentConv (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) : ℤ →₀ P :=
  F.sum fun i a ↦ G.sum fun j b ↦ single (i + j) (f a b)

/-- Formula for the degree-`k` coefficient of the Laurent convolution `laurentConv f F G`. -/
theorem laurentConv_apply (f : M →+ N →+ P) (F : ℤ →₀ M) (G : ℤ →₀ N) (k : ℤ) :
    laurentConv f F G k = ∑ i ∈ F.support, f (F i) (G (k - i)) := by
  classical
  simp only [laurentConv, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ j, (i + j = k) ↔ (k - i = j) from fun j ↦ by omega]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentConv_single_single (f : M →+ N →+ P) (i j : ℤ) (a : M) (b : N) :
    laurentConv f (single i a) (single j b) = single (i + j) (f a b) := by
  simp [laurentConv]

@[simp] theorem zero_laurentConv (f : M →+ N →+ P) (G : ℤ →₀ N) : laurentConv f 0 G = 0 :=
  sum_zero_index

@[simp] theorem laurentConv_zero (f : M →+ N →+ P) (F : ℤ →₀ M) : laurentConv f F 0 = 0 := by
  simp [laurentConv]

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentConv_add (f : M →+ N →+ P) (F : ℤ →₀ M) (G H : ℤ →₀ N) :
    laurentConv f F (G + H) = laurentConv f F G + laurentConv f F H := by
  simp only [laurentConv, ← sum_add]
  exact sum_congr fun i _ ↦ sum_add_index' (by simp) (by simp [single_add])

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentConv (f : M →+ N →+ P) (F G : ℤ →₀ M) (H : ℤ →₀ N) :
    laurentConv f (F + G) H = laurentConv f F H + laurentConv f G H :=
  sum_add_index' (by simp) (by simp [single_add, sum_add])

/-- Laurent convolution is associative whenever the pairings are. -/
theorem laurentConv_assoc {M' N' : Type*} [AddCommMonoid M'] [AddCommMonoid N']
    {Q : Type*} [AddCommMonoid Q] (f : P →+ Q →+ M') (g : M →+ N →+ P) (f' : M →+ N' →+ M')
    (g' : N →+ Q →+ N') (h : ∀ a b c, f (g a b) c = f' a (g' b c))
    (F : ℤ →₀ M) (G : ℤ →₀ N) (H : ℤ →₀ Q) :
    laurentConv f (laurentConv g F G) H = laurentConv f' F (laurentConv g' G H) := by
  induction F using induction_linear with
  | zero => simp
  | add F₁ F₂ h₁ h₂ => simp only [add_laurentConv, h₁, h₂]
  | single i a =>
    induction G using induction_linear with
    | zero => simp
    | add G₁ G₂ h₁ h₂ => simp only [laurentConv_add, add_laurentConv, h₁, h₂]
    | single j b =>
      induction H using induction_linear with
      | zero => simp
      | add H₁ H₂ h₁ h₂ => simp only [laurentConv_add, h₁, h₂]
      | single k c => simp [h, add_assoc]

end Conv

variable {R m n l : Type*}

/-- Convolution of finitely supported Laurent families of matrices: the coefficient family of the
product of the corresponding Laurent polynomial matrices. -/
def laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) : ℤ →₀ Matrix m l R :=
  laurentConv
    { toFun A := { toFun := (A * ·), map_zero' := Matrix.mul_zero A, map_add' := Matrix.mul_add A }
      map_zero' := AddMonoidHom.ext Matrix.zero_mul
      map_add' A B := AddMonoidHom.ext (Matrix.add_mul A B) } F G

/-- Formula for the degree-`k` matrix coefficient of the Laurent convolution `F.laurentMul G`. -/
theorem laurentMul_apply [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (k : ℤ) :
    F.laurentMul G k = ∑ i ∈ F.support, F i * G (k - i) :=
  laurentConv_apply _ F G k

/-- Kronecker product of finitely supported Laurent families of matrices: the coefficient family
of the Kronecker product of the corresponding Laurent polynomial matrices. -/
def laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) : ℤ →₀ Matrix (m × m') (n × n') R :=
  laurentConv
    { toFun A :=
        { toFun := (A ⊗ₖ ·), map_zero' := Matrix.kronecker_zero A
          map_add' := Matrix.kronecker_add A }
      map_zero' := AddMonoidHom.ext Matrix.zero_kronecker
      map_add' A B := AddMonoidHom.ext (Matrix.add_kronecker A B) } F G

/-- Formula for the degree-`k` matrix coefficient of the Laurent Kronecker product. -/
theorem laurentKronecker_apply {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix m' n' R) (k : ℤ) :
    F.laurentKronecker G k = ∑ i ∈ F.support, F i ⊗ₖ G (k - i) :=
  laurentConv_apply _ F G k

/-- The Laurent Kronecker product of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentKronecker_single_single {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix m' n' R) :
    (single i A).laurentKronecker (single j B) = single (i + j) (A ⊗ₖ B) :=
  laurentConv_single_single _ i j A B

/-- The Laurent Kronecker product distributes over addition on the right. -/
theorem laurentKronecker_add {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix m' n' R) :
    F.laurentKronecker (G + H) = F.laurentKronecker G + F.laurentKronecker H :=
  laurentConv_add _ F G H

/-- The Laurent Kronecker product distributes over addition on the left. -/
theorem add_laurentKronecker {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix m' n' R) :
    (F + G).laurentKronecker H = F.laurentKronecker H + G.laurentKronecker H :=
  add_laurentConv _ F G H

/-- The Laurent convolution of two Laurent monomials is a Laurent monomial. -/
@[simp] theorem laurentMul_single_single [NonUnitalNonAssocSemiring R] [Fintype n]
    (i j : ℤ) (A : Matrix m n R) (B : Matrix n l R) :
    (single i A).laurentMul (single j B) = single (i + j) (A * B) :=
  laurentConv_single_single _ i j A B

/-- Laurent convolution distributes over addition on the right. -/
theorem laurentMul_add [NonUnitalNonAssocSemiring R] [Fintype n]
    (F : ℤ →₀ Matrix m n R) (G H : ℤ →₀ Matrix n l R) :
    F.laurentMul (G + H) = F.laurentMul G + F.laurentMul H :=
  laurentConv_add _ F G H

/-- Laurent convolution distributes over addition on the left. -/
theorem add_laurentMul [NonUnitalNonAssocSemiring R] [Fintype n]
    (F G : ℤ →₀ Matrix m n R) (H : ℤ →₀ Matrix n l R) :
    (F + G).laurentMul H = F.laurentMul H + G.laurentMul H :=
  add_laurentConv _ F G H

/-- Laurent convolution is associative. -/
theorem laurentMul_assoc {p : Type*} [NonUnitalSemiring R] [Fintype n] [Fintype l]
    (F : ℤ →₀ Matrix m n R) (G : ℤ →₀ Matrix n l R) (H : ℤ →₀ Matrix l p R) :
    (F.laurentMul G).laurentMul H = F.laurentMul (G.laurentMul H) :=
  laurentConv_assoc _ _ _ _ Matrix.mul_assoc F G H

/-- The family `single 0 1` is a right unit for Laurent convolution. -/
@[simp] theorem laurentMul_single_zero_one [NonAssocSemiring R] [Fintype n] [DecidableEq n]
    (F : ℤ →₀ Matrix m n R) : F.laurentMul (single 0 1) = F := by
  induction F using induction_linear with
  | zero => exact zero_laurentConv _ _
  | add F₁ F₂ h₁ h₂ => rw [add_laurentMul, h₁, h₂]
  | single i A => rw [laurentMul_single_single, add_zero, Matrix.mul_one]

/-- The family `single 0 1` is a left unit for Laurent convolution. -/
@[simp] theorem single_zero_one_laurentMul [NonAssocSemiring R] [Fintype m] [DecidableEq m]
    (F : ℤ →₀ Matrix m n R) : (single 0 1).laurentMul F = F := by
  induction F using induction_linear with
  | zero => exact laurentConv_zero _ _
  | add F₁ F₂ h₁ h₂ => rw [laurentMul_add, h₁, h₂]
  | single i A => rw [laurentMul_single_single, zero_add, Matrix.one_mul]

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
  induction F using Finsupp.induction_linear with
  | zero => simp [Finsupp.laurentKronecker]
  | add F₁ F₂ h₁ h₂ => rw [Finsupp.add_laurentKronecker, map_add, h₁, h₂, map_add,
      Matrix.add_kronecker]
  | single i A =>
    induction G using Finsupp.induction_linear with
    | zero => simp [Finsupp.laurentKronecker]
    | add G₁ G₂ h₁ h₂ => rw [Finsupp.laurentKronecker_add, map_add, h₁, h₂, map_add,
        Matrix.kronecker_add]
    | single j B =>
      rw [Finsupp.laurentKronecker_single_single, matrixOfLaurentCoeffs_single,
        matrixOfLaurentCoeffs_single, matrixOfLaurentCoeffs_single,
        _root_.zpow_add₀ (coordinate_ne_zero (0 : K)), Matrix.smul_kronecker,
        Matrix.kronecker_smul, Matrix.map_kronecker, mul_smul]

/-- Evaluating a Laurent family reindexed coefficientwise is the reindexed evaluation. -/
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
