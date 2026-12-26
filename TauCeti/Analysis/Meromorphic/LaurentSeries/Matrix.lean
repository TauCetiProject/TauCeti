/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Laurent.Basic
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

open scoped Kronecker LaurentSeries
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
    map_mul, laurentSeries_coordinate_zpow, AlgHom.commutes,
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
    smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul,
    laurentSeries_coordinate_zpow, AlgHom.commutes,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_sum,
    HahnSeries.coeff_single_mul, one_mul, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul]

/-- A family supported in one degree evaluates to the corresponding Laurent monomial. -/
@[simp] theorem matrixOfLaurentCoeffs_single (k : ℤ) (X : Matrix m n K) :
    matrixOfLaurentCoeffs (Finsupp.single k X) =
      coordinate (0 : K) ^ k • X.map (algebraMap K _) := by
  exact Finsupp.lsum_single K _ k X
/-- The constant identity family evaluates to the identity matrix. -/
@[simp↓] theorem matrixOfLaurentCoeffs_single_zero_one [DecidableEq n] :
    matrixOfLaurentCoeffs (Finsupp.single 0 (1 : Matrix n n K)) = 1 := by
  simp [Matrix.map_one]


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
@[simp]
theorem matrixOfLaurentCoeffs_mapRange_reindex {m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (F : ℤ →₀ Matrix m n K) :
    matrixOfLaurentCoeffs (F.mapRange (Matrix.reindex e₁ e₂) (by simp)) =
      (matrixOfLaurentCoeffs F).reindex e₁ e₂ := by
  classical
  rw [matrixOfLaurentCoeffs_eq_sum, matrixOfLaurentCoeffs_eq_sum,
    Finsupp.support_mapRange_of_injective _ _ (Matrix.reindex e₁ e₂).injective]
  ext i j
  simp [Matrix.sum_apply, Finsupp.mapRange_apply, Matrix.reindex_apply]

variable {α β : Type*}

/-- Evaluate a tuple of `(n - m).toNat` coefficient matrices in Laurent degrees
`-n ≤ ℓ < -m`. When `n ≤ m`, the empty tuple maps to zero. -/
def blockLaurentPolyToGerm (m n : ℤ) :
    (Fin (n - m).toNat → Matrix α β K) →ₗ[K] Matrix α β (meromorphicGerms K 0) :=
  matrixOfLaurentCoeffs.comp <|
    (Finsupp.lmapDomain (Matrix α β K) K fun r : Fin (n - m).toNat ↦ (r : ℤ) - n).comp
      (Finsupp.linearEquivFunOnFinite K (Matrix α β K) _).symm.toLinearMap

/-- Evaluation of `blockLaurentPolyToGerm` as a finite sum. -/
theorem blockLaurentPolyToGerm_apply (m n : ℤ) (u : Fin (n - m).toNat → Matrix α β K) :
    blockLaurentPolyToGerm m n u = ∑ r : Fin (n - m).toNat,
      coordinate (0 : K) ^ ((r : ℤ) - n) • (u r).map (algebraMap K _) := by
  simp only [blockLaurentPolyToGerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_fintype, map_sum,
    Finsupp.linearEquivFunOnFinite_symm_apply, matrixOfLaurentCoeffs_single]

/-- The coefficient matrix of an interval polynomial in the degree indexed by `r`. -/
@[simp↓]
theorem meromorphicLaurentCoeff_blockLaurentPolyToGerm_fin (m n : ℤ)
    (u : Fin (n - m).toNat → Matrix α β K) (r : Fin (n - m).toNat) :
    (blockLaurentPolyToGerm m n u).meromorphicLaurentCoeff ((r : ℤ) - n) = u r := by
  simp only [blockLaurentPolyToGerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
  rw [Finsupp.mapDomain_apply_of_injective (fun a b h ↦ Fin.ext (by omega)),
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- Coefficient matrices of an interval polynomial vanish outside its interval. -/
@[simp↓]
theorem meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero {m n : ℤ}
    (u : Fin (n - m).toNat → Matrix α β K) {ℓ : ℤ} (hℓ : ¬(-n ≤ ℓ ∧ ℓ < -m)) :
    (blockLaurentPolyToGerm m n u).meromorphicLaurentCoeff ℓ = 0 := by
  simp only [blockLaurentPolyToGerm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨r, hr⟩
  dsimp only at hr
  have := r.isLt
  exact hℓ (by omega)

/-- A matrix germ supported in the interval is recovered by evaluating its coefficient tuple. -/
theorem _root_.Matrix.blockLaurentPolyToGerm_meromorphicLaurentCoeff {m n : ℤ}
    (Y : Matrix α β (meromorphicGerms K 0))
    (hY : ∀ ℓ : ℤ, ¬(-n ≤ ℓ ∧ ℓ < -m) → Y.meromorphicLaurentCoeff ℓ = 0) :
    blockLaurentPolyToGerm m n (fun r ↦ Y.meromorphicLaurentCoeff ((r : ℤ) - n)) = Y := by
  refine meromorphicLaurentCoeff_injective (funext fun ℓ ↦ ?_)
  by_cases hℓ : -n ≤ ℓ ∧ ℓ < -m
  · let r : Fin (n - m).toNat := ⟨(ℓ + n).toNat, by omega⟩
    have hdegree : (r : ℤ) - n = ℓ := by dsimp [r]; omega
    exact hdegree ▸ meromorphicLaurentCoeff_blockLaurentPolyToGerm_fin m n _ r
  · rw [meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero _ hℓ, hY ℓ hℓ]

/-- A matrix germ lies in the range of `blockLaurentPolyToGerm m n` exactly when every
coefficient matrix outside `-n ≤ ℓ < -m` is zero. -/
theorem mem_range_blockLaurentPolyToGerm_iff {m n : ℤ} (Y : Matrix α β (meromorphicGerms K 0)) :
    Y ∈ LinearMap.range (blockLaurentPolyToGerm m n) ↔
      ∀ ℓ : ℤ, ¬(-n ≤ ℓ ∧ ℓ < -m) → Y.meromorphicLaurentCoeff ℓ = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ ℓ hℓ
    exact meromorphicLaurentCoeff_blockLaurentPolyToGerm_eq_zero u hℓ
  · intro hY
    exact ⟨_, Y.blockLaurentPolyToGerm_meromorphicLaurentCoeff hY⟩

/-- Laurent expansion of a constant matrix times an integral power of the coordinate. -/
theorem map_laurentSeries_coordinate_zpow_smul (k : ℤ) (C : Matrix α β K) :
    (coordinate (0 : K) ^ k • C.map (algebraMap K (meromorphicGerms K 0))).map
       (laurentSeries (0 : K)) =
      HahnSeries.single k (1 : K) • C.map HahnSeries.C := by
  ext i j : 1
  simp [LaurentSeries.algebraMap_apply]

open Matrix in
/-- A formal matrix supported in finitely many degrees is the Laurent expansion of a germ
matrix. -/
theorem exists_map_laurentSeries_of_finite_support {X : Matrix α β K⸨X⸩}
    (h : (Function.support (fun k : ℤ ↦ X.map fun f ↦ f.coeff k)).Finite) :
    ∃ Y : Matrix α β (meromorphicGerms K 0), Y.map (laurentSeries 0) = X := by
  let F := Finsupp.ofSupportFinite _ h
  refine ⟨matrixOfLaurentCoeffs F, ?_⟩
  ext i j k
  rw [Matrix.map_apply, ← meromorphicLaurentCoeff_apply,
    meromorphicLaurentCoeff_matrixOfLaurentCoeffs]
  simp only [F, Finsupp.ofSupportFinite_coe, Matrix.map_apply]

end TauCeti.meromorphicGerms
