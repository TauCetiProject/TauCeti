/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Analytic.Constructions
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Analysis.Complex.Taylor.Basic
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.Data.Nat.Choose.Sum
/-!
# Nilpotent-indicial analytic gauges
Constructs arbitrary-rank nilpotent regular-singular matrix gauges.
Primary roadmap: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`;
accepted PR `5007`.
Accepted source packet SHA-256: `a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
For `A ^ k = 0`, the inverse is `∑ j ∈ Finset.range k, (n⁻¹) ^ (j + 1) • A ^ j`.
For `A = ad N`, use `k = 2 * ℓ - 1`. -/
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology
open Filter Metric
attribute [-instance] instTopologicalSpaceMatrix
namespace TauCeti
@[expose] public section
section FiniteInverse
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
/-- The finite geometric inverse polynomial for `n • 1 - A`, evaluated at `x`. -/
noncomputable def finiteNilpotentInverseApply (n : ℂ) (A : Module.End ℂ E) (k : ℕ) (x : E) : E :=
  ∑ j ∈ Finset.range k, (n⁻¹) ^ (j + 1) • (A ^ j) x
theorem finiteNilpotentInverseApply_zero (n : ℂ) (A : Module.End ℂ E) (x : E) :
    finiteNilpotentInverseApply n A 0 x = 0 := by simp [finiteNilpotentInverseApply]
theorem finiteNilpotentInverseApply_succ (n : ℂ) (A : Module.End ℂ E) (k : ℕ) (x : E) :
    finiteNilpotentInverseApply n A (k + 1) x = finiteNilpotentInverseApply n A k x +
      (n⁻¹) ^ (k + 1) • (A ^ k) x := by simp [finiteNilpotentInverseApply, Finset.sum_range_succ]
/-- The telescoping identity behind the exact finite inverse polynomial. -/
theorem smul_sub_apply_finiteNilpotentInverse (n : ℂ) (hn : n ≠ 0) (A : Module.End ℂ E)
    (k : ℕ) (x : E) :
    n • finiteNilpotentInverseApply n A k x -
        A (finiteNilpotentInverseApply n A k x) =
      x - (n⁻¹) ^ k • (A ^ k) x := by
  induction k with
  | zero => simp [finiteNilpotentInverseApply]
  | succ k ih =>
      rw [finiteNilpotentInverseApply_succ]
      simp only [map_add, map_smul, pow_succ', mul_apply_eq_comp]
      have hcoeff : n * (n⁻¹ * (n⁻¹) ^ k) = (n⁻¹) ^ k := by
        rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      rw [smul_add, smul_smul, hcoeff]
      have hpow : A ((A ^ k) x) = (A ^ (k + 1)) x := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hpow]
      calc
        n • finiteNilpotentInverseApply n A k x + (n⁻¹) ^ k • (A ^ k) x -
              (A (finiteNilpotentInverseApply n A k x) +
                (n⁻¹ * (n⁻¹) ^ k) • (A ^ (k + 1)) x) =
            (n • finiteNilpotentInverseApply n A k x -
                A (finiteNilpotentInverseApply n A k x)) +
              (n⁻¹) ^ k • (A ^ k) x -
                (n⁻¹ * (n⁻¹) ^ k) • (A ^ (k + 1)) x := by module
        _ = (x - (n⁻¹) ^ k • (A ^ k) x) +
              (n⁻¹) ^ k • (A ^ k) x -
                (n⁻¹ * (n⁻¹) ^ k) • (A ^ (k + 1)) x := by rw [ih]
        _ = x - (n⁻¹ * (n⁻¹) ^ k) • (A ^ (k + 1)) x := by module
/-- If `A` is nilpotent, the finite polynomial is a left inverse of `n • 1 - A`. -/
theorem smul_sub_apply_finiteNilpotentInverse_of_pow_eq_zero (n : ℂ) (hn : n ≠ 0)
    (A : Module.End ℂ E) (k : ℕ) (hA : A ^ k = 0) (x : E) :
    n • finiteNilpotentInverseApply n A k x - A (finiteNilpotentInverseApply n A k x) = x := by
  rw [smul_sub_apply_finiteNilpotentInverse n hn A k x, hA]; simp
/-- The same telescoping polynomial is also a right inverse, making the recursion unique. -/
theorem finiteNilpotentInverseApply_smul_sub_apply (n : ℂ) (hn : n ≠ 0) (A : Module.End ℂ E)
    (k : ℕ) (x : E) :
    finiteNilpotentInverseApply n A k (n • x - A x) = x - (n⁻¹) ^ k • (A ^ k) x := by
  induction k with
  | zero => simp [finiteNilpotentInverseApply]
  | succ k ih =>
      rw [finiteNilpotentInverseApply_succ, ih]
      simp only [map_sub, map_smul, pow_succ, mul_apply_eq_comp]
      have _hcoeff : (n⁻¹) ^ (k + 1) * n = (n⁻¹) ^ k := by rw [pow_succ]; field_simp
      rw [smul_sub, smul_smul]
      have hcoeff' : n⁻¹ ^ k * n⁻¹ * n = n⁻¹ ^ k := by
        rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
      rw [hcoeff']
      have hpow : (A ^ k) (A x) = (A ^ (k + 1)) x := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [hpow]
      module
theorem finiteNilpotentInverseApply_smul_sub_apply_of_pow_eq_zero (n : ℂ) (hn : n ≠ 0)
    (A : Module.End ℂ E) (k : ℕ) (hA : A ^ k = 0) (x : E) :
    finiteNilpotentInverseApply n A k (n • x - A x) = x := by
  rw [finiteNilpotentInverseApply_smul_sub_apply n hn A k x, hA]; simp
end FiniteInverse
section Commutator
open scoped Matrix.Norms.Operator
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- Left multiplication by a matrix, as a complex-linear endomorphism. -/
def matrixLeftMulEnd (N : Matrix d d ℂ) : Module.End ℂ (Matrix d d ℂ) where
  toFun X := N * X
  map_add' X Y := Matrix.mul_add N X Y
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul]
/-- Right multiplication by a matrix, as a complex-linear endomorphism. -/
def matrixRightMulEnd (N : Matrix d d ℂ) : Module.End ℂ (Matrix d d ℂ) where
  toFun X := X * N
  map_add' X Y := Matrix.add_mul X Y N
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.smul_mul]
/-- Left multiplication, now packaged continuously for analytic power-series composition. -/
noncomputable def matrixLeftMulCLM (N : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  ContinuousLinearMap.mul ℂ (Matrix d d ℂ) N
/-- Right multiplication, packaged continuously for analytic power-series composition. -/
noncomputable def matrixRightMulCLM (N : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  (ContinuousLinearMap.mul ℂ (Matrix d d ℂ)).flip N
@[simp] theorem matrixLeftMulCLM_apply (N X : Matrix d d ℂ) : matrixLeftMulCLM N X = N * X := rfl
/-- A matrix acts continuously and linearly by left multiplication. -/
noncomputable def matrixLeftMulCLMCLM :
    Matrix d d ℂ →L[ℂ] (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) :=
  ContinuousLinearMap.mul ℂ (Matrix d d ℂ)
omit [DecidableEq d] in
@[simp] theorem matrixLeftMulEnd_apply (N X : Matrix d d ℂ) : matrixLeftMulEnd N X = N * X := rfl
omit [DecidableEq d] in
@[simp] theorem matrixRightMulEnd_apply (N X : Matrix d d ℂ) : matrixRightMulEnd N X = X * N := rfl
@[simp] theorem matrixRightMulCLM_apply (N X : Matrix d d ℂ) : matrixRightMulCLM N X = X * N := rfl
@[simp] theorem matrixLeftMulCLMCLM_apply (N : Matrix d d ℂ) :
    matrixLeftMulCLMCLM N = matrixLeftMulCLM N := by ext X; rfl
/-- Matrix-vector multiplication as a continuous linear map. -/
noncomputable def matrixMulVecCLM (A : Matrix d d ℂ) : (d → ℂ) →L[ℂ] (d → ℂ) :=
  LinearMap.toContinuousLinearMap A.mulVecLin
/-- The matrix-to-operator form of matrix-vector multiplication. -/
noncomputable def matrixMulVecCLMCLM :
    Matrix d d ℂ →L[ℂ] ((d → ℂ) →L[ℂ] (d → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixMulVecCLM
      map_add' := fun A B ↦ by ext v i; simp [matrixMulVecCLM]
      map_smul' := fun c A ↦ by ext v i; simp [matrixMulVecCLM] }
omit [DecidableEq d] in
@[simp] theorem matrixMulVecCLM_apply (A : Matrix d d ℂ) (v : d → ℂ) :
    matrixMulVecCLM A v = A *ᵥ v := rfl
@[simp] theorem matrixMulVecCLMCLM_apply (A : Matrix d d ℂ) :
    matrixMulVecCLMCLM A = matrixMulVecCLM A := rfl
@[simp]
theorem matrixLeftMulEnd_pow_apply (N X : Matrix d d ℂ) (k : ℕ) :
    (matrixLeftMulEnd N ^ k) X = N ^ k * X := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, matrixLeftMulEnd_apply, ih]
      simp only [pow_succ]
      rw [Matrix.mul_assoc]
@[simp]
theorem matrixRightMulEnd_pow_apply (N X : Matrix d d ℂ) (k : ℕ) :
    (matrixRightMulEnd N ^ k) X = X * N ^ k := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, matrixRightMulEnd_apply, ih]
      rw [pow_succ']
      simp only [Matrix.mul_assoc]
omit [DecidableEq d] in
theorem matrixLeftMulEnd_commute_matrixRightMulEnd (N : Matrix d d ℂ) :
    Commute (matrixLeftMulEnd N) (matrixRightMulEnd N) := by
  change matrixLeftMulEnd N * matrixRightMulEnd N = matrixRightMulEnd N * matrixLeftMulEnd N
  apply LinearMap.ext; intro X
  simp only [mul_apply_eq_comp, matrixLeftMulEnd_apply, matrixRightMulEnd_apply]
  rw [Matrix.mul_assoc]
/-- The commutator endomorphism `ad N : X ↦ N X - X N`. -/
def matrixCommutatorEnd (N : Matrix d d ℂ) : Module.End ℂ (Matrix d d ℂ) where
  toFun X := N * X - X * N
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
    module
omit [DecidableEq d] in
@[simp] theorem matrixCommutatorEnd_apply (N X : Matrix d d ℂ) :
    matrixCommutatorEnd N X = N * X - X * N := rfl
omit [DecidableEq d] in
theorem matrixCommutatorEnd_eq_sub (N : Matrix d d ℂ) :
    matrixCommutatorEnd N = matrixLeftMulEnd N - matrixRightMulEnd N := by
  apply LinearMap.ext; intro X; rfl
theorem matrixLeftMulEnd_pow_eq_zero {N : Matrix d d ℂ} {k : ℕ} (hN : N ^ k = 0) :
    matrixLeftMulEnd N ^ k = 0 := by
  apply LinearMap.ext; intro X; simp [hN]
theorem matrixRightMulEnd_pow_eq_zero {N : Matrix d d ℂ} {k : ℕ} (hN : N ^ k = 0) :
    matrixRightMulEnd N ^ k = 0 := by
  apply LinearMap.ext; intro X; simp [hN]
/-- If `N ^ ℓ = 0`, its commutator has exponent `2 * ℓ - 1`. -/
theorem matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero {N : Matrix d d ℂ} {ℓ : ℕ}
    (hN : N ^ ℓ = 0) :
    matrixCommutatorEnd N ^ (2 * ℓ - 1) = 0 := by
  rw [matrixCommutatorEnd_eq_sub, sub_eq_add_neg,
    (matrixLeftMulEnd_commute_matrixRightMulEnd N).neg_right.add_pow]
  apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi; by_cases hleft : ℓ ≤ i
  · have hNi : N ^ i = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hleft
      rw [pow_add, hN, zero_mul]
    have hLi : matrixLeftMulEnd N ^ i = 0 := matrixLeftMulEnd_pow_eq_zero hNi
    simp [hLi]
  · have _hiℓ : i < ℓ := Nat.lt_of_not_ge hleft
    have hright : ℓ ≤ 2 * ℓ - 1 - i := by omega
    have hNj : N ^ (2 * ℓ - 1 - i) = 0 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hright
      rw [hj, pow_add, hN, zero_mul]
    have hRi : matrixRightMulEnd N ^ (2 * ℓ - 1 - i) = 0 :=
      matrixRightMulEnd_pow_eq_zero hNj
    rw [neg_pow]
    simp [hRi]
omit [DecidableEq d] in
/-- The exact finite inverse of `n I - ad N`, once commutator nilpotence is known. -/
theorem matrix_finite_commutator_inverse (n : ℕ) (hn : 0 < n) (N X : Matrix d d ℂ)
    (k : ℕ) (hN : matrixCommutatorEnd N ^ k = 0) :
    (n : ℂ) • finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) k X -
        matrixCommutatorEnd N
          (finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) k X) = X := by
  apply smul_sub_apply_finiteNilpotentInverse_of_pow_eq_zero
  · exact_mod_cast hn.ne'
  · exact hN
/-- The finite inverse with the exponent derived directly from `N ^ ℓ = 0`. -/
theorem matrix_finite_commutator_inverse_of_pow_eq_zero (n : ℕ) (hn : 0 < n)
    (N X : Matrix d d ℂ) (ℓ : ℕ) (hN : N ^ ℓ = 0) :
    (n : ℂ) •
          finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) (2 * ℓ - 1) X -
        matrixCommutatorEnd N
          (finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) (2 * ℓ - 1) X) = X := by
  exact matrix_finite_commutator_inverse n hn N X (2 * ℓ - 1)
    (matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero hN)
section NormBounds
open scoped Matrix.Norms.Operator
/-- The elementary operator bound for one commutator. -/
theorem norm_matrixCommutatorEnd_apply_le (N X : Matrix d d ℂ) :
    ‖matrixCommutatorEnd N X‖ ≤ (2 * ‖N‖) * ‖X‖ := by rw [matrixCommutatorEnd_apply]; calc
    ‖N * X - X * N‖ ≤ ‖N * X‖ + ‖X * N‖ := norm_sub_le _ _
    _ ≤ ‖N‖ * ‖X‖ + ‖X‖ * ‖N‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (2 * ‖N‖) * ‖X‖ := by ring
/-- Iterating the commutator costs at most a geometric factor `(2 ‖N‖)^j`. -/
theorem norm_matrixCommutatorEnd_pow_apply_le (N X : Matrix d d ℂ) (j : ℕ) :
    ‖(matrixCommutatorEnd N ^ j) X‖ ≤ (2 * ‖N‖) ^ j * ‖X‖ := by
  induction j generalizing X with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, mul_apply_eq_comp]
      calc
        ‖(matrixCommutatorEnd N ^ j) (matrixCommutatorEnd N X)‖ ≤
            (2 * ‖N‖) ^ j * ‖matrixCommutatorEnd N X‖ := ih _
        _ ≤ (2 * ‖N‖) ^ j * ((2 * ‖N‖) * ‖X‖) :=
          mul_le_mul_of_nonneg_left (norm_matrixCommutatorEnd_apply_le N X) (by positivity)
        _ = (2 * ‖N‖) ^ (j + 1) * ‖X‖ := by ring
/-- A termwise coefficient bound for the constructed finite inverse. -/
theorem norm_finiteNilpotentInverseApply_le (n : ℕ) (N X : Matrix d d ℂ) (k : ℕ) :
    ‖finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) k X‖ ≤
      ∑ j ∈ Finset.range k,
        ‖((n : ℂ)⁻¹)‖ ^ (j + 1) * ((2 * ‖N‖) ^ j * ‖X‖) := by rw [finiteNilpotentInverseApply]; calc
    ‖∑ j ∈ Finset.range k,
        ((n : ℂ)⁻¹) ^ (j + 1) • (matrixCommutatorEnd N ^ j) X‖ ≤
        ∑ j ∈ Finset.range k,
          ‖((n : ℂ)⁻¹) ^ (j + 1) • (matrixCommutatorEnd N ^ j) X‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range k,
        ‖((n : ℂ)⁻¹)‖ ^ (j + 1) * ((2 * ‖N‖) ^ j * ‖X‖) := by
      apply Finset.sum_le_sum; intro j _hj
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left (norm_matrixCommutatorEnd_pow_apply_le N X j)
        (pow_nonneg (norm_nonneg _) _)
/-- The scalar norm of the explicitly constructed finite inverse polynomial. -/
noncomputable def nilpotentInverseNormWeight (n : ℕ) (N : Matrix d d ℂ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ‖((n : ℂ)⁻¹)‖ ^ (j + 1) * (2 * ‖N‖) ^ j
/-- The `n`-independent geometric constant in the inverse bound. -/
noncomputable def nilpotentInverseNormConstant (N : Matrix d d ℂ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (2 * ‖N‖) ^ j
theorem nilpotentInverseNormWeight_nonneg (n : ℕ) (N : Matrix d d ℂ) (k : ℕ) :
    0 ≤ nilpotentInverseNormWeight n N k := by
  apply Finset.sum_nonneg; intro j _hj; positivity
theorem nilpotentInverseNormConstant_nonneg (N : Matrix d d ℂ) (k : ℕ) :
    0 ≤ nilpotentInverseNormConstant N k := by
  apply Finset.sum_nonneg; intro j _hj; positivity
/-- The essential `1 / n` decay of the explicitly constructed inverse. -/
theorem nilpotentInverseNormWeight_le_inv_mul_constant (n : ℕ) (hn : 0 < n)
    (N : Matrix d d ℂ) (k : ℕ) :
    nilpotentInverseNormWeight n N k ≤
      (n : ℝ)⁻¹ * nilpotentInverseNormConstant N k := by
  have hn_norm : ‖(n : ℂ)‖ = (n : ℝ) := mod_cast Complex.norm_natCast n
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv_nonneg : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hinv_le_one : (n : ℝ)⁻¹ ≤ 1 := by
    calc
      (n : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ * n := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hn_one hinv_nonneg
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hpow (j : ℕ) : ((n : ℝ)⁻¹) ^ (j + 1) ≤ (n : ℝ)⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ]
        calc
          ((n : ℝ)⁻¹) ^ (j + 1) * (n : ℝ)⁻¹ ≤
              (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right ih hinv_nonneg
          _ ≤ (n : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hinv_le_one hinv_nonneg
          _ = (n : ℝ)⁻¹ := mul_one _
  rw [nilpotentInverseNormWeight, nilpotentInverseNormConstant, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _hj
  rw [norm_inv, hn_norm]; exact mul_le_mul_of_nonneg_right (hpow j) (by positivity)
theorem norm_finiteNilpotentInverseApply_le_weight (n : ℕ) (N X : Matrix d d ℂ)
    (k : ℕ) :
    ‖finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) k X‖ ≤
      nilpotentInverseNormWeight n N k * ‖X‖ := by
  refine (norm_finiteNilpotentInverseApply_le n N X k).trans_eq ?_;
    rw [nilpotentInverseNormWeight, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _hj; ring
/-- The finite inverse has the uniform `1 / n` bound used by the Cauchy majorant. -/
theorem norm_finiteNilpotentInverseApply_le_inv_mul_constant (n : ℕ) (hn : 0 < n)
    (N X : Matrix d d ℂ) (k : ℕ) :
    ‖finiteNilpotentInverseApply (n : ℂ) (matrixCommutatorEnd N) k X‖ ≤
      (n : ℝ)⁻¹ * nilpotentInverseNormConstant N k * ‖X‖ := by
  exact (norm_finiteNilpotentInverseApply_le_weight n N X k).trans
    (mul_le_mul_of_nonneg_right
      (nilpotentInverseNormWeight_le_inv_mul_constant n hn N k) (norm_nonneg X))
end NormBounds
end Commutator
section AnalyticMatrixMultiplication
open scoped Matrix.Norms.Operator
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- Left multiplication, continuous for the operator norm. -/
noncomputable def matrixLeftMulAnalyticCLM (N : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  LinearMap.toContinuousLinearMap (matrixLeftMulEnd N)
/-- Right multiplication, continuous for the operator norm. -/
noncomputable def matrixRightMulAnalyticCLM (N : Matrix d d ℂ) :
    Matrix d d ℂ →L[ℂ] Matrix d d ℂ :=
  LinearMap.toContinuousLinearMap (matrixRightMulEnd N)
/-- The operator-norm continuous bilinear matrix product. -/
noncomputable def matrixLeftMulAnalyticCLMCLM :
    Matrix d d ℂ →L[ℂ] (Matrix d d ℂ →L[ℂ] Matrix d d ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixLeftMulAnalyticCLM
      map_add' := fun A B ↦ by
        apply ContinuousLinearMap.ext
        exact fun X ↦ Matrix.add_mul A B X
      map_smul' := fun c A ↦ by
        apply ContinuousLinearMap.ext
        exact fun X ↦ Matrix.smul_mul c A X }
@[simp] theorem matrixLeftMulAnalyticCLM_apply (N X : Matrix d d ℂ) :
    matrixLeftMulAnalyticCLM N X = N * X := rfl
@[simp] theorem matrixRightMulAnalyticCLM_apply (N X : Matrix d d ℂ) :
    matrixRightMulAnalyticCLM N X = X * N := rfl
@[simp] theorem matrixLeftMulAnalyticCLMCLM_apply (N : Matrix d d ℂ) :
    matrixLeftMulAnalyticCLMCLM N = matrixLeftMulAnalyticCLM N := by ext X; rfl
end AnalyticMatrixMultiplication
section AnalyticInput
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- The Taylor coefficients at the origin of an analytic matrix-valued function. -/
noncomputable def analyticMatrixTaylorCoeff (Bfun : ℂ → Matrix d d ℂ) (n : ℕ) :
    Matrix d d ℂ :=
  (n.factorial : ℂ)⁻¹ • iteratedDeriv n Bfun 0
omit [DecidableEq d] in
@[simp]
theorem analyticMatrixTaylorCoeff_zero (Bfun : ℂ → Matrix d d ℂ) :
    analyticMatrixTaylorCoeff Bfun 0 = Bfun 0 := by
  simp [analyticMatrixTaylorCoeff]
/-- An analytic coefficient matrix is represented by its normalized Taylor coefficients. -/
theorem hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff
    {Bfun : ℂ → Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R) :
    HasFPowerSeriesOnBall Bfun
      (TauCeti.mkPiRingSeries ℂ (analyticMatrixTaylorCoeff Bfun)) 0 R := by
  change HasFPowerSeriesOnBall Bfun
    (TauCeti.mkPiRingSeries ℂ (fun n ↦ (n.factorial : ℂ)⁻¹ • iteratedDeriv n Bfun 0)) 0 R
  exact hB.hasFPowerSeriesOnBall_eball hR
end AnalyticInput
section GaugeCoefficients
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- Gauge coefficients constructed recursively from `B`; `k` is a nilpotence exponent for `ad N`. -/
noncomputable def nilpotentGaugeCoeff (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ)
    (k : ℕ) : ℕ → Matrix d d ℂ
  | 0 => 1
  | n + 1 =>
      finiteNilpotentInverseApply (n + 1 : ℂ) (matrixCommutatorEnd N) k
        (∑ m ∈ Finset.range (n + 1), B (m + 1) * nilpotentGaugeCoeff B N k (n - m))
termination_by n => n
decreasing_by omega
@[simp]
theorem nilpotentGaugeCoeff_zero (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k : ℕ) :
    nilpotentGaugeCoeff B N k 0 = 1 := by rw [nilpotentGaugeCoeff]
theorem nilpotentGaugeCoeff_succ (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ)
    (k n : ℕ) :
    nilpotentGaugeCoeff B N k (n + 1) =
      finiteNilpotentInverseApply (n + 1 : ℂ) (matrixCommutatorEnd N) k
        (∑ m ∈ Finset.range (n + 1),
          B (m + 1) * nilpotentGaugeCoeff B N k (n - m)) := by
  rw [nilpotentGaugeCoeff]
/-- The coefficients solve `((n + 1) I - ad N) H_(n+1) = ∑ B_(m+1) H_(n-m)`. -/
theorem nilpotentGaugeCoeff_equation (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ)
    (k n : ℕ) (hN : matrixCommutatorEnd N ^ k = 0) :
    (n + 1 : ℂ) • nilpotentGaugeCoeff B N k (n + 1) -
        matrixCommutatorEnd N (nilpotentGaugeCoeff B N k (n + 1)) =
      ∑ m ∈ Finset.range (n + 1), B (m + 1) * nilpotentGaugeCoeff B N k (n - m) := by
  rw [nilpotentGaugeCoeff_succ]
  simpa [Nat.cast_add, Nat.cast_one] using
    matrix_finite_commutator_inverse (n + 1) (Nat.succ_pos n) N _ k hN
/-- The first gauge coefficient has the trace prescribed by the first input coefficient. -/
theorem trace_nilpotentGaugeCoeff_one (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k : ℕ)
    (hN : matrixCommutatorEnd N ^ k = 0) :
    (nilpotentGaugeCoeff B N k 1).trace = (B 1).trace := by
  have h := congrArg Matrix.trace (nilpotentGaugeCoeff_equation B N k 0 hN)
  rw [matrixCommutatorEnd_apply] at h
  simp only [Matrix.trace_sub] at h
  rw [Matrix.trace_mul_comm N (nilpotentGaugeCoeff B N k 1)] at h
  simpa using h
/-- The coefficient equation with the commutator exponent constructed from matrix nilpotence. -/
theorem nilpotentGaugeCoeff_equation_of_pow_eq_zero (B : ℕ → Matrix d d ℂ)
    (N : Matrix d d ℂ) (ℓ n : ℕ) (hN : N ^ ℓ = 0) :
    (n + 1 : ℂ) • nilpotentGaugeCoeff B N (2 * ℓ - 1) (n + 1) -
        matrixCommutatorEnd N (nilpotentGaugeCoeff B N (2 * ℓ - 1) (n + 1)) =
      ∑ m ∈ Finset.range (n + 1),
        B (m + 1) * nilpotentGaugeCoeff B N (2 * ℓ - 1) (n - m) := by
  exact nilpotentGaugeCoeff_equation B N (2 * ℓ - 1) n
    (matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero hN)
/-- The coefficient equation in the unreduced form from `q H' = B H - H (r I + N)`. -/
theorem nilpotentGaugeCoeff_full_equation_succ
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k n : ℕ)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0) :
    (n + 1 : ℂ) • nilpotentGaugeCoeff B N k (n + 1) =
      (∑ m ∈ Finset.range (n + 2),
          B m * nilpotentGaugeCoeff B N k (n + 1 - m)) -
        nilpotentGaugeCoeff B N k (n + 1) * (r • (1 : Matrix d d ℂ) + N) := by
  rw [Finset.sum_range_succ']
  simp only [hB0, Nat.sub_zero]
  have hsum :
      (∑ m ∈ Finset.range (n + 1),
          B (m + 1) * nilpotentGaugeCoeff B N k (n + 1 - (m + 1))) =
        ∑ m ∈ Finset.range (n + 1),
          B (m + 1) * nilpotentGaugeCoeff B N k (n - m) := by
    apply Finset.sum_congr rfl
    intro m _hm
    congr 2
    omega
  rw [hsum]
  have hrec := nilpotentGaugeCoeff_equation B N k n hN
  rw [matrixCommutatorEnd_apply] at hrec
  rw [← hrec]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]; module
/-- All coefficients, including the constant coefficient, satisfy the unreduced gauge equation. -/
theorem nilpotentGaugeCoeff_full_equation
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k : ℕ)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0) (n : ℕ) :
    (n : ℂ) • nilpotentGaugeCoeff B N k n =
      (∑ m ∈ Finset.range (n + 1), B m * nilpotentGaugeCoeff B N k (n - m)) -
        nilpotentGaugeCoeff B N k n * (r • (1 : Matrix d d ℂ) + N) := by
  cases n with
  | zero => simp [hB0]
  | succ n =>
      simpa [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using
        nilpotentGaugeCoeff_full_equation_succ B r N k n hB0 hN
theorem nilpotentGaugeCoeff_full_equation_of_pow_eq_zero
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (ℓ : ℕ)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : N ^ ℓ = 0) (n : ℕ) :
    (n : ℂ) • nilpotentGaugeCoeff B N (2 * ℓ - 1) n =
      (∑ m ∈ Finset.range (n + 1),
          B m * nilpotentGaugeCoeff B N (2 * ℓ - 1) (n - m)) -
        nilpotentGaugeCoeff B N (2 * ℓ - 1) n * (r • (1 : Matrix d d ℂ) + N) := by
  exact nilpotentGaugeCoeff_full_equation B r N (2 * ℓ - 1) hB0
    (matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero hN) n
/-- At each positive index, the coefficient equation uniquely gives the constructed coefficient. -/
theorem nilpotentGaugeCoeff_succ_unique (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ)
    (k n : ℕ) (hN : matrixCommutatorEnd N ^ k = 0) (X : Matrix d d ℂ)
    (hX :
      (n + 1 : ℂ) • X - matrixCommutatorEnd N X =
        ∑ m ∈ Finset.range (n + 1), B (m + 1) * nilpotentGaugeCoeff B N k (n - m)) :
    X = nilpotentGaugeCoeff B N k (n + 1) := by
  calc
    X = finiteNilpotentInverseApply (n + 1 : ℂ) (matrixCommutatorEnd N) k
        ((n + 1 : ℂ) • X - matrixCommutatorEnd N X) := by
          symm
          apply finiteNilpotentInverseApply_smul_sub_apply_of_pow_eq_zero
          · exact_mod_cast (Nat.succ_ne_zero n)
          · exact hN
    _ = finiteNilpotentInverseApply (n + 1 : ℂ) (matrixCommutatorEnd N) k
        (∑ m ∈ Finset.range (n + 1),
          B (m + 1) * nilpotentGaugeCoeff B N k (n - m)) := congrArg _ hX
    _ = nilpotentGaugeCoeff B N k (n + 1) := (nilpotentGaugeCoeff_succ B N k n).symm
/-- Normalization at zero and the coefficient equations uniquely determine the gauge sequence. -/
theorem nilpotentGaugeCoeff_unique (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ)
    (k : ℕ) (hN : matrixCommutatorEnd N ^ k = 0) (G : ℕ → Matrix d d ℂ)
    (hG0 : G 0 = 1)
    (hG : ∀ n : ℕ,
      (n + 1 : ℂ) • G (n + 1) - matrixCommutatorEnd N (G (n + 1)) =
        ∑ m ∈ Finset.range (n + 1), B (m + 1) * G (n - m)) :
    G = nilpotentGaugeCoeff B N k := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simpa using hG0
      | succ n =>
          apply nilpotentGaugeCoeff_succ_unique B N k n hN
          rw [hG]
          apply Finset.sum_congr rfl
          intro m _hm
          rw [ih (n - m) (by omega)]
section GaugeNormBounds
open scoped Matrix.Norms.Operator
/-- The operator norm of the identity is at most one, including the empty-rank case. -/
theorem norm_one_matrix_le : ‖(1 : Matrix d d ℂ)‖ ≤ 1 := by
  classical
  cases isEmpty_or_nonempty d with
  | inl h =>
      let _ := h
      simp [Matrix.linfty_opNorm_def]
  | inr h =>
      let _ := h
      rw [norm_one]
/-- The scalar convolution controlling the recursive gauge coefficients. -/
noncomputable def nilpotentGaugeConvolutionNorm (B : ℕ → Matrix d d ℂ)
    (N : Matrix d d ℂ) (k n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    ‖B (m + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - m)‖
/-- The recursion convolution is bounded by the convolution of actual coefficient norms. -/
theorem norm_nilpotentGaugeCoeff_convolution_le (B : ℕ → Matrix d d ℂ)
    (N : Matrix d d ℂ) (k n : ℕ) :
    ‖∑ m ∈ Finset.range (n + 1), B (m + 1) * nilpotentGaugeCoeff B N k (n - m)‖ ≤
      nilpotentGaugeConvolutionNorm B N k n := by
  calc
    ‖∑ m ∈ Finset.range (n + 1),
        B (m + 1) * nilpotentGaugeCoeff B N k (n - m)‖ ≤
        ∑ m ∈ Finset.range (n + 1),
          ‖B (m + 1) * nilpotentGaugeCoeff B N k (n - m)‖ := norm_sum_le _ _
    _ ≤ nilpotentGaugeConvolutionNorm B N k n := by
      rw [nilpotentGaugeConvolutionNorm]
      apply Finset.sum_le_sum; intro m _hm
      exact norm_mul_le _ _
/-- A coefficient majorant bounds the convolution term at the next index. -/
theorem convolution_mul_pow_le_choose
    (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k n : ℕ)
    {ρ CB : ℝ} {p : ℕ} (hρ : 0 ≤ ρ)
    (hB : ∀ m, ‖B m‖ * ρ ^ m ≤ CB)
    (ih : ∀ m, m ≤ n →
      ‖nilpotentGaugeCoeff B N k m‖ * ρ ^ m ≤ ((m + p).choose p : ℝ)) :
    (∑ s ∈ Finset.range (n + 1),
        ‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖) * ρ ^ (n + 1) ≤
      CB * ∑ s ∈ Finset.range (n + 1), (((n - s) + p).choose p : ℝ) := by
  have hB0 : ‖B 0‖ ≤ CB := by simpa only [pow_zero, mul_one] using hB 0
  have hCB : 0 ≤ CB := (norm_nonneg _).trans hB0
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have hsn : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  calc
    (‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖) * ρ ^ (n + 1) =
        (‖B (s + 1)‖ * ρ ^ (s + 1)) *
          (‖nilpotentGaugeCoeff B N k (n - s)‖ * ρ ^ (n - s)) := by
      rw [show n + 1 = (s + 1) + (n - s) by omega, pow_add]
      ring
    _ ≤ CB * (((n - s) + p).choose p : ℝ) :=
      mul_le_mul (hB (s + 1)) (ih (n - s) (by omega)) (by positivity) hCB

/-- The finite inverse estimate clears the positive successor denominator. -/
theorem succ_mul_norm_nilpotentGaugeCoeff_mul_pow_le
    (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k n : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) :
    (n + 1 : ℝ) * (‖nilpotentGaugeCoeff B N k (n + 1)‖ * ρ ^ (n + 1)) ≤
      nilpotentInverseNormConstant N k *
        ((∑ s ∈ Finset.range (n + 1),
          ‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖) * ρ ^ (n + 1)) := by
  let X : Matrix d d ℂ := ∑ m ∈ Finset.range (n + 1),
    B (m + 1) * nilpotentGaugeCoeff B N k (n - m)
  have hC : 0 ≤ nilpotentInverseNormConstant N k :=
    nilpotentInverseNormConstant_nonneg N k
  have hmain :
      ‖nilpotentGaugeCoeff B N k (n + 1)‖ ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ * nilpotentInverseNormConstant N k *
          (∑ m ∈ Finset.range (n + 1),
            ‖B (m + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - m)‖) := by
    calc
      _ = ‖finiteNilpotentInverseApply (n + 1 : ℂ)
          (matrixCommutatorEnd N) k X‖ := by
        simpa [X] using congrArg norm (nilpotentGaugeCoeff_succ B N k n)
      _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹ * nilpotentInverseNormConstant N k) * ‖X‖ := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          norm_finiteNilpotentInverseApply_le_inv_mul_constant
            (d := d) (n + 1) (Nat.succ_pos n) N X k
      _ ≤ (((n + 1 : ℕ) : ℝ)⁻¹ * nilpotentInverseNormConstant N k) *
          nilpotentGaugeConvolutionNorm B N k n := by
        apply mul_le_mul_of_nonneg_left _
        · exact mul_nonneg (inv_nonneg.mpr (by positivity)) hC
        · simpa [X] using norm_nilpotentGaugeCoeff_convolution_le B N k n
      _ = _ := by simp [nilpotentGaugeConvolutionNorm, mul_assoc]
  calc
    _ ≤ (n + 1 : ℝ) *
        ((((n + 1 : ℕ) : ℝ)⁻¹ * nilpotentInverseNormConstant N k *
          (∑ s ∈ Finset.range (n + 1),
            ‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖)) *
              ρ ^ (n + 1)) := by gcongr
    _ = _ := by field_simp; push_cast; ring

/-- The chosen natural exponent absorbs the inverse constant in the binomial majorant. -/
theorem constant_mul_convolution_le_choose
    (N : Matrix d d ℂ) (k n : ℕ) {CB : ℝ} {p : ℕ}
    (hp : nilpotentInverseNormConstant N k * CB ≤ p) :
    nilpotentInverseNormConstant N k *
        (CB * ∑ s ∈ Finset.range (n + 1), (((n - s) + p).choose p : ℝ)) ≤
      (n + 1 : ℝ) * (((n + 1 + p).choose p : ℕ) : ℝ) := by
  have hreflect :
      (∑ s ∈ Finset.range (n + 1), (((n - s) + p).choose p : ℝ)) =
        ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ) := by
    simpa only [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun s : ℕ ↦ ((s + p).choose p : ℝ)) (n + 1))
  have hchoose :
      (p : ℝ) * ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ) ≤
        (n + 1 : ℝ) * (((n + 1 + p).choose p : ℕ) : ℝ) := by
    have h :
        (1 : ℝ) + (p : ℝ) *
            ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ) ≤
          (n + 1 : ℝ) * (((n + 1 + p).choose p : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_add_mul_sum_range_add_choose_le n p
    linarith
  rw [hreflect]
  calc
    nilpotentInverseNormConstant N k *
          (CB * ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ)) =
        (nilpotentInverseNormConstant N k * CB) *
          ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ) := by ring
    _ ≤ (p : ℝ) * ∑ s ∈ Finset.range (n + 1), ((s + p).choose p : ℝ) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ _ := hchoose

/-- Cauchy's estimate and the constructed `1 / n` inverse bound give a polynomial majorant. -/
theorem norm_nilpotentGaugeCoeff_mul_pow_le_choose
    (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k : ℕ)
    {ρ CB : ℝ} {p : ℕ}
    (hρ : 0 ≤ ρ)
    (hB : ∀ n, ‖B n‖ * ρ ^ n ≤ CB)
    (hp : nilpotentInverseNormConstant N k * CB ≤ p) (n : ℕ) :
    ‖nilpotentGaugeCoeff B N k n‖ * ρ ^ n ≤ ((n + p).choose p : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          simpa only [nilpotentGaugeCoeff_zero, pow_zero, mul_one, Nat.zero_add,
            Nat.choose_self, Nat.cast_one] using norm_one_matrix_le (d := d)
      | succ n =>
          have hn_pos : (0 : ℝ) < n + 1 := by positivity
          have hconv :
              (∑ s ∈ Finset.range (n + 1),
                  ‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖) * ρ ^ (n + 1) ≤
                CB * ∑ s ∈ Finset.range (n + 1), (((n - s) + p).choose p : ℝ) :=
            convolution_mul_pow_le_choose B N k n hρ hB fun m hm ↦ ih m (by omega)
          have hcleared :
              (n + 1 : ℝ) *
                  (‖nilpotentGaugeCoeff B N k (n + 1)‖ * ρ ^ (n + 1)) ≤
                (n + 1 : ℝ) * (((n + 1 + p).choose p : ℕ) : ℝ) := by
            calc
              _ ≤ nilpotentInverseNormConstant N k *
                  ((∑ s ∈ Finset.range (n + 1),
                    ‖B (s + 1)‖ * ‖nilpotentGaugeCoeff B N k (n - s)‖) *
                      ρ ^ (n + 1)) :=
                succ_mul_norm_nilpotentGaugeCoeff_mul_pow_le B N k n ρ hρ
              _ ≤ nilpotentInverseNormConstant N k *
                  (CB * ∑ s ∈ Finset.range (n + 1), (((n - s) + p).choose p : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hconv
                  (nilpotentInverseNormConstant_nonneg N k)
              _ ≤ (n + 1 : ℝ) * (((n + 1 + p).choose p : ℕ) : ℝ) :=
                constant_mul_convolution_le_choose N k n hp
          exact le_of_mul_le_mul_left hcleared hn_pos
end GaugeNormBounds
/-- The gauge has the full input radius, without assuming summability or a pre-existing gauge. -/
theorem le_radius_mkPiRingSeries_nilpotentGaugeCoeff
    (B : ℕ → Matrix d d ℂ) (N : Matrix d d ℂ) (k : ℕ) {r : ℝ≥0∞}
    (hB : r ≤ (mkPiRingSeries ℂ B).radius) :
    r ≤ (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun R hRr ↦ ?_; rcases eq_or_ne R 0 with rfl | hR0
  · simp
  obtain ⟨ρ, hRρ_coe, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hRr
  have hRρ : (R : ℝ) < ρ := ENNReal.coe_lt_coe.mp hRρ_coe
  have hR_pos : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR0)
  have hρ_pos : (0 : ℝ) < ρ := hR_pos.trans hRρ
  obtain ⟨CB, _, hCB⟩ :=
    (mkPiRingSeries ℂ B).norm_mul_pow_le_of_lt_radius (hρr.trans_le hB)
  simp only [norm_mkPiRingSeries] at hCB
  let CBop : ℝ := CB
  have hCBop (n : ℕ) :
      (open scoped Matrix.Norms.Operator in ‖B n‖) * ρ ^ n ≤ CBop := by
    exact hCB n
  obtain ⟨p, hp⟩ := exists_nat_ge (nilpotentInverseNormConstant N k * CBop)
  let q : ℝ := R / ρ; have hq_pos : 0 < q := div_pos hR_pos hρ_pos
  have hR : (R : ℝ) = ρ * q := (mul_div_cancel₀ _ hρ_pos.ne').symm; have hq_norm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_pos.le]; exact (div_lt_one hρ_pos).mpr hRρ
  have hchoose_sum := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) p hq_norm
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hchoose_sum
  have hcoeffop := norm_nilpotentGaugeCoeff_mul_pow_le_choose
    B N k hρ_pos.le hCBop hp n
  have hcoeff : ‖nilpotentGaugeCoeff B N k n‖ * ρ ^ n ≤ ((n + p).choose p : ℝ) :=
    hcoeffop
  rw [norm_mkPiRingSeries, hR, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hq_pos.le n)
/-- The actual holomorphic gauge obtained by summing the constructed coefficients. -/
noncomputable def nilpotentAnalyticGauge (B : ℕ → Matrix d d ℂ)
    (N : Matrix d d ℂ) (k : ℕ) (q : ℂ) : Matrix d d ℂ :=
  (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).sum q
/-- Coefficients of every ordinary derivative of the constructed gauge. -/
noncomputable def nilpotentGaugeDerivCoeff (B : ℕ → Matrix d d ℂ)
    (N : Matrix d d ℂ) (k : ℕ) : ℕ → ℕ → Matrix d d ℂ
  | 0 => nilpotentGaugeCoeff B N k
  | m + 1 => fun n ↦ ((n : ℂ) + 1) • nilpotentGaugeDerivCoeff B N k m (n + 1)
/-- The constructed gauge is represented by its power series on the entire input disc. -/
theorem hasFPowerSeriesOnBall_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall (nilpotentAnalyticGauge B N k)
      (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)) 0 R := by
  have hr : R ≤ (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).radius :=
    le_radius_mkPiRingSeries_nilpotentGaugeCoeff B N k hB.r_le
  change HasFPowerSeriesOnBall
    (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).sum
    (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)) 0 R
  exact ((mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).hasFPowerSeriesOnBall
    (hB.r_pos.trans_le hr)).mono hB.r_pos hr
/-- Every iterated derivative has its termwise differentiated series on the full input disc. -/
theorem hasFPowerSeriesOnBall_iterate_deriv_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k m : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall
      ((deriv : (ℂ → Matrix d d ℂ) → ℂ → Matrix d d ℂ)^[m]
        (nilpotentAnalyticGauge B N k))
      (mkPiRingSeries ℂ (nilpotentGaugeDerivCoeff B N k m)) 0 R := by
  induction m with
  | zero =>
      simpa [nilpotentGaugeDerivCoeff] using
        hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  | succ m ih =>
      simpa [Function.iterate_succ_apply', nilpotentGaugeDerivCoeff] using ih.deriv
/-- Every derivative coefficient series converges normally on each strict compact subdisc. -/
theorem summable_norm_nilpotentGaugeDerivCoeff_mul_pow
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k m : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {ρ : ℝ≥0} (hρ : (ρ : ℝ≥0∞) < R) :
    Summable fun n ↦ ‖nilpotentGaugeDerivCoeff B N k m n‖ * (ρ : ℝ) ^ n := by
  have hm := hasFPowerSeriesOnBall_iterate_deriv_nilpotentAnalyticGauge
    (N := N) (k := k) (m := m) hB; simpa only [norm_mkPiRingSeries] using
    (mkPiRingSeries ℂ (nilpotentGaugeDerivCoeff B N k m)).summable_norm_mul_pow
      (hρ.trans_le hm.r_le)
/-- Every derivative of the gauge constructed directly from an analytic `Bfun` converges
normally on each strict compact subdisc. -/
theorem summable_norm_analytic_nilpotentGaugeDerivCoeff_mul_pow
    {Bfun : ℂ → Matrix d d ℂ} {N : Matrix d d ℂ}
    {k m : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    {ρ : ℝ≥0} (hρ : (ρ : ℝ≥0∞) < R) :
    Summable fun n ↦
      ‖nilpotentGaugeDerivCoeff (analyticMatrixTaylorCoeff Bfun) N k m n‖ *
        (ρ : ℝ) ^ n := by
  exact summable_norm_nilpotentGaugeDerivCoeff_mul_pow
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR) hρ
theorem nilpotentAnalyticGauge_zero
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    nilpotentAnalyticGauge B N k 0 = 1 := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  simpa using (hH.coeff_zero 1).symm
/-- The constructed holomorphic gauge tends to the identity at the cusp. -/
theorem tendsto_nilpotentAnalyticGauge_zero
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    Filter.Tendsto (nilpotentAnalyticGauge B N k) (𝓝 0) (𝓝 1) := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  rw [← nilpotentAnalyticGauge_zero hB]
  exact (hH.analyticAt_of_mem (mem_eball_self hB.r_pos)).continuousAt
/-- Near the cusp, the constructed gauge has an explicit uniform bound. -/
theorem exists_norm_nilpotentAnalyticGauge_lt
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℂ, ‖q‖ < δ →
      ‖nilpotentAnalyticGauge B N k q‖ < ‖(1 : Matrix d d ℂ)‖ + 1 := by
  have ht := tendsto_nilpotentAnalyticGauge_zero (N := N) (k := k) hB
  rw [Metric.tendsto_nhds_nhds] at ht
  obtain ⟨δ, hδ, hclose⟩ := ht 1 zero_lt_one
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hdist : dist (nilpotentAnalyticGauge B N k q) 1 < 1 :=
    hclose (by simpa [dist_eq_norm] using hq)
  have hsub : ‖nilpotentAnalyticGauge B N k q - 1‖ < 1 := by
    simpa [dist_eq_norm] using hdist
  calc
    ‖nilpotentAnalyticGauge B N k q‖ =
        ‖(nilpotentAnalyticGauge B N k q - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖nilpotentAnalyticGauge B N k q - 1‖ + ‖(1 : Matrix d d ℂ)‖ := norm_add_le _ _
    _ < ‖(1 : Matrix d d ℂ)‖ + 1 := by
      simpa [add_comm] using add_lt_add_right hsub ‖(1 : Matrix d d ℂ)‖

/-- A left-half-plane cutoff makes the holomorphic gauge uniformly bounded. -/
theorem exists_log_cutoff_norm_nilpotentAnalyticGauge_lt
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    ∃ a : ℝ, ∀ z : ℂ, z.re < a →
      ‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ <
        ‖(1 : Matrix d d ℂ)‖ + 1 := by
  obtain ⟨δ, hδ, hH⟩ := exists_norm_nilpotentAnalyticGauge_lt
    (N := N) (k := k) hB
  refine ⟨Real.log δ, fun z hz ↦ hH (Complex.exp z) ?_⟩
  simpa [Complex.norm_exp] using (Real.lt_log_iff_exp_lt hδ).1 hz

/-- The derivative at the origin is the first recursively constructed coefficient. -/
theorem deriv_nilpotentAnalyticGauge_zero
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞} (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    deriv (nilpotentAnalyticGauge B N k) 0 = nilpotentGaugeCoeff B N k 1 := by
  simpa [nilpotentGaugeDerivCoeff] using
    ((hasFPowerSeriesOnBall_iterate_deriv_nilpotentAnalyticGauge
      (N := N) (k := k) (m := 1) hB).coeff_zero 1).symm
/-- The constructed gauge is invertible near zero, the base of the determinant argument. -/
theorem eventually_isUnit_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    ∀ᶠ q in 𝓝 0, IsUnit (nilpotentAnalyticGauge B N k q) := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hdet : ContinuousAt (fun q ↦ (nilpotentAnalyticGauge B N k q).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp
      (hH.analyticAt_of_mem (mem_eball_self hB.r_pos)).continuousAt
  change Filter.Tendsto (fun q ↦ (nilpotentAnalyticGauge B N k q).det) (𝓝 0)
    (𝓝 ((nilpotentAnalyticGauge B N k 0).det)) at hdet
  rw [nilpotentAnalyticGauge_zero hB, Matrix.det_one] at hdet
  have hopen : {z : ℂ | z ≠ 0} ∈ 𝓝 1 :=
    isOpen_compl_singleton.mem_nhds one_ne_zero
  have hne : ∀ᶠ q in 𝓝 0, (nilpotentAnalyticGauge B N k q).det ≠ 0 :=
    hdet.eventually_mem hopen
  filter_upwards [hne] with q hq
  exact (Matrix.isUnit_iff_isUnit_det (nilpotentAnalyticGauge B N k q)).mpr
    (isUnit_iff_ne_zero.mpr hq)
/-- Cauchy-product series for the coefficient function times the constructed gauge. -/
theorem hasFPowerSeriesOnBall_mul_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall (fun q ↦ Bfun q * nilpotentAnalyticGauge B N k q)
      (mkPiRingSeries ℂ fun n ↦ ∑ j ∈ Finset.range (n + 1),
        B (n - j) * nilpotentGaugeCoeff B N k j) 0 R := by
  have hH : HasFPowerSeriesOnBall (nilpotentAnalyticGauge B N k)
      (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)) 0 R :=
    hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hBL := matrixLeftMulAnalyticCLMCLM.comp_hasFPowerSeriesOnBall hB
  simpa only [Function.comp_apply, matrixLeftMulAnalyticCLMCLM_apply,
    matrixLeftMulAnalyticCLM_apply,
    ContinuousLinearMap.compFormalMultilinearSeries_mkPiRingSeries,
    coeff_mkPiRingSeries] using hBL.clm_apply hH
/-- Power series for right multiplication of the gauge by a constant matrix. -/
theorem hasFPowerSeriesOnBall_nilpotentAnalyticGauge_mul_const
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N A : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall (fun q ↦ nilpotentAnalyticGauge B N k q * A)
      (mkPiRingSeries ℂ fun n ↦ nilpotentGaugeCoeff B N k n * A) 0 R := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  simpa [Function.comp_def] using
    (matrixRightMulAnalyticCLM A).comp_hasFPowerSeriesOnBall hH
omit [DecidableEq d] in
/-- The right-hand side of the gauge equation for an arbitrary analytic matrix function. -/
theorem _root_.HasFPowerSeriesOnBall.gaugeEquationRhs
    {Bfun G : ℂ → Matrix d d ℂ} {B C : ℕ → Matrix d d ℂ}
    {A : Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hG : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R) :
    HasFPowerSeriesOnBall (fun q ↦ Bfun q * G q - G q * A)
      (mkPiRingSeries ℂ fun n ↦
        (∑ m ∈ Finset.range (n + 1), B m * C (n - m)) - C n * A) 0 R := by
  classical
  have hBL := matrixLeftMulAnalyticCLMCLM.comp_hasFPowerSeriesOnBall hB
  have hBG : HasFPowerSeriesOnBall (fun q ↦ Bfun q * G q)
      (mkPiRingSeries ℂ fun n ↦ ∑ j ∈ Finset.range (n + 1), B (n - j) * C j) 0 R := by
    simpa only [Function.comp_apply, matrixLeftMulAnalyticCLMCLM_apply,
      matrixLeftMulAnalyticCLM_apply,
      ContinuousLinearMap.compFormalMultilinearSeries_mkPiRingSeries,
      coeff_mkPiRingSeries] using hBL.clm_apply hG
  have hGA : HasFPowerSeriesOnBall (fun q ↦ G q * A)
      (mkPiRingSeries ℂ fun n ↦ C n * A) 0 R := by
    simpa [Function.comp_def] using
      (matrixRightMulAnalyticCLM A).comp_hasFPowerSeriesOnBall hG
  have hrhs := hBG.sub hGA
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B (n - j) * C j) =
        ∑ m ∈ Finset.range (n + 1), B m * C (n - m) := by
    rw [← Finset.sum_range_reflect (fun m ↦ B m * C (n - m)) (n + 1)]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_range] at hm
    congr 2; omega
  have hser :
      (mkPiRingSeries ℂ fun n ↦ ∑ j ∈ Finset.range (n + 1), B (n - j) * C j) -
        (mkPiRingSeries ℂ fun n ↦ C n * A) =
      mkPiRingSeries ℂ (fun n ↦
        (∑ m ∈ Finset.range (n + 1), B m * C (n - m)) - C n * A) := by
    rw [← mkPiRingSeries_sub]
    congr 1
    funext n
    rw [Pi.sub_apply, hsum n]
  exact hser ▸ hrhs

/-- The gauge equation right-hand side has coefficient `n Hₙ`. -/
theorem hasFPowerSeriesOnBall_nilpotentAnalyticGauge_rhs
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0) :
    HasFPowerSeriesOnBall
      (fun q ↦ Bfun q * nilpotentAnalyticGauge B N k q -
        nilpotentAnalyticGauge B N k q * (r • (1 : Matrix d d ℂ) + N))
      (mkPiRingSeries ℂ fun n ↦ (n : ℂ) • nilpotentGaugeCoeff B N k n) 0 R := by
  have hBH := hasFPowerSeriesOnBall_mul_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hHA := hasFPowerSeriesOnBall_nilpotentAnalyticGauge_mul_const
    (N := N) (k := k) (A := r • (1 : Matrix d d ℂ) + N) hB
  have hrhs := hBH.sub hHA
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1),
        B (n - j) * nilpotentGaugeCoeff B N k j) =
      ∑ m ∈ Finset.range (n + 1),
        B m * nilpotentGaugeCoeff B N k (n - m) := by
    rw [← Finset.sum_range_reflect
      (fun m ↦ B m * nilpotentGaugeCoeff B N k (n - m)) (n + 1)]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_range] at hm
    congr 2; omega
  have hser :
      (mkPiRingSeries ℂ fun n ↦ ∑ j ∈ Finset.range (n + 1),
          B (n - j) * nilpotentGaugeCoeff B N k j) -
        (mkPiRingSeries ℂ fun n ↦
          nilpotentGaugeCoeff B N k n * (r • (1 : Matrix d d ℂ) + N)) =
      mkPiRingSeries ℂ (fun n ↦ (n : ℂ) • nilpotentGaugeCoeff B N k n) := by
    rw [← mkPiRingSeries_sub]
    congr 1
    funext n
    rw [Pi.sub_apply, nilpotentGaugeCoeff_full_equation B r N k hB0 hN]
    rw [hsum n]
  exact hser ▸ hrhs
theorem hasFPowerSeriesOnBall_nilpotentAnalyticGauge_rhs_of_pow_eq_zero
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {ℓ : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : N ^ ℓ = 0) :
    HasFPowerSeriesOnBall
      (fun q ↦ Bfun q * nilpotentAnalyticGauge B N (2 * ℓ - 1) q -
        nilpotentAnalyticGauge B N (2 * ℓ - 1) q * (r • (1 : Matrix d d ℂ) + N))
      (mkPiRingSeries ℂ fun n ↦
        (n : ℂ) • nilpotentGaugeCoeff B N (2 * ℓ - 1) n) 0 R := by
  exact hasFPowerSeriesOnBall_nilpotentAnalyticGauge_rhs hB hB0
    (matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero hN)

/-- Multiplication by the coordinate turns the derivative coefficients `(n + 1) C_(n+1)`
into the Euler-derivative coefficients `n C_n`. -/
theorem _root_.HasFPowerSeriesOnBall.smul_deriv_coord
    {G : ℂ → Matrix d d ℂ} {C : ℕ → Matrix d d ℂ} {R : ℝ≥0∞}
    (hG : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R) :
    HasFPowerSeriesOnBall (fun q ↦ q • deriv G q)
      (mkPiRingSeries ℂ fun n ↦ (n : ℂ) • C n) 0 R := by
  have hcoord_top := (ContinuousLinearMap.id ℂ ℂ).hasFPowerSeriesOnBall 0
  have hcoord := hcoord_top.mono hG.r_pos (by simp)
  have hprod := hcoord.smul hG.deriv
  have hcoord_coeff (a : ℕ) :
      ((ContinuousLinearMap.id ℂ ℂ).fpowerSeries 0).coeff a =
        if a = 1 then 1 else 0 := by
    cases a with
    | zero =>
        rw [FormalMultilinearSeries.coeff,
          ContinuousLinearMap.fpowerSeries_apply_zero]
        simp
    | succ a =>
        cases a with
        | zero =>
            rw [FormalMultilinearSeries.coeff,
              ContinuousLinearMap.fpowerSeries_apply_one]
            simp
        | succ a =>
            rw [FormalMultilinearSeries.coeff,
              ContinuousLinearMap.fpowerSeries_apply_add_two]
            simp
  convert hprod using 1
  · ext q i j
    simp
  · congr 1
    funext n
    cases n with
    | zero =>
        simp [hcoord_coeff]
    | succ n =>
        rw [Finset.sum_eq_single n]
        · simp [hcoord_coeff]
        · intro m hm hmn
          simp only [Finset.mem_range] at hm
          have hne : n + 1 - m ≠ 1 := by omega
          simp [hcoord_coeff, hne]
        · simp

/-- The gauge ODE itself forces the unreduced coefficient equation; no recurrence is assumed. -/
theorem gaugeCoeff_full_equation_of_ode
    {Bfun G : ℂ → Matrix d d ℂ} {B C : ℕ → Matrix d d ℂ}
    {A : Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hG : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R)
    (hode : Set.EqOn (fun q ↦ q • deriv G q)
      (fun q ↦ Bfun q * G q - G q * A) (Metric.eball 0 R)) (n : ℕ) :
    (n : ℂ) • C n =
      (∑ m ∈ Finset.range (n + 1), B m * C (n - m)) - C n * A := by
  have hlhs := HasFPowerSeriesOnBall.smul_deriv_coord hG
  have hrhs := HasFPowerSeriesOnBall.gaugeEquationRhs hB hG (A := A)
  have hser := _root_.HasFPowerSeriesAt.eq_formalMultilinearSeries
    hlhs.hasFPowerSeriesAt (hrhs.congr hode.symm).hasFPowerSeriesAt
  simpa only [coeff_mkPiRingSeries] using
    congrArg (FormalMultilinearSeries.coeff · n) hser

/-- For a normalized indicial matrix `r I + N`, the gauge ODE forces the reduced recurrence. -/
theorem gaugeCoeff_equation_of_ode
    {Bfun G : ℂ → Matrix d d ℂ} {B C : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hG : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hode : Set.EqOn (fun q ↦ q • deriv G q)
      (fun q ↦ Bfun q * G q - G q * (r • (1 : Matrix d d ℂ) + N))
      (Metric.eball 0 R)) (n : ℕ) :
    (n + 1 : ℂ) • C (n + 1) - matrixCommutatorEnd N (C (n + 1)) =
      ∑ m ∈ Finset.range (n + 1), B (m + 1) * C (n - m) := by
  have hfull := gaugeCoeff_full_equation_of_ode hB hG hode (n + 1)
  rw [Finset.sum_range_succ'] at hfull
  simp only [hB0] at hfull
  rw [matrixCommutatorEnd_apply]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one] at hfull ⊢
  norm_num [Nat.cast_add, Nat.cast_one] at hfull ⊢
  rw [hfull]
  module

/-- Termwise differentiation identifies the Euler derivative series with coefficients `n Hₙ`. -/
theorem hasSum_smul_deriv_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {q : ℂ} (hq : ‖q‖ₑ < R) :
    HasSum
      (fun n : ℕ ↦ q ^ n • ((n : ℂ) • nilpotentGaugeCoeff B N k n))
      (q • deriv (nilpotentAnalyticGauge B N k) q) := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have h := (hH.deriv.hasSum (mem_eball_zero_iff.mpr hq)).const_smul q
  rw [zero_add] at h; refine (hasSum_nat_add_iff' 1).mp ?_
  simpa [mkPiRingSeries_apply, pow_succ, add_smul, smul_smul, mul_comm, mul_assoc] using h
/-- The summed gauge satisfies the regular-singular equation throughout the input disc. -/
theorem nilpotentAnalyticGauge_smul_deriv_eq_rhs
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {q : ℂ} (hq : ‖q‖ₑ < R) :
    q • deriv (nilpotentAnalyticGauge B N k) q =
      Bfun q * nilpotentAnalyticGauge B N k q -
        nilpotentAnalyticGauge B N k q * (r • (1 : Matrix d d ℂ) + N) := by
  have hlhs := hasSum_smul_deriv_nilpotentAnalyticGauge (N := N) (k := k) hB hq; have hrhs :=
    (hasFPowerSeriesOnBall_nilpotentAnalyticGauge_rhs hB hB0 hN).hasSum
      (mem_eball_zero_iff.mpr hq); exact hlhs.unique (by simpa [mkPiRingSeries_apply] using hrhs)
/-- Analytic uniqueness after extracting the coefficient equation. -/
theorem eqOn_nilpotentAnalyticGauge_of_coeff_equation
    {Bfun G : ℂ → Matrix d d ℂ} {B C : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hG : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R)
    (hC0 : C 0 = 1) (hN : matrixCommutatorEnd N ^ k = 0)
    (hC : ∀ n : ℕ,
      (n + 1 : ℂ) • C (n + 1) - matrixCommutatorEnd N (C (n + 1)) =
        ∑ m ∈ Finset.range (n + 1), B (m + 1) * C (n - m)) :
    Set.EqOn G (nilpotentAnalyticGauge B N k) (Metric.eball 0 R) := by
  have hcoeff : C = nilpotentGaugeCoeff B N k :=
    nilpotentGaugeCoeff_unique B N k hN C hC0 hC
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  intro q hq; exact (hcoeff ▸ hG).unique hH hq

/-- An arbitrary analytic coefficient function directly produces a normalized gauge solving the
regular-singular equation; its recurrence is internal to the construction. -/
theorem analytic_nilpotentAnalyticGauge_zero_and_ode
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0) :
    nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k 0 = 1 ∧
      Set.EqOn
        (fun q ↦ q • deriv
          (nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k) q)
        (fun q ↦ Bfun q * nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k q -
          nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k q *
            (r • (1 : Matrix d d ℂ) + N))
        (Metric.eball 0 R) := by
  have hBps := hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR
  refine ⟨nilpotentAnalyticGauge_zero hBps, fun q hq ↦ ?_⟩
  exact nilpotentAnalyticGauge_smul_deriv_eq_rhs hBps
    (by simpa using hB0) hN (mem_eball_zero_iff.mp hq)

/-- Any normalized analytic solution of the gauge ODE is the gauge constructed from the Taylor
coefficients of the original analytic matrix `Bfun`; no coefficient recurrence is assumed. -/
theorem eqOn_nilpotentAnalyticGauge_of_analytic_ode
    {Bfun G : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R))
    (hG : DifferentiableOn ℂ G (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = r • (1 : Matrix d d ℂ) + N) (hG0 : G 0 = 1)
    (hN : matrixCommutatorEnd N ^ k = 0)
    (hode : Set.EqOn (fun q ↦ q • deriv G q)
      (fun q ↦ Bfun q * G q - G q * (r • (1 : Matrix d d ℂ) + N))
      (Metric.eball 0 R)) :
    Set.EqOn G
      (nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k)
      (Metric.eball 0 R) := by
  let C := analyticMatrixTaylorCoeff G
  have hBps := hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR
  have hGps : HasFPowerSeriesOnBall G (mkPiRingSeries ℂ C) 0 R := by
    simpa [C] using hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hG hR
  apply eqOn_nilpotentAnalyticGauge_of_coeff_equation hBps hGps
  · simpa [C] using hG0
  · exact hN
  · intro (n : ℕ)
    exact gaugeCoeff_equation_of_ode hBps hGps (by simpa using hB0) hode n

/-- Absolute normal convergence of the coefficient series throughout the input disc. -/
theorem summable_norm_nilpotentGaugeCoeff_mul_pow
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {q : ℂ} (hq : ‖q‖ₑ < R) :
    Summable fun n ↦ ‖nilpotentGaugeCoeff B N k n‖ * ‖q‖ ^ n := by
  simpa only [norm_mkPiRingSeries, coe_nnNorm] using
    (mkPiRingSeries ℂ (nilpotentGaugeCoeff B N k)).summable_norm_mul_pow
      (hq.trans_le (le_radius_mkPiRingSeries_nilpotentGaugeCoeff B N k hB.r_le))
end GaugeCoefficients
end
end TauCeti
