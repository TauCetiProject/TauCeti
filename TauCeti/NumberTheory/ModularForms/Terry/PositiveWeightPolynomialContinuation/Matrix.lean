/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gu Jin Cheng
-/
module
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.ContinuousMap.Compact
/-!
# Polynomial continuation representation
This file constructs the degree-`k` polynomial representation and its actual continuation
components. Its matrix entries are the coefficients of
`(aX + b)^i (cX + d)^(k-i)`, with the convention matching Mathlib's left action on the upper
half-plane.
-/
open scoped Manifold Matrix MatrixGroups Topology
noncomputable section
public section
namespace ModularForm.PositiveWeightPolynomialContinuation
open Complex Polynomial UpperHalfPlane
/-- The `i`-th polynomial row of the degree-`k` continuation matrix. -/
@[expose] def polynomialRow (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) : ℂ[X] :=
  (C (γ 0 0 : ℂ) * X + C (γ 0 1 : ℂ)) ^ (i : ℕ) *
    (C (γ 1 0 : ℂ) * X + C (γ 1 1 : ℂ)) ^ (k - (i : ℕ))
/-- The degree-`k` polynomial continuation matrix in the ordered basis `1, X, ..., X^k`. -/
@[expose] def continuationMatrix (k : ℕ) (γ : SL(2, ℤ)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun i j ↦ (polynomialRow k γ i).coeff j
/-- The entries of the continuation matrix have the coefficient formula from the roadmap. -/
theorem continuationMatrix_apply (k : ℕ) (γ : SL(2, ℤ)) (i j : Fin (k + 1)) :
    continuationMatrix k γ i j = ((C (γ 0 0 : ℂ) * X + C (γ 0 1 : ℂ)) ^ (i : ℕ) *
        (C (γ 1 0 : ℂ) * X + C (γ 1 1 : ℂ)) ^ (k - (i : ℕ))).coeff j := rfl
/-- The actual component `τ^i h(τ)` attached to a function on the upper half-plane. -/
@[expose] def continuationFunction (h : ℍ → ℂ) (i : ℕ) : ℍ → ℂ := fun τ ↦ (τ : ℂ) ^ i * h τ
/-- Evaluation of a polynomial row gives its defining two linear factors. -/
theorem eval_polynomialRow (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) (z : ℂ) :
    (polynomialRow k γ i).eval z = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) ^ (i : ℕ) *
        ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (k - (i : ℕ)) := by
  simp [polynomialRow]
/-- A polynomial row has degree at most `k`. -/
theorem natDegree_polynomialRow_le (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) :
    (polynomialRow k γ i).natDegree ≤ k := by
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp (by simpa using i.isLt)
  have linear_degree (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  simp only [polynomialRow]
  calc
    _ ≤ ((C (γ 0 0 : ℂ) * X + C (γ 0 1 : ℂ)) ^ (i : ℕ)).natDegree +
        ((C (γ 1 0 : ℂ) * X + C (γ 1 1 : ℂ)) ^ (k - (i : ℕ))).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ (i : ℕ) + (k - (i : ℕ)) := by
      apply Nat.add_le_add
      · simpa using Polynomial.natDegree_pow_le_of_le (i : ℕ)
          (linear_degree (γ 0 0 : ℂ) (γ 0 1 : ℂ))
      · simpa using Polynomial.natDegree_pow_le_of_le (k - (i : ℕ))
          (linear_degree (γ 1 0 : ℂ) (γ 1 1 : ℂ))
    _ = k := Nat.add_sub_of_le hi
/-- Evaluation of a row is the finite matrix-row sum in the monomial basis. -/
theorem eval_polynomialRow_eq_sum (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) (z : ℂ) :
    (polynomialRow k γ i).eval z =
      ∑ j : Fin (k + 1), continuationMatrix k γ i j * z ^ (j : ℕ) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (natDegree_polynomialRow_le k γ i))]
  exact (Fin.sum_univ_eq_sum_range _ (k + 1)).symm
/-- The polynomial power vector transforms by the coefficient matrix after multiplication by
the weight-`k` denominator. -/
theorem powerVector_transform (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) ^ (i : ℕ) * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k =
      ∑ j : Fin (k + 1), continuationMatrix k γ i j * (τ : ℂ) ^ (j : ℕ) := by
  rw [← eval_polynomialRow_eq_sum, eval_polynomialRow, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp (by simpa using i.isLt)
  let A : ℂ := (γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)
  let D : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)
  have hD : D ≠ 0 := by
    simpa [D, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hpow : (A / D) ^ (i : ℕ) * D ^ k = A ^ (i : ℕ) * D ^ (k - (i : ℕ)) := by
    rw [show D ^ k = D ^ (k - (i : ℕ)) * D ^ (i : ℕ) from (pow_sub_mul_pow D hi).symm]
    field_simp
    simp [← mul_pow, hD]
  simpa [A, D, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL, mul_assoc,
    mul_left_comm, mul_comm] using hpow
/-- The monomial power vector evaluated at a point of the upper half-plane. -/
def powerVector (k : ℕ) (τ : ℍ) : Fin (k + 1) → ℂ := fun i ↦ (τ : ℂ) ^ (i : ℕ)
/-- Matrix form of the transformation law for the monomial power vector. -/
theorem continuationMatrix_mulVec_powerVector (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    continuationMatrix k γ *ᵥ powerVector k τ =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k •
        powerVector k (γ • τ) := by
  funext i
  change (∑ j, continuationMatrix k γ i j * (τ : ℂ) ^ (j : ℕ)) = _
  calc
    _ = ((γ • τ : ℍ) : ℂ) ^ (i : ℕ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k :=
      (powerVector_transform k γ i τ).symm
    _ = _ := mul_comm _ _
/-- The denominator cocycle specialized to integral special-linear matrices. -/
theorem denom_mul (γ δ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ * δ)) τ =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
          ((Matrix.SpecialLinearGroup.mapGL ℝ δ • τ : ℍ) : ℂ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ δ) τ := by
  simpa [UpperHalfPlane.σ] using UpperHalfPlane.denom_cocycle_σ
    (Matrix.SpecialLinearGroup.mapGL ℝ γ) (Matrix.SpecialLinearGroup.mapGL ℝ δ) τ
/-- Multiplying two continuation matrices has the correct action on every power vector. -/
theorem continuationMatrix_mul_mulVec_powerVector (k : ℕ) (γ δ : SL(2, ℤ)) (τ : ℍ) :
    (continuationMatrix k γ * continuationMatrix k δ) *ᵥ powerVector k τ =
      continuationMatrix k (γ * δ) *ᵥ powerVector k τ := by
  rw [← Matrix.mulVec_mulVec, continuationMatrix_mulVec_powerVector,
    Matrix.mulVec_smul, continuationMatrix_mulVec_powerVector,
    continuationMatrix_mulVec_powerVector]
  rw [denom_mul, mul_pow]
  simp [MulAction.compHom_smul_def, smul_smul, mul_comm]
/-- The polynomial whose coefficients are a specified matrix row. -/
def rowPolynomial (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (i : Fin (k + 1)) : ℂ[X] := ∑ j : Fin (k + 1), monomial (j : ℕ) (M i j)
/-- A row polynomial has degree at most `k`. -/
theorem natDegree_rowPolynomial_le (k : ℕ)
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (i : Fin (k + 1)) :
    (rowPolynomial k M i).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro j _hj
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (by simpa using j.isLt))
/-- Evaluating a row polynomial is matrix-vector multiplication by the power vector. -/
theorem eval_rowPolynomial (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (i : Fin (k + 1)) (τ : ℍ) :
    (rowPolynomial k M i).eval (τ : ℂ) = (M *ᵥ powerVector k τ) i := by
  rw [rowPolynomial, eval_finsetSum]
  simp [eval_monomial, Matrix.mulVec, dotProduct, powerVector]
/-- Coefficient extraction recovers the original matrix row. -/
theorem coeff_rowPolynomial (k : ℕ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (i j : Fin (k + 1)) :
    (rowPolynomial k M i).coeff (j : ℕ) = M i j := by
  rw [rowPolynomial, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _hb hbj
    have hval : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hbj (Fin.ext h)
    simp [hval]
  · simp
/-- Explicit upper-half-plane test points for polynomial interpolation. -/
def testPoint (r : ℕ) : ℍ :=
  ⟨(r : ℂ) + Complex.I, by simp⟩
/-- The explicit interpolation points are pairwise distinct. -/
theorem testPoint_injective : Function.Injective (fun r : ℕ ↦ (testPoint r : ℂ)) := by
  intro r s hrs
  have hre := congrArg Complex.re hrs
  exact_mod_cast (by simpa [testPoint] using hre : (r : ℝ) = s)
/-- The coefficient matrices form a genuine multiplicative representation. -/
theorem continuationMatrix_mul (k : ℕ) (γ δ : SL(2, ℤ)) :
    continuationMatrix k (γ * δ) = continuationMatrix k γ * continuationMatrix k δ := by
  ext i j
  let A := continuationMatrix k γ * continuationMatrix k δ
  let B := continuationMatrix k (γ * δ)
  have hp : rowPolynomial k A i = rowPolynomial k B i := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
        (f := fun r : Fin (k + 1) ↦ (testPoint (r : ℕ) : ℂ))
        (testPoint_injective.comp Fin.val_injective)
    · intro r
      simpa [eval_rowPolynomial] using
        congrFun (continuationMatrix_mul_mulVec_powerVector k γ δ (testPoint r)) i
    · have hA := natDegree_rowPolynomial_le k A i
      have hB := natDegree_rowPolynomial_le k B i
      rw [Fintype.card_fin]
      exact (max_le hA hB).trans_lt (Nat.lt_succ_self k)
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (j : ℕ)) hp
  simpa only [coeff_rowPolynomial] using hc.symm
/-- The coefficient matrix of the identity is the identity matrix. -/
@[simp]
theorem continuationMatrix_one (k : ℕ) :
    continuationMatrix k 1 = 1 := by
  ext i j
  rw [continuationMatrix_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval.symm]
/-- Powers in the continuation representation are actual matrix powers. -/
theorem continuationMatrix_pow (k n : ℕ) (γ : SL(2, ℤ)) :
    continuationMatrix k (γ ^ n) = continuationMatrix k γ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, continuationMatrix_mul, ih, pow_succ]
/-- The continuation matrix as an invertible matrix. -/
@[expose] def continuationGL (k : ℕ) (γ : SL(2, ℤ)) : GL (Fin (k + 1)) ℂ where
  val := continuationMatrix k γ
  inv := continuationMatrix k γ⁻¹
  val_inv := by simp [← continuationMatrix_mul]
  inv_val := by simp [← continuationMatrix_mul]
/-- The degree-`k` polynomial continuation is a group representation. -/
@[expose] def continuationRepresentation (k : ℕ) : SL(2, ℤ) →* GL (Fin (k + 1)) ℂ where
  toFun := continuationGL k
  map_one' := by
    apply Units.ext
    exact continuationMatrix_one k
  map_mul' γ δ := by
    apply Units.ext
    exact continuationMatrix_mul k γ δ
/-- The matrix underlying the continuation representation is the coefficient matrix. -/
@[simp]
theorem continuationRepresentation_apply (k : ℕ) (γ : SL(2, ℤ)) :
    (continuationRepresentation k γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      continuationMatrix k γ := rfl
end ModularForm.PositiveWeightPolynomialContinuation
