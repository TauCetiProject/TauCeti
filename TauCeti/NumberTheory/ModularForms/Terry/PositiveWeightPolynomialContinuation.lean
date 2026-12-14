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
/-!
# Polynomial continuation of positive-weight modular forms
This file constructs the degree-`k` polynomial continuation attached to a positive-weight
modular form.  Its matrix entries are the coefficients of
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
def continuationFunction (h : ℍ → ℂ) (i : ℕ) : ℍ → ℂ := fun τ ↦ (τ : ℂ) ^ i * h τ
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
/-- The central element acts on each polynomial row by the weight sign. -/
theorem polynomialRow_neg_one (k : ℕ) (i : Fin (k + 1)) :
    polynomialRow k (-1) i = C ((-1 : ℂ) ^ k) * X ^ (i : ℕ) := by
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp (by simpa using i.isLt)
  simp only [polynomialRow, Fin.isValue, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply, Matrix.one_apply_eq, Int.reduceNeg,
    Int.cast_neg, Int.cast_one, map_neg, map_one, neg_mul, one_mul, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, neg_zero, Int.cast_zero, map_zero, add_zero,
    one_ne_zero, zero_mul, zero_add, map_pow]
  rw [neg_pow]
  calc
    ((-1) ^ (i : ℕ) * X ^ (i : ℕ)) * (-1) ^ (k - (i : ℕ)) =
        ((-1) ^ (i : ℕ) * (-1) ^ (k - (i : ℕ))) * X ^ (i : ℕ) := by ring
    _ = (-1) ^ k * X ^ (i : ℕ) := by rw [← pow_add, Nat.add_sub_of_le hi]
/-- The central sign of the degree-`k` continuation is `(-1)^k`. -/
theorem continuationMatrix_neg_one (k : ℕ) :
    continuationMatrix k (-1) = ((-1 : ℂ) ^ k) • 1 := by
  ext i j
  change (polynomialRow k (-1) i).coeff (j : ℕ) = _
  rw [polynomialRow_neg_one]
  rw [coeff_C_mul_X_pow]
  by_cases hij : i = j
  · subst j
    simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp [hij, hval.symm]
/-- A translation acts on the polynomial row by the actual shift `X ↦ X + w`. -/
theorem polynomialRow_T_zpow (k : ℕ) (w : ℤ) (i : Fin (k + 1)) :
    polynomialRow k (ModularGroup.T ^ w) i = (X + C (w : ℂ)) ^ (i : ℕ) := by
  simp [polynomialRow, ModularGroup.coe_T_zpow, add_comm]
/-- The translation monodromy matrix is the coefficient matrix of the shifted monomials. -/
theorem continuationMatrix_T_zpow_apply (k : ℕ) (w : ℤ) (i j : Fin (k + 1)) :
    continuationMatrix k (ModularGroup.T ^ w) i j =
      ((X + C (w : ℂ)) ^ (i : ℕ)).coeff (j : ℕ) := by
  change (polynomialRow k (ModularGroup.T ^ w) i).coeff (j : ℕ) = _
  rw [polynomialRow_T_zpow]
/-- The nilpotent part of translation monodromy is strictly lower triangular. -/
theorem continuationMatrix_T_zpow_sub_one_isStrictlyLowerTriangular (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1).IsStrictlyLowerTriangular := by
  intro i j hij
  have hijNat : (i : ℕ) ≤ (j : ℕ) := by exact_mod_cast hij
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  by_cases hEq : i = j
  · subst j
    simp
  · have hlt : (i : ℕ) < (j : ℕ) :=
      lt_of_le_of_ne hijNat (fun h ↦ hEq (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp [hEq]
/-- The nilpotent part of the degree-`k` translation monodromy dies in power `k + 1`. -/
theorem continuationMatrix_T_zpow_sub_one_pow (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0 := by
  let N := continuationMatrix k (ModularGroup.T ^ w) - 1
  have htri : N.IsStrictlyLowerTriangular := by
    simpa [N] using continuationMatrix_T_zpow_sub_one_isStrictlyLowerTriangular k w
  have hcay := Matrix.aeval_self_charpoly N
  rw [htri.charpoly_eq] at hcay
  simpa [N, Fintype.card_fin] using hcay
/-- In positive degree, the first subdiagonal entry records the translation width. -/
theorem continuationMatrix_T_zpow_sub_one_one_zero (k : ℕ) (hk : 0 < k) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1)
      ⟨1, Nat.succ_lt_succ hk⟩ 0 = (w : ℂ) := by
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp
/-- Natural powers of translation monodromy multiply the signed width. -/
theorem continuationMatrix_T_zpow_pow (k n : ℕ) (w : ℤ) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n =
      continuationMatrix k (ModularGroup.T ^ (w * (n : ℤ))) := by
  rw [← continuationMatrix_pow]
  congr 1
  rw [← zpow_natCast, ← zpow_mul]
private theorem translation_binomial_term_apply_last_zero (k c : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) ^ c * (-1) ^ (k - c) * (k.choose c))
        ⟨k, Nat.lt_succ_self k⟩ 0 =
      ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) := by
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hMc : M ^ c = continuationMatrix k (ModularGroup.T ^ (w * (c : ℤ))) := by
    simpa [M] using continuationMatrix_T_zpow_pow k c w
  have hneg : (-1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ^ (k - c) =
      ((-1 : ℂ) ^ (k - c)) • 1 := by
    by_cases heven : Even (k - c)
    · simp [heven.neg_one_pow]
    · have hodd : Odd (k - c) := Nat.not_even_iff_odd.mp heven
      simp [hodd.neg_one_pow]
  have hnat : (k.choose c : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (k.choose c : ℂ) • 1 := by
    ext i j
    rw [Matrix.natCast_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have hscalar : M ^ c * (-1) ^ (k - c) * (k.choose c) =
      (((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) • M ^ c) := by
    rw [hneg, hnat, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.mul_one]
    simp only [smul_smul]
    congr 1
    ring
  rw [show continuationMatrix k (ModularGroup.T ^ w) = M from rfl, hscalar,
    Matrix.smul_apply, hMc, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Int.cast_mul, Int.cast_natCast]
  ring
/-- The top-to-bottom entry of the `k`-th nilpotent power is `k! w^k`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_apply_last_zero (k : ℕ) (w : ℤ) :
    ((continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k)
      ⟨k, Nat.lt_succ_self k⟩ 0 = (k.factorial : ℂ) * (w : ℂ) ^ k := by
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hcomm : Commute M (-1) := (Commute.one_right M).neg_right
  change ((M - 1) ^ k) ⟨k, Nat.lt_succ_self k⟩ 0 = _
  rw [sub_eq_add_neg, hcomm.add_pow]
  simp only [Matrix.sum_apply]
  calc
    _ = ∑ c ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) := by
      apply Finset.sum_congr rfl
      intro c _hc
      simpa [M] using translation_binomial_term_apply_last_zero k c w
    _ = (k.factorial : ℂ) * (w : ℂ) ^ k := by
      have hfd := congrFun (fwdDiff_iter_eq_factorial (R := ℂ) (n := k)) 0
      rw [fwdDiff_iter_eq_sum_shift] at hfd
      have hfd' : ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (c : ℂ) ^ k =
            (k.factorial : ℂ) := by
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hfd
      simp_rw [mul_pow]
      calc
        _ = (∑ c ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (c : ℂ) ^ k) *
              (w : ℂ) ^ k := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro c _hc
          ring
        _ = _ := by rw [hfd']
/-- For nonzero width, the translation nilpotent has exact index `k + 1`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_ne_zero (k : ℕ) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k ≠ 0 := by
  intro hzero
  have hentry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦
      M ⟨k, Nat.lt_succ_self k⟩ 0) hzero
  rw [continuationMatrix_T_zpow_sub_one_pow_apply_last_zero] at hentry
  have hfactorial : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hwComplex : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  exact (mul_ne_zero hfactorial (pow_ne_zero k hwComplex)) (by simpa using hentry)
/-- Exact nilpotent-block statement for nonzero-width translation monodromy. -/
theorem continuationMatrix_T_zpow_exact_nilpotent_index (k : ℕ) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0 ∧
      (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k ≠ 0 :=
  ⟨continuationMatrix_T_zpow_sub_one_pow k w, continuationMatrix_T_zpow_sub_one_pow_ne_zero k w hw⟩
/-- Every positive natural power of nonzero-width translation monodromy is nonidentity. -/
theorem continuationMatrix_T_zpow_pow_ne_one (k : ℕ) (hk : 0 < k) (w : ℤ)
    (hw : w ≠ 0) (n : ℕ) (hn : 0 < n) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n ≠ 1 := by
  rw [continuationMatrix_T_zpow_pow]
  intro hOne
  have hEntry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ M ⟨1, Nat.succ_lt_succ hk⟩ 0) hOne
  rw [continuationMatrix_T_zpow_apply, coeff_X_add_C_pow] at hEntry
  have hwn : w * (n : ℤ) ≠ 0 := mul_ne_zero hw (Int.ofNat_ne_zero.mpr hn.ne')
  apply hwn
  exact_mod_cast (by simpa using hEntry)
/-- Cusp transport conjugates the actual translation monodromy matrix. -/
theorem continuationMatrix_conjugate_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) =
      continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
        continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_mul, continuationMatrix_mul]
private theorem conjugateMatrix_pow {n : ℕ} {A B N : Matrix (Fin n) (Fin n) ℂ}
    (hAB : A * B = 1) (hBA : B * A = 1) (m : ℕ) :
    (A * N * B) ^ m = A * N ^ m * B := by
  induction m with
  | zero => simpa using hAB.symm
  | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        (A * N ^ m * B) * (A * N * B) = A * N ^ m * (B * A) * N * B := by
          noncomm_ring
        _ = A * (N ^ m * N) * B := by rw [hBA]; simp [Matrix.mul_assoc]
/-- Subtracting the identity commutes with cusp transport. -/
theorem continuationMatrix_conjugate_T_zpow_sub_one (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1 = continuationMatrix k g *
        (continuationMatrix k (ModularGroup.T ^ w) - 1) * continuationMatrix k g⁻¹ := by
  let A := continuationMatrix k g
  let B := continuationMatrix k g⁻¹
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hAB : A * B = 1 := by
    rw [show A * B = continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  rw [continuationMatrix_conjugate_T_zpow]
  change A * M * B - 1 = A * (M - 1) * B
  calc
    A * M * B - 1 = A * M * B - A * B := by rw [hAB]
    _ = A * (M - 1) * B := by noncomm_ring
/-- Cusp conjugation preserves the nilpotence bound `k + 1`. -/
theorem continuationMatrix_conjugate_T_zpow_sub_one_pow
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 := by
  let A := continuationMatrix k g
  let B := continuationMatrix k g⁻¹
  let N := continuationMatrix k (ModularGroup.T ^ w) - 1
  have hAB : A * B = 1 := by
    rw [show A * B = continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  have hBA : B * A = 1 := by
    rw [show B * A = continuationMatrix k (g⁻¹ * g) from (continuationMatrix_mul k g⁻¹ g).symm]
    simp
  rw [continuationMatrix_conjugate_T_zpow_sub_one]
  change (A * N * B) ^ (k + 1) = 0
  rw [conjugateMatrix_pow hAB hBA, continuationMatrix_T_zpow_sub_one_pow]
  simp
/-- Cusp conjugation preserves the exact nilpotent index `k + 1`. -/
theorem continuationMatrix_conjugate_T_zpow_exact_nilpotent_index
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 ∧
      (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ k ≠ 0 := by
  let A := continuationMatrix k g
  let B := continuationMatrix k g⁻¹
  let N := continuationMatrix k (ModularGroup.T ^ w) - 1
  have hAB : A * B = 1 := by
    rw [show A * B = continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  have hBA : B * A = 1 := by
    rw [show B * A = continuationMatrix k (g⁻¹ * g) from (continuationMatrix_mul k g⁻¹ g).symm]
    simp
  rw [continuationMatrix_conjugate_T_zpow_sub_one]
  change (A * N * B) ^ (k + 1) = 0 ∧ (A * N * B) ^ k ≠ 0
  rw [conjugateMatrix_pow hAB hBA, conjugateMatrix_pow hAB hBA]
  constructor
  · rw [continuationMatrix_T_zpow_sub_one_pow]
    simp
  · intro hzero
    have hrecover : N ^ k = 0 := by
      calc
        N ^ k = (B * A) * N ^ k * (B * A) := by rw [hBA]; simp
        _ = B * (A * N ^ k * B) * A := by noncomm_ring
        _ = 0 := by rw [hzero]; simp
    exact continuationMatrix_T_zpow_sub_one_pow_ne_zero k w hw hrecover
/-- An irregular signed cusp contributes exactly the central sign `(-1)^k` to the conjugate
translation monodromy. -/
theorem continuationMatrix_neg_conjugate_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) = ((-1 : ℂ) ^ k) •
        (continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
          continuationMatrix k g⁻¹) := by
  rw [continuationMatrix_mul, continuationMatrix_neg_one, continuationMatrix_conjugate_T_zpow]
  ext i j
  simp
/-- Squaring signed cusp monodromy removes the central sign and doubles the width. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sq (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 =
      continuationMatrix k (g * ModularGroup.T ^ (2 * w) * g⁻¹) := by
  let A := continuationMatrix k g
  let B := continuationMatrix k g⁻¹
  let M := continuationMatrix k (ModularGroup.T ^ w)
  let s : ℂ := (-1 : ℂ) ^ k
  have hAB : A * B = 1 := by
    rw [show A * B = continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  have hBA : B * A = 1 := by
    rw [show B * A = continuationMatrix k (g⁻¹ * g) from (continuationMatrix_mul k g⁻¹ g).symm]
    simp
  have hs : s ^ 2 = 1 := by simp [s, ← pow_mul]
  rw [continuationMatrix_neg_conjugate_T_zpow]
  change (s • (A * M * B)) ^ 2 = _
  rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← pow_two s, hs, one_smul]
  rw [show (A * M * B) * (A * M * B) = A * M ^ 2 * B by
    simpa [pow_two] using conjugateMatrix_pow hAB hBA 2]
  rw [continuationMatrix_T_zpow_pow]
  simpa [mul_comm] using (continuationMatrix_conjugate_T_zpow k g (2 * w)).symm
/-- Every signed cusp monodromy has unipotent square. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sq_sub_one_pow
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 - 1) ^
      (k + 1) = 0 := by
  rw [continuationMatrix_neg_conjugate_T_zpow_sq]
  exact continuationMatrix_conjugate_T_zpow_sub_one_pow k g (2 * w)
private theorem matrix_pow_apply_zero_zero_of_row_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hrow : ∀ j, j ≠ 0 → M 0 j = 0) (m : ℕ) :
    (M ^ m) 0 0 = (M 0 0) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_eq_single 0]
      · simp [ih, pow_succ, mul_comm]
      · intro j _hj hne
        rw [hrow j hne]
        simp
      · simp
private theorem scalar_translation_eq_one_of_pow_sub_one_eq_zero
    (k : ℕ) (w : ℤ) (s : ℂ)
    (hzero : (s • continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0) :
    s = 1 := by
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hrow : ∀ j, j ≠ 0 → (s • M - 1) 0 j = 0 := by
    intro j hj
    rw [Matrix.sub_apply, Matrix.smul_apply]
    change s * continuationMatrix k (ModularGroup.T ^ w) 0 j - (1 : Matrix _ _ ℂ) 0 j = 0
    rw [continuationMatrix_T_zpow_apply]
    have hjval : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [Fin.val_zero, pow_zero]
    rw [show (1 : ℂ[X]) = C 1 by simp, coeff_C]
    simp [hjval, Ne.symm hj]
  have hentry := congrArg
    (fun N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ N 0 0) hzero
  rw [show s • continuationMatrix k (ModularGroup.T ^ w) - 1 = s • M - 1 from rfl,
    matrix_pow_apply_zero_zero_of_row_zero (s • M - 1) hrow] at hentry
  have hdiag : (s • M - 1) 0 0 = s - 1 := by
    rw [Matrix.sub_apply, Matrix.smul_apply]
    change s * continuationMatrix k (ModularGroup.T ^ w) 0 0 - 1 = s - 1
    rw [continuationMatrix_T_zpow_apply]
    simp
  rw [hdiag] at hentry
  have : s - 1 = 0 := by
    by_contra hne
    exact pow_ne_zero (k + 1) hne hentry
  exact sub_eq_zero.mp this
private theorem signedCuspMatrix_sub_one_eq_conjugate (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1 = continuationMatrix k g *
        (((-1 : ℂ) ^ k) • continuationMatrix k (ModularGroup.T ^ w) - 1) *
          continuationMatrix k g⁻¹ := by
  have hAB : continuationMatrix k g * continuationMatrix k g⁻¹ = 1 := by
    rw [show continuationMatrix k g * continuationMatrix k g⁻¹ =
      continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  rw [continuationMatrix_neg_conjugate_T_zpow]
  calc
    ((-1 : ℂ) ^ k) • (continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
            continuationMatrix k g⁻¹) - 1 = continuationMatrix k g *
          (((-1 : ℂ) ^ k) • continuationMatrix k (ModularGroup.T ^ w)) * continuationMatrix k g⁻¹ -
          continuationMatrix k g * continuationMatrix k g⁻¹ := by
      rw [hAB, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by noncomm_ring
/-- Signed cusp monodromy itself is unipotent precisely when its central sign is trivial. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) = 0 ↔
      (-1 : ℂ) ^ k = 1 := by
  let A := continuationMatrix k g
  let B := continuationMatrix k g⁻¹
  let M := continuationMatrix k (ModularGroup.T ^ w)
  let s : ℂ := (-1 : ℂ) ^ k
  have hAB : A * B = 1 := by
    rw [show A * B = continuationMatrix k (g * g⁻¹) from (continuationMatrix_mul k g g⁻¹).symm]
    simp
  have hBA : B * A = 1 := by
    rw [show B * A = continuationMatrix k (g⁻¹ * g) from (continuationMatrix_mul k g⁻¹ g).symm]
    simp
  have hsub :
      continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1 =
        A * (s • M - 1) * B := signedCuspMatrix_sub_one_eq_conjugate k g w
  constructor
  · intro hzero
    rw [hsub, conjugateMatrix_pow hAB hBA] at hzero
    have hinner : (s • M - 1) ^ (k + 1) = 0 := by
      calc
        (s • M - 1) ^ (k + 1) =
            (B * A) * (s • M - 1) ^ (k + 1) * (B * A) := by rw [hBA]; simp
        _ = B * (A * (s • M - 1) ^ (k + 1) * B) * A := by noncomm_ring
        _ = 0 := by rw [hzero]; simp
    exact scalar_translation_eq_one_of_pow_sub_one_eq_zero k w s (by simpa [M] using hinner)
  · intro hs
    change s = 1 at hs
    rw [hsub, hs, one_smul]
    rw [conjugateMatrix_pow hAB hBA, continuationMatrix_T_zpow_sub_one_pow]
    simp
/-- At odd weight an irregular signed cusp is genuinely non-unipotent, not merely a different
presentation of an unsigned cusp. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_ne_zero_of_odd
    (k : ℕ) (hk : Odd k) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) ≠ 0 := by
  intro hzero
  have hsign := (continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff k g w).mp hzero
  rw [hk.neg_one_pow] at hsign
  norm_num at hsign
/-- The degree-one model records the nontrivial irregular central sign explicitly. -/
theorem continuationMatrix_neg_conjugate_T_zpow_degree_one_not_unipotent
    (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix 1 (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^ 2 ≠ 0 := by
  simpa using continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_ne_zero_of_odd
    1 (by exact ⟨0, by omega⟩) g w
/-- The degree-twelve model, including the one attached to `Δ`, has unipotent signed cusp
monodromy. -/
theorem continuationMatrix_neg_conjugate_T_zpow_degree_twelve_unipotent
    (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix 12 (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^ 13 = 0 := by
  apply (continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff 12 g w).mpr
  norm_num
/-- For the zero input every continuation component collapses, explaining the nonzero hypothesis
in the dimension and minimality theorems. -/
@[simp]
theorem continuationFunction_zero (i : ℕ) :
    continuationFunction (0 : ℍ → ℂ) i = 0 := by
  funext τ
  simp [continuationFunction]
/-- The native partial sums of the cusp `q`-expansion, evaluated back on the upper half-plane. -/
def qExpansionPartialSum {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (width : ℝ)
    (h : ModularForm Γ k) (N : ℕ) (τ : ℍ) : ℂ :=
  (qExpansionFormalMultilinearSeries width h).partialSum N
    (Function.Periodic.qParam width τ)
/-- The actual continuation component has the logarithmic Fourier expression
`τ^i ∑ₙ aₙ q_width(τ)^n`. -/
theorem hasSum_continuationFunction_qExpansion
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) (τ : ℍ) :
    HasSum
      (fun n ↦ (τ : ℂ) ^ i * ((qExpansion width h).coeff n * Function.Periodic.qParam width τ ^ n))
      (continuationFunction h i τ) := by
  have hsum := ModularForm.hasSum_qExpansion (f := h) hwidth hΓ τ
  simpa [continuationFunction, mul_assoc] using hsum.mul_left ((τ : ℂ) ^ i)
/-- Native cusp Fourier partial sums converge locally normally on the upper half-plane. -/
theorem tendstoLocallyUniformly_qExpansionPartialSum
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) :
    TendstoLocallyUniformly (qExpansionPartialSum width h) h Filter.atTop := by
  have hsum : ∀ τ : ℍ, HasSum (fun n ↦ (qExpansion width h).coeff n •
        Function.Periodic.qParam width τ ^ n) (h τ) := by
    intro τ
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion (f := h) hwidth hΓ τ
  have hfps : HasFPowerSeriesOnBall (cuspFunction width h)
      (qExpansionFormalMultilinearSeries width h) 0 1 :=
    UpperHalfPlane.hasFPowerSeries_cuspFunction (h := width) (f := h) hwidth
      (ModularFormClass.analyticAt_cuspFunction_zero h hwidth hΓ) hsum
  have hqmaps : Set.MapsTo (fun τ : ℍ ↦ Function.Periodic.qParam width τ) Set.univ
      (Metric.eball (0 : ℂ) 1) := by
    intro τ _hτ
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact Function.Periodic.norm_qParam_lt_one hwidth τ.im_pos
  have hcomp := hfps.tendstoLocallyUniformlyOn.comp
    (fun τ : ℍ ↦ Function.Periodic.qParam width τ) hqmaps
    (by fun_prop : ContinuousOn (fun τ : ℍ ↦ Function.Periodic.qParam width τ) Set.univ)
  have hcomp' := tendstoLocallyUniformlyOn_univ.mp hcomp
  have hcusp : ∀ τ : ℍ, ((fun y ↦ cuspFunction width h (0 + y)) ∘
        fun z : ℍ ↦ Function.Periodic.qParam width z) τ = h τ := by
    intro τ
    simpa [Function.comp_def] using
      (SlashInvariantFormClass.eq_cuspFunction (f := h) τ hΓ hwidth.ne')
  change TendstoLocallyUniformly
    (fun N (τ : ℍ) ↦ (qExpansionFormalMultilinearSeries width h).partialSum N
      (Function.Periodic.qParam width τ)) (fun τ : ℍ ↦ h τ) Filter.atTop
  exact hcomp'.congr_right hcusp
private theorem tendstoLocallyUniformly_const_function
    (f : ℍ → ℂ) : TendstoLocallyUniformly (fun _ : ℕ ↦ f) f Filter.atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε τ
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  exact Filter.Eventually.of_forall fun _N z _hz ↦ by simpa using hε
/-- Every logarithmic continuation component inherits local-normal convergence from the native
Fourier expansion. -/
theorem tendstoLocallyUniformly_continuationFunction_qExpansion
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) :
    TendstoLocallyUniformly
      (fun N (τ : ℍ) ↦ (τ : ℂ) ^ i * qExpansionPartialSum width h N τ)
      (continuationFunction h i) Filter.atTop := by
  have hpoly := tendstoLocallyUniformly_const_function (fun τ : ℍ ↦ (τ : ℂ) ^ i)
  have hfourier := tendstoLocallyUniformly_qExpansionPartialSum k h width hwidth hΓ
  change TendstoLocallyUniformly
    ((fun _ : ℕ ↦ fun τ : ℍ ↦ (τ : ℂ) ^ i) * qExpansionPartialSum width h)
    ((fun τ : ℍ ↦ (τ : ℂ) ^ i) * fun τ ↦ h τ) Filter.atTop
  exact hpoly.mul₀ hfourier (by fun_prop) (ModularFormClass.continuous h)
/-- The polynomial associated to a finite family of coefficients. -/
def coefficientPolynomial (k : ℕ) (c : Fin (k + 1) → ℂ) : ℂ[X] :=
  ∑ i : Fin (k + 1), monomial (i : ℕ) (c i)
/-- The coefficient polynomial has degree at most `k`. -/
theorem natDegree_coefficientPolynomial_le (k : ℕ) (c : Fin (k + 1) → ℂ) :
    (coefficientPolynomial k c).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro i _hi
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (by simpa using i.isLt))
/-- Coefficient extraction from the finite coefficient polynomial. -/
@[simp]
theorem coeff_coefficientPolynomial (k : ℕ) (c : Fin (k + 1) → ℂ) (i : Fin (k + 1)) :
    (coefficientPolynomial k c).coeff (i : ℕ) = c i := by
  rw [coefficientPolynomial, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    have hval : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
    simp [hval]
  · simp
/-- Evaluation of the finite coefficient polynomial is the expected power sum. -/
theorem eval_coefficientPolynomial (k : ℕ) (c : Fin (k + 1) → ℂ) (z : ℂ) :
    (coefficientPolynomial k c).eval z = ∑ i : Fin (k + 1), c i * z ^ (i : ℕ) := by
  rw [coefficientPolynomial, eval_finsetSum]
  simp [eval_monomial]
/-- Polynomial evaluation on the upper half-plane is holomorphic. -/
theorem mdifferentiable_polynomial_eval (p : ℂ[X]) :
    MDiff (fun τ : ℍ ↦ p.eval (τ : ℂ)) := by
  simpa [Function.comp_def] using
    p.differentiable.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe
/-- The functions `τ^i h(τ)`, for `0 ≤ i ≤ k`, are complex-linearly independent whenever
`h` is a nonzero modular form. -/
theorem linearIndependent_continuationFunction {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (hh : h ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p := coefficientPolynomial k c
  have hprod : (fun τ : ℍ ↦ p.eval (τ : ℂ)) * (h : ℍ → ℂ) = 0 := by
    funext τ
    have hτ := congrFun hc τ
    change p.eval (τ : ℂ) * h τ = 0
    dsimp only [p]
    rw [eval_coefficientPolynomial, Finset.sum_mul]
    have hτ' : ∑ i, c i * continuationFunction h i τ = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hτ
    simpa only [continuationFunction, mul_assoc] using hτ'
  have hzero := (UpperHalfPlane.mul_eq_zero_iff (mdifferentiable_polynomial_eval p)
    (ModularFormClass.holo h)).mp hprod
  have hp : (fun τ : ℍ ↦ p.eval (τ : ℂ)) = 0 := by
    rcases hzero with hp | hhzero
    · exact hp
    · apply (hh (DFunLike.ext _ _ fun τ ↦ congrFun hhzero τ)).elim
  have hpoly : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (f := fun r : Fin (k + 1) ↦ (testPoint (r : ℕ) : ℂ))
        (testPoint_injective.comp Fin.val_injective)
    · intro r
      exact congrFun hp (testPoint r)
    · rw [Fintype.card_fin]
      exact (natDegree_coefficientPolynomial_le k c).trans_lt (Nat.lt_succ_self k)
  have hi := congrArg (fun q : ℂ[X] ↦ q.coeff (i : ℕ)) hpoly
  simpa [p] using hi
/-- A finite-index subgroup contains a positive power of the translation `T`, with exponent
bounded by the subgroup index. -/
theorem exists_T_pow_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] :
    ∃ n : ℕ, 0 < n ∧ n ≤ Γ.index ∧ ModularGroup.T ^ n ∈ Γ :=
  Γ.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero ModularGroup.T
/-- A finite-index subgroup also contains a positive power of the conjugate parabolic
`S T S⁻¹`, with exponent bounded by the subgroup index. -/
theorem exists_conjugate_T_pow_mem {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] :
    ∃ n : ℕ, 0 < n ∧ n ≤ Γ.index ∧
      (ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹) ^ n ∈ Γ :=
  Γ.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero
    (ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹)
/-- The powers of the conjugate parabolic are the lower unipotent matrices. -/
theorem coe_conjugate_T_pow (n : ℕ) :
    ((ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹) ^ n : SL(2, ℤ)) =
      !![1, 0; -(n : ℤ), 1] := by
  rw [conj_pow]
  have hT : ModularGroup.T ^ n = ModularGroup.T ^ (n : ℤ) := (zpow_natCast ModularGroup.T n).symm
  rw [show ModularGroup.S⁻¹ = -ModularGroup.S from ModularGroup.S_inv, hT]
  change (↑ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
      (↑(ModularGroup.T ^ (n : ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (↑(-ModularGroup.S) : Matrix (Fin 2) (Fin 2) ℤ) = _
  rw [ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.coe_S]
/-- Coefficients of the affine powers used in the parabolic Vandermonde argument. -/
theorem coeff_C_mul_X_add_one_pow (v : ℂ) (k j : ℕ) :
    ((C v * X + 1) ^ k).coeff j = (k.choose j : ℂ) * v ^ j := by
  rw [show (C v * X + 1) ^ k = ((X + 1) ^ k).comp (C v * X) by simp]
  rw [comp_C_mul_X_coeff, coeff_X_add_one_pow]
/-- The coefficient matrix of `(1 + a(r+1)X)^k`, indexed by `0 ≤ r ≤ k`. -/
def affinePowerCoefficientMatrix (k : ℕ) (a : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r j ↦ ((C (a * ((r : ℕ) + 1)) * X + 1) ^ k).coeff j
/-- The affine-power coefficient matrix is a Vandermonde matrix followed by the diagonal
matrix of binomial coefficients. -/
theorem affinePowerCoefficientMatrix_eq (k : ℕ) (a : ℂ) :
    affinePowerCoefficientMatrix k a =
      Matrix.vandermonde (fun r : Fin (k + 1) ↦ a * ((r : ℕ) + 1)) *
        Matrix.diagonal (fun j : Fin (k + 1) ↦ (k.choose (j : ℕ) : ℂ)) := by
  ext r j
  change ((C (a * ((r : ℕ) + 1)) * X + 1) ^ k).coeff j = _
  rw [coeff_C_mul_X_add_one_pow]
  simp [Matrix.vandermonde, mul_comm]
/-- For nonzero spacing, the explicit affine-power coefficient matrix is nonsingular. -/
theorem det_affinePowerCoefficientMatrix_ne_zero (k : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (affinePowerCoefficientMatrix k a).det ≠ 0 := by
  rw [affinePowerCoefficientMatrix_eq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro r s hrs
    have hrs₀ : a * ((((r : ℕ) + 1 : ℕ) : ℂ)) =
        a * ((((s : ℕ) + 1 : ℕ) : ℂ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hrs
    have hrs' : (((r : ℕ) + 1 : ℕ) : ℂ) = ((s : ℕ) + 1 : ℕ) := mul_left_cancel₀ ha hrs₀
    have hrsNat : (r : ℕ) + 1 = (s : ℕ) + 1 := by
      exact_mod_cast hrs'
    apply Fin.ext
    exact Nat.add_right_cancel hrsNat
  · rw [Finset.prod_ne_zero_iff]
    intro j _hj
    exact_mod_cast Nat.choose_ne_zero (Nat.lt_succ_iff.mp j.isLt)
/-- The actual automorphy translate of a function by an element of the modular group. -/
def automorphyTranslate (h : ℍ → ℂ) (γ : SL(2, ℤ)) : ℍ → ℂ := fun τ ↦ h (γ • τ)
/-- The concrete `(k + 1)`-dimensional candidate continuation space generated by `τⁱ h(τ)`. -/
def continuationSpace (k : ℕ) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)
/-- The span of actual automorphy translates by elements of `Γ`. -/
def automorphyTranslateSpace (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun γ : Γ ↦ automorphyTranslate h γ)
/-- A modular form's polynomial components transform by the coefficient matrix. -/
theorem continuationFunction_transform {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (i : Fin (k + 1)) (τ : ℍ) :
    continuationFunction h i (γ • τ) = ∑ j : Fin (k + 1),
        continuationMatrix k γ i j * continuationFunction h j τ := by
  rw [continuationFunction, SlashInvariantForm.slash_action_eqn_SL'' h hγ τ]
  simp_rw [continuationFunction]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← eval_polynomialRow_eq_sum, eval_polynomialRow,
    UpperHalfPlane.coe_specialLinearGroup_apply]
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
    mul_left_comm, mul_comm] using congrArg (fun z ↦ z * h τ) hpow
/-- Every actual `Γ`-automorphy translate is a degree-at-most-`k` polynomial multiple of
`h`, so its span is contained in the concrete polynomial continuation space. -/
theorem automorphyTranslateSpace_le_continuationSpace {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) :
    automorphyTranslateSpace Γ h ≤ continuationSpace k h := by
  rw [automorphyTranslateSpace, Submodule.span_le]
  rintro f ⟨γ, rfl⟩
  change automorphyTranslate h (γ : SL(2, ℤ)) ∈ continuationSpace k h
  have hf : automorphyTranslate h γ = ∑ j : Fin (k + 1),
      continuationMatrix k γ 0 j • continuationFunction h j := by
    funext τ
    simpa [automorphyTranslate, continuationFunction] using
      continuationFunction_transform k h γ.property (0 : Fin (k + 1)) τ
  rw [hf]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
private theorem coe_conjugate_T_pow_power (n r : ℕ) :
    (((ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹) ^ n) ^ r : SL(2, ℤ)) =
      !![1, 0; -(n * r : ℤ), 1] := by
  rw [← pow_mul]
  exact coe_conjugate_T_pow (n * r)
private theorem exists_linearIndependent_automorphyTranslate {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (k : ℕ) (h : ModularForm Γ (k : ℤ)) (hh : h ≠ 0) :
    ∃ γ : Fin (k + 1) → Γ,
      LinearIndependent ℂ (fun r ↦ automorphyTranslate h (γ r)) := by
  let P := ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹
  obtain ⟨n, hn, _hn_le, hnΓ⟩ := exists_conjugate_T_pow_mem (Γ := Γ)
  let γ : Fin (k + 1) → Γ := fun r ↦
    ⟨(P ^ n) ^ ((r : ℕ) + 1), Subgroup.pow_mem _ hnΓ ((r : ℕ) + 1)⟩
  refine ⟨γ, ?_⟩
  let t : Fin (k + 1) → ℍ → ℂ := fun r ↦ automorphyTranslate h (γ r)
  let a : ℂ := -(n : ℂ)
  let A := affinePowerCoefficientMatrix k a
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
    Fintype.linearCombination ℂ (fun j : Fin (k + 1) ↦ continuationFunction h j)
  have ha : a ≠ 0 := by
    have hn₀ : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn.ne'
    simpa [a] using neg_ne_zero.mpr hn₀
  have hA : A.det ≠ 0 := by
    simpa [A] using det_affinePowerCoefficientMatrix_ne_zero k ha
  have hγ (r : Fin (k + 1)) :
      ((γ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(n * ((r : ℕ) + 1) : ℤ), 1] := by
    exact coe_conjugate_T_pow_power n ((r : ℕ) + 1)
  have hcoeff (r j : Fin (k + 1)) :
      continuationMatrix k (γ r) 0 j = A r j := by
    rw [continuationMatrix_apply]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [show ((γ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -(n * ((r : ℕ) + 1) : ℤ), 1] from hγ r]
    simp [A, affinePowerCoefficientMatrix, a]
  have ht (r : Fin (k + 1)) : t r = L (A.row r) := by
    funext τ
    have htr := continuationFunction_transform k h (γ r).property (0 : Fin (k + 1)) τ
    simp only [continuationFunction] at htr
    rw [Fintype.linearCombination_apply]
    simpa [t, automorphyTranslate, L, hcoeff, continuationFunction, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using htr
  have hF := linearIndependent_continuationFunction k h hh
  have hL : Function.Injective L := by
    simpa [L] using hF.fintypeLinearCombination_injective
  have htLI : LinearIndependent ℂ t := by
    have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hA
    have hmapped := hrows.map' L (LinearMap.ker_eq_bot.mpr hL)
    rw [show t = L ∘ A.row by funext r; exact ht r]
    exact hmapped
  exact htLI
/-- Actual automorphy translates span exactly the concrete continuation space. -/
theorem automorphyTranslateSpace_eq_continuationSpace {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (k : ℕ) (h : ModularForm Γ (k : ℤ)) :
    automorphyTranslateSpace Γ h = continuationSpace k h := by
  by_cases hh : h = 0
  · subst h; apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k 0)
    rw [continuationSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; change continuationFunction (0 : ℍ → ℂ) i ∈ _
    rw [show continuationFunction (0 : ℍ → ℂ) i = 0 by funext τ; simp [continuationFunction]]
    exact Submodule.zero_mem _
  obtain ⟨γ, hγ⟩ := exists_linearIndependent_automorphyTranslate k h hh
  let t : Fin (k + 1) → ℍ → ℂ := fun r ↦ automorphyTranslate h (γ r)
  have htLI : LinearIndependent ℂ t := by simpa [t] using hγ
  let W := Submodule.span ℂ (Set.range t)
  have hW_le_translate : W ≤ automorphyTranslateSpace Γ h := by
    dsimp only [W]; rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨γ r, rfl⟩
  have hW_le : W ≤ continuationSpace k h := hW_le_translate.trans
    (automorphyTranslateSpace_le_continuationSpace k h)
  have hfinW : Module.finrank ℂ W = k + 1 := by
    simpa [W] using finrank_span_eq_card htLI
  have hF := linearIndependent_continuationFunction k h hh
  have hfinContinuation : Module.finrank ℂ (continuationSpace k h) = k + 1 := by
    change Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)) = k + 1
    simpa only [Fintype.card_fin] using finrank_span_eq_card hF
  let : FiniteDimensional ℂ (continuationSpace k h) := by
    change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i))
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_eq : W = continuationSpace k h :=
    Submodule.eq_of_le_of_finrank_eq hW_le (hfinW.trans hfinContinuation.symm)
  apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k h)
  rw [← hW_eq]; exact hW_le_translate
/-- A function on the upper half-plane, viewed in the ordinary complex coordinate. -/
def ordinaryLift (f : ℍ → ℂ) : ℂ → ℂ := fun z ↦ f (ofComplex z)
/-- The monic order-`k + 1` ordinary differential operator attached to a weight-`k` form:
`y ↦ h · D^(k+1)(y / h)`. -/
def positiveWeightOperator (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) : ℂ :=
  ordinaryLift h z * iteratedDeriv (k + 1)
    (fun w ↦ ordinaryLift y w / ordinaryLift h w) z
/-- The explicit coefficient of the `r`-th derivative in `h · D^n(y / h)`. -/
def positiveWeightOperatorCoefficient (n r : ℕ) (h : ℍ → ℂ) (z : ℂ) : ℂ :=
  ordinaryLift h z * (n.choose r : ℂ) * iteratedDeriv (n - r) (fun w ↦ (ordinaryLift h w)⁻¹) z
/-- The operator coefficients are the ordinary Leibniz coefficients of the reciprocal of `h`. -/
theorem positiveWeightOperator_eq_sum (k : ℕ) (h y : ℍ → ℂ) (z : ℂ)
    (hy : ContDiffAt ℂ (k + 1) (ordinaryLift y) z)
    (hh : ContDiffAt ℂ (k + 1) (fun w ↦ (ordinaryLift h w)⁻¹) z) :
    positiveWeightOperator k h y z =
      ∑ r ∈ Finset.range (k + 2), positiveWeightOperatorCoefficient (k + 1) r h z *
        iteratedDeriv r (ordinaryLift y) z := by
  have hdiv : (fun w ↦ ordinaryLift y w / ordinaryLift h w) =
      ordinaryLift y * fun w ↦ (ordinaryLift h w)⁻¹ := by
    funext w
    simp [div_eq_mul_inv]
  rw [positiveWeightOperator, hdiv, iteratedDeriv_mul hy hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  simp only [positiveWeightOperatorCoefficient]
  ring
/-- On the nonvanishing locus of `h`, the highest-derivative coefficient is one. -/
theorem positiveWeightOperatorCoefficient_self (n : ℕ) (h : ℍ → ℂ) (z : ℂ)
    (hh : ordinaryLift h z ≠ 0) :
    positiveWeightOperatorCoefficient n n h z = 1 := by
  simp [positiveWeightOperatorCoefficient, hh]
private theorem analyticOnNhd_ordinaryLift {Γ : Subgroup SL(2, ℤ)} {w : ℕ}
    (h : ModularForm Γ (w : ℤ)) : AnalyticOnNhd ℂ (ordinaryLift h) upperHalfPlaneSet := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_upperHalfPlaneSet
  change DifferentiableOn ℂ (h ∘ ofComplex) upperHalfPlaneSet
  exact UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo h)
/-- The coefficients of the positive-weight operator are meromorphic on the upper half-plane. -/
theorem meromorphicOn_positiveWeightOperatorCoefficient {Γ : Subgroup SL(2, ℤ)} (w n r : ℕ)
    (h : ModularForm Γ (w : ℤ)) :
    MeromorphicOn (positiveWeightOperatorCoefficient n r h) upperHalfPlaneSet := by
  have ha := analyticOnNhd_ordinaryLift h
  change MeromorphicOn (fun z ↦ ordinaryLift h z * (n.choose r : ℂ) *
    iteratedDeriv (n - r) (fun w ↦ (ordinaryLift h w)⁻¹) z) upperHalfPlaneSet
  rw [iteratedDeriv_eq_iterate]
  fun_prop
/-- At ordinary points, every coefficient of the positive-weight operator is holomorphic. -/
theorem analyticOnNhd_positiveWeightOperatorCoefficient {Γ : Subgroup SL(2, ℤ)} (w n r : ℕ)
    (h : ModularForm Γ (w : ℤ)) : AnalyticOnNhd ℂ (positiveWeightOperatorCoefficient n r h)
      (upperHalfPlaneSet ∩ {z | ordinaryLift h z ≠ 0}) := by
  have ha := analyticOnNhd_ordinaryLift h
  have ha' := ha.mono (Set.inter_subset_left :
    upperHalfPlaneSet ∩ {z | ordinaryLift h z ≠ 0} ⊆ upperHalfPlaneSet)
  have hi : AnalyticOnNhd ℂ (fun z ↦ (ordinaryLift h z)⁻¹)
      (upperHalfPlaneSet ∩ {z | ordinaryLift h z ≠ 0}) := ha'.inv fun z hz ↦ hz.2
  change AnalyticOnNhd ℂ (fun z ↦ ordinaryLift h z * (n.choose r : ℂ) *
    iteratedDeriv (n - r) (fun w ↦ (ordinaryLift h w)⁻¹) z)
      (upperHalfPlaneSet ∩ {z | ordinaryLift h z ≠ 0})
  rw [iteratedDeriv_eq_iterate]
  fun_prop
/-- Every actual component `τⁱh(τ)` is annihilated by the order-`k + 1` operator wherever
`h` does not vanish. -/
theorem positiveWeightOperator_continuationFunction {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (i : Fin (k + 1)) (τ : ℍ) (hh : h τ ≠ 0) :
    positiveWeightOperator k h (continuationFunction h i) (τ : ℂ) = 0 := by
  have hdiffOn : DifferentiableOn ℂ (ordinaryLift h) upperHalfPlaneSet := by
    change DifferentiableOn ℂ (h ∘ ofComplex) upperHalfPlaneSet
    exact UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo h)
  have hdiff : DifferentiableAt ℂ (ordinaryLift h) (τ : ℂ) :=
    (hdiffOn (τ : ℂ) τ.im_pos).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hh' : ordinaryLift h (τ : ℂ) ≠ 0 := by
    simpa [ordinaryLift, ofComplex_apply] using hh
  have hne : ∀ᶠ z in 𝓝 (τ : ℂ), ordinaryLift h z ≠ 0 := hdiff.continuousAt.eventually_ne hh'
  have hquot :
      (fun z ↦ ordinaryLift (continuationFunction h i) z / ordinaryLift h z) =ᶠ[𝓝 (τ : ℂ)]
        fun z ↦ z ^ (i : ℕ) := by
    filter_upwards [hne, isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz him
    have hz' : h ⟨z, him⟩ ≠ 0 := by
      simpa [ordinaryLift, ofComplex_apply_of_im_pos him] using hz
    simp [ordinaryLift, continuationFunction, ofComplex_apply_of_im_pos him, hz']
  rw [positiveWeightOperator, hquot.iteratedDeriv_eq (k + 1)]
  have hfactorial : (i : ℕ).descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt
  rw [iteratedDeriv_pow, hfactorial]
  simp
/-- The jet matrix of the monomials `1, z, ..., zᵏ`. -/
def monomialJetMatrix (k : ℕ) (z : ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun r i ↦ ((i : ℕ).descFactorial (r : ℕ) : ℂ) * z ^ ((i : ℕ) - (r : ℕ))
/-- The monomial jet matrix is upper triangular. -/
theorem monomialJetMatrix_isUpperTriangular (k : ℕ) (z : ℂ) :
    (monomialJetMatrix k z).IsUpperTriangular := by
  intro r i hir
  have hirNat : (i : ℕ) < (r : ℕ) := by exact_mod_cast hir
  rw [monomialJetMatrix, Nat.descFactorial_eq_zero_iff_lt.mpr hirNat]
  simp
/-- The Wronskian of `1, z, ..., zᵏ` is the product of the factorials. -/
theorem det_monomialJetMatrix (k : ℕ) (z : ℂ) :
    (monomialJetMatrix k z).det = ∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ) := by
  rw [Matrix.det_of_isUpperTriangular (monomialJetMatrix_isUpperTriangular k z)]
  apply Finset.prod_congr rfl
  intro i _hi
  simp [monomialJetMatrix, Nat.descFactorial_self]
/-- The lower-triangular matrix implementing the Leibniz rule for multiplication by `H`. -/
def multiplicationJetMatrix (k : ℕ) (H : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r s ↦ if (s : ℕ) ≤ (r : ℕ) then
    ((r : ℕ).choose (s : ℕ) : ℂ) * iteratedDeriv ((r : ℕ) - (s : ℕ)) H z else 0
/-- The multiplication jet matrix is lower triangular. -/
theorem multiplicationJetMatrix_isLowerTriangular (k : ℕ) (H : ℂ → ℂ) (z : ℂ) :
    (multiplicationJetMatrix k H z).IsLowerTriangular := by
  intro r s hrs
  have hrsNat : (r : ℕ) < (s : ℕ) := by exact_mod_cast hrs
  simp [multiplicationJetMatrix, Nat.not_le_of_gt hrsNat]
/-- Its determinant is the `(k + 1)`-st power of the multiplying function. -/
theorem det_multiplicationJetMatrix (k : ℕ) (H : ℂ → ℂ) (z : ℂ) :
    (multiplicationJetMatrix k H z).det = H z ^ (k + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (multiplicationJetMatrix_isLowerTriangular k H z)]
  simp [multiplicationJetMatrix, Finset.prod_const, Fintype.card_fin]
/-- The ordinary jet matrix of the polynomial multiples `H, zH, ..., zᵏH`. -/
def polynomialMultipleJetMatrix (k : ℕ) (H : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun r i ↦ iteratedDeriv (r : ℕ) (fun w ↦ w ^ (i : ℕ) * H w) z
/-- The Leibniz rule factors the jet matrix into lower- and upper-triangular factors. -/
theorem polynomialMultipleJetMatrix_eq_mul (k : ℕ) (H : ℂ → ℂ) (z : ℂ)
    (hH : ContDiffAt ℂ ⊤ H z) :
    polynomialMultipleJetMatrix k H z =
      multiplicationJetMatrix k H z * monomialJetMatrix k z := by
  apply Matrix.ext
  intro r i
  rw [Matrix.mul_apply]
  have hp : ContDiffAt ℂ (r : ℕ) (fun w : ℂ ↦ w ^ (i : ℕ)) z := by fun_prop
  have hHr : ContDiffAt ℂ (r : ℕ) H z := hH.of_le le_top
  change iteratedDeriv (r : ℕ) (fun w ↦ w ^ (i : ℕ) * H w) z = _
  have hfun : (fun w : ℂ ↦ w ^ (i : ℕ) * H w) = (fun w ↦ w ^ (i : ℕ)) * H := rfl
  rw [hfun, iteratedDeriv_mul hp hHr]
  simp only [multiplicationJetMatrix, monomialJetMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
    (if s ≤ (r : ℕ) then ((r : ℕ).choose s : ℂ) * iteratedDeriv ((r : ℕ) - s) H z else 0) *
        (((i : ℕ).descFactorial s : ℂ) * z ^ ((i : ℕ) - s))) (k + 1)]
  calc
    _ = ∑ s ∈ Finset.range ((r : ℕ) + 1), (if s ≤ (r : ℕ) then ((r : ℕ).choose s : ℂ) *
          iteratedDeriv ((r : ℕ) - s) H z else 0) *
            (((i : ℕ).descFactorial s : ℂ) * z ^ ((i : ℕ) - s)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsr : s ≤ (r : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      simp [hsr, iteratedDeriv_pow]
      ring
    _ = _ := by
      apply Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp r.isLt)))
      intro s _hsBig hsSmall
      have hrs : (r : ℕ) < s := by
        simpa [Finset.mem_range, Nat.lt_succ_iff] using hsSmall
      simp [Nat.not_le_of_gt hrs]
/-- The determinant of the polynomial-multiple jet matrix. -/
theorem det_polynomialMultipleJetMatrix (k : ℕ) (H : ℂ → ℂ) (z : ℂ)
    (hH : ContDiffAt ℂ ⊤ H z) :
    (polynomialMultipleJetMatrix k H z).det =
      (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) * H z ^ (k + 1) := by
  rw [polynomialMultipleJetMatrix_eq_mul k H z hH, Matrix.det_mul,
    det_multiplicationJetMatrix, det_monomialJetMatrix]
  ring
/-- The actual ordinary Wronskian of `h, τh, ..., τᵏh`. -/
def continuationWronskian (k : ℕ) (h : ℍ → ℂ) (τ : ℍ) : ℂ := (Matrix.of fun r i : Fin (k + 1) ↦
    iteratedDeriv (r : ℕ) (ordinaryLift (continuationFunction h i)) (τ : ℂ)).det
/-- On the upper half-plane, the actual continuation jet matrix is the polynomial-multiple
jet matrix of the ordinary lift of `h`. -/
theorem continuationJetMatrix_eq_polynomialMultipleJetMatrix {Γ : Subgroup SL(2, ℤ)}
    (k : ℕ) (h : ModularForm Γ (k : ℤ)) (τ : ℍ) :
    (Matrix.of fun r i : Fin (k + 1) ↦
      iteratedDeriv (r : ℕ) (ordinaryLift (continuationFunction h i)) (τ : ℂ)) =
        polynomialMultipleJetMatrix k (ordinaryLift h) (τ : ℂ) := by
  ext r i
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  simp [ordinaryLift, continuationFunction, ofComplex_apply_of_im_pos hz]
/-- The exact Wronskian is `(∏ i!, i = 0..k) h^(k+1)` on the whole upper half-plane. -/
theorem continuationWronskian_eq {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (τ : ℍ) :
    continuationWronskian k h τ =
      (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) * h τ ^ (k + 1) := by
  have hdiffOn : DifferentiableOn ℂ (ordinaryLift h) upperHalfPlaneSet := by
    change DifferentiableOn ℂ (h ∘ ofComplex) upperHalfPlaneSet
    exact UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo h)
  have hcont : ContDiffAt ℂ ⊤ (ordinaryLift h) (τ : ℂ) :=
    ((hdiffOn.contDiffOn isOpen_upperHalfPlaneSet) (τ : ℂ) τ.im_pos).contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  rw [continuationWronskian, continuationJetMatrix_eq_polynomialMultipleJetMatrix,
    det_polynomialMultipleJetMatrix k (ordinaryLift h) (τ : ℂ) hcont]
  simp [ordinaryLift, ofComplex_apply]
/-- The actual Wronskian vanishes exactly at the zeros of `h`. -/
theorem continuationWronskian_eq_zero_iff {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (τ : ℍ) :
    continuationWronskian k h τ = 0 ↔ h τ = 0 := by
  rw [continuationWronskian_eq]
  have hfactorial : (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _hi ↦ by exact_mod_cast Nat.factorial_ne_zero (i : ℕ)
  simp [hfactorial]
/-- A pointwise scalar differential expression with derivatives of order at most `k`. -/
def pointwiseDifferentialExpression (k : ℕ) (a : Fin (k + 1) → ℂ) (y : ℂ → ℂ)
    (z : ℂ) : ℂ := ∑ r : Fin (k + 1), a r * iteratedDeriv (r : ℕ) y z
/-- Away from the zeros of `h`, no nonzero scalar differential expression of order at most
`k` annihilates all `k + 1` continuation components.  Thus the order-`k + 1` ordinary
operator constructed above is minimal. -/
theorem pointwiseDifferentialExpression_coefficients_eq_zero
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) (h : ModularForm Γ (k : ℤ)) (τ : ℍ)
    (a : Fin (k + 1) → ℂ) (hτ : h τ ≠ 0)
    (ha : ∀ i : Fin (k + 1), pointwiseDifferentialExpression k a
      (ordinaryLift (continuationFunction h i)) (τ : ℂ) = 0) :
    a = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun r i ↦
      iteratedDeriv (r : ℕ) (ordinaryLift (continuationFunction h i)) (τ : ℂ)
  have hdet : M.det ≠ 0 := by
    change continuationWronskian k h τ ≠ 0
    exact (continuationWronskian_eq_zero_iff k h τ).not.mpr hτ
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  funext i
  simpa [M, Matrix.vecMul_apply_eq_sum, pointwiseDifferentialExpression] using ha i
private theorem exists_eq_sum_pow_of_iteratedDeriv_eq_zero (k : ℕ) {s : Set ℂ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (f : ℂ → ℂ) (hf : ContDiffOn ℂ ⊤ f s)
    (hzero : s.EqOn (iteratedDeriv (k + 1) f) 0) :
    ∃ a : Fin (k + 1) → ℂ, s.EqOn f (fun z ↦ ∑ i, a i * z ^ (i : ℕ)) := by
  induction k generalizing f with
  | zero =>
      obtain ⟨c, hc⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
        (hf.differentiableOn (by simp)) (by simpa [iteratedDeriv_one] using hzero)
      exact ⟨fun _ ↦ c, fun z hz ↦ by simpa using hc z hz⟩
  | succ k ih =>
      have hdf : ContDiffOn ℂ ⊤ (deriv f) s := hf.deriv_of_isOpen hs (by simp)
      obtain ⟨b, hb⟩ := ih (deriv f) hdf (by simpa only [← iteratedDeriv_succ'] using hzero)
      let g : ℂ → ℂ := fun z ↦ ∑ i : Fin (k + 1), b i / ((i : ℕ) + 1 : ℂ) * z ^ ((i : ℕ) + 1)
      have hg : DifferentiableOn ℂ g s := by fun_prop
      have hdg : s.EqOn (deriv f) (deriv g) := by
        intro z hz
        rw [hb hz]
        exact (show HasDerivAt g (∑ i, b i * z ^ (i : ℕ)) z by
          dsimp only [g]
          apply HasDerivAt.fun_sum; intro i _hi
          convert (hasDerivAt_pow ((i : ℕ) + 1) z).const_mul
            (b i / ((i : ℕ) + 1 : ℂ)) using 1
          field_simp; rw [Nat.add_sub_cancel]; push_cast; ring).deriv.symm
      obtain ⟨c, hc⟩ := hs.exists_eq_add_of_deriv_eq hsc
        (hf.differentiableOn (by simp)) hg hdg
      refine ⟨Fin.cons c (fun i ↦ b i / ((i : ℕ) + 1 : ℂ)), fun z hz ↦ ?_⟩
      rw [hc hz]; simp [g, Fin.sum_univ_succ]; ring
/-- On every connected ordinary coordinate neighborhood, every actual complex-differentiable
solution of the positive-weight equation is uniquely a linear combination of the continuation
components. -/
theorem existsUnique_continuationCombination_of_isSolution
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) (h : ModularForm Γ (k : ℤ)) {s : Set ℂ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hsne : s.Nonempty)
    (hupper : s ⊆ upperHalfPlaneSet) (hh : ∀ z ∈ s, ordinaryLift h z ≠ 0) (y : ℍ → ℂ)
    (hy : DifferentiableOn ℂ (fun z ↦ ordinaryLift y z / ordinaryLift h z) s)
    (hLy : ∀ z ∈ s, positiveWeightOperator k h y z = 0) :
    ∃! a : Fin (k + 1) → ℂ, s.EqOn (ordinaryLift y)
      (fun z ↦ ∑ i, a i * ordinaryLift (continuationFunction h i) z) := by
  let q : ℂ → ℂ := fun z ↦ ordinaryLift y z / ordinaryLift h z
  have hqzero : s.EqOn (iteratedDeriv (k + 1) q) 0 := by
    intro z hz; exact (mul_eq_zero.mp (hLy z hz)).resolve_left (hh z hz)
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_iteratedDeriv_eq_zero k hs hsc q
    (hy.contDiffOn hs) hqzero
  have haY : s.EqOn (ordinaryLift y)
      (fun z ↦ ∑ i, a i * ordinaryLift (continuationFunction h i) z) := by
    intro z hz
    have hzupper := hupper hz
    calc
      ordinaryLift y z = ordinaryLift h z * q z := by
        simp only [q]
        exact (mul_div_cancel₀ _ (hh z hz)).symm
      _ = ordinaryLift h z * ∑ i, a i * z ^ (i : ℕ) := by rw [ha hz]
      _ = ∑ i, a i * ordinaryLift (continuationFunction h i) z := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _hi
        simp [ordinaryLift, continuationFunction, ofComplex_apply_of_im_pos hzupper]
        ring
  refine ⟨a, haY, ?_⟩
  intro b hb
  obtain ⟨z₀, hz₀⟩ := hsne
  have heval (z : ℂ) (hz : z ∈ s) :
      (coefficientPolynomial k a).eval z = (coefficientPolynomial k b).eval z := by
    rw [eval_coefficientPolynomial, eval_coefficientPolynomial]
    apply mul_right_cancel₀ (hh z hz)
    simpa [ordinaryLift, continuationFunction, ofComplex_apply_of_im_pos (hupper hz),
      Finset.sum_mul, mul_assoc] using (haY hz).symm.trans (hb hz)
  have hp : coefficientPolynomial k a = coefficientPolynomial k b :=
    Polynomial.eq_of_infinite_eval_eq _ _ <|
      (infinite_of_mem_nhds z₀ (hs.mem_nhds hz₀)).mono fun z hz ↦ heval z hz
  funext i; simpa using (congrArg (fun p : ℂ[X] ↦ p.coeff (i : ℕ)) hp).symm
/-- A zero of `h` is an apparent singularity of the meromorphic scalar equation: its global
continuation family is holomorphic across the zero and is a complete basis on every adjacent
connected ordinary coordinate neighborhood. -/
theorem zero_is_apparentSingularity {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (τ : ℍ) (hτ : h τ = 0) :
    continuationWronskian k h τ = 0 ∧
      (∀ i : Fin (k + 1), MDiffAt (continuationFunction h i) τ) ∧
      ∀ {s : Set ℂ}, IsOpen s → IsPreconnected s → s.Nonempty →
        s ⊆ upperHalfPlaneSet → (∀ z ∈ s, ordinaryLift h z ≠ 0) → ∀ y : ℍ → ℂ,
        DifferentiableOn ℂ (fun z ↦ ordinaryLift y z / ordinaryLift h z) s →
        (∀ z ∈ s, positiveWeightOperator k h y z = 0) →
        ∃! a : Fin (k + 1) → ℂ, s.EqOn (ordinaryLift y)
          (fun z ↦ ∑ i, a i * ordinaryLift (continuationFunction h i) z) := by
  refine ⟨(continuationWronskian_eq_zero_iff k h τ).mpr hτ, ?_, ?_⟩
  · intro i; change MDiffAt (fun z : ℍ ↦ (z : ℂ) ^ (i : ℕ) * h z) τ
    exact ((UpperHalfPlane.mdifferentiable_coe.pow (i : ℕ)).mul
      (ModularFormClass.holo h)).mdifferentiableAt
  · intro s hs hsc hsne hupper hh y hy hLy
    exact existsUnique_continuationCombination_of_isSolution k h hs hsc hsne hupper hh y hy hLy
end ModularForm.PositiveWeightPolynomialContinuation
