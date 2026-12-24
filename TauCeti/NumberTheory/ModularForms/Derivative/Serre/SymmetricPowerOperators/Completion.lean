/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.SymmetricPowerOperators.Core
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.OrdinaryEquation
import TauCeti.Algebra.Polynomial.Homogenize.Substitution

/-!
# Symmetric-power determinants, solution bases, and representations

This file completes the symmetric-power construction with the covariant jet determinant,
regular-domain solution basis, and the actual symmetric-power representation law.
-/

public section
open Complex UpperHalfPlane Derivative TauCeti TauCeti.ModularCovariantDifferentialEquations
open scoped Manifold MatrixGroups

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

/-- Every standard mixed product of two solutions is annihilated by the canonical operator. -/
theorem canonicalSymmetricPowerOperator_annihilates_basisProduct {n : ℕ} {k : ℤ}
    {b₁ b₀ f g : ℍ → ℂ} (j : Fin (n + 1)) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) :
    monicSerreOperator (n + 1) (symmetricPowerEliminationCoeff n b₁ b₀)
      (fun r ↦ serreIter ((n : ℤ) * k) r (symmetricPowerBasisProduct n f g j)) = 0 := by
  apply canonicalSymmetricPowerOperator_annihilates_product_of_polarization hb₁ hb₀
  intro i
  split_ifs <;> assumption

/-- The covariant jet matrix: rows are derivative orders; columns are monomial exponents. -/
def symmetricPowerJetMatrix (n : ℕ) (k : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r j ↦ serreIter ((n : ℤ) * k) r
    (symmetricPowerBasisProduct n f g j) z
private theorem sum_card_fin_Ioi (n : ℕ) :
    (∑ i : Fin (n + 1), (Finset.Ioi i).card) = n * (n + 1) / 2 := by
  have hchoose : (∑ i : Fin (n + 1), (Finset.Ioi i).card) = (n + 1).choose 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      have htail :
          (∑ i : Fin (n + 1), (Finset.Ioi i.succ).card) =
            ∑ i : Fin (n + 1), (Finset.Ioi i).card := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.card_Ioi, Fin.val_succ]
        omega
      rw [htail, ih, Nat.choose_succ_succ (n + 1) 1]
      simp
  simpa [Nat.choose_two_right, Nat.mul_comm] using hchoose
/-- Evaluation of the binomially normalized basis `(X + iY)ⁿ`. -/
def symmetricPowerBinomialEvaluationMatrix (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.vandermonde (fun i ↦ (i : ℂ)) *
    Matrix.diagonal (fun j : Fin (n + 1) ↦ (n.choose (j : ℕ) : ℂ))
theorem symmetricPowerBinomialEvaluationMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    symmetricPowerBinomialEvaluationMatrix n i j =
      (n.choose (j : ℕ) : ℂ) * (i : ℂ) ^ (j : ℕ) := by
  simp [symmetricPowerBinomialEvaluationMatrix, mul_comm]
theorem symmetricPowerBinomialEvaluationMatrix_det (n : ℕ) :
    (symmetricPowerBinomialEvaluationMatrix n).det =
      (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (i : ℂ))).det *
        ∏ j : Fin (n + 1), (n.choose (j : ℕ) : ℂ) := by
  rw [symmetricPowerBinomialEvaluationMatrix, Matrix.det_mul, Matrix.det_diagonal]
private theorem prod_descFactorial_eq_prod_choose_mul_prod_factorial (n : ℕ) :
    (∏ j : Fin (n + 1), (n.descFactorial (j : ℕ) : ℂ)) =
      (∏ j : Fin (n + 1), (n.choose (j : ℕ) : ℂ)) *
        ∏ j : Fin (n + 1), ((j : ℕ).factorial : ℂ) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring
/-- Pointwise specialization of the universal triangular recursion matrix. -/
def symmetricPowerRecursionMatrixAt (n : ℕ) (b₁ b₀ : ℍ → ℂ) (z : ℍ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r j ↦ symmetricPowerRecursionCoeff n b₁ b₀ r j z
theorem symmetricPowerRecursionMatrixAt_det (n : ℕ) (b₁ b₀ : ℍ → ℂ) (z : ℍ) :
    (symmetricPowerRecursionMatrixAt n b₁ b₀ z).det =
      ∏ r : Fin (n + 1), (n.descFactorial (r : ℕ) : ℂ) := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_congr rfl
    intro r _
    simpa [symmetricPowerRecursionMatrixAt] using congrFun
      (symmetricPowerRecursionCoeff_diagonal (n := n) (r := (r : ℕ))) z
  · intro i j hij
    exact congrFun (symmetricPowerRecursionCoeff_eq_zero_of_lt (by simpa using hij)) z
/-- The fixed affine sampling matrix used to recover degree-`n` binary forms. -/
def symmetricPowerEvaluationMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.projVandermonde (fun i ↦ (i : ℂ)) 1
/-- Reversed components of `A` acting on the sample column `(1, i)ᵀ` on the left. -/
def symmetricPowerTransformedCoordinates (A : Matrix (Fin 2) (Fin 2) ℂ) (i : ℕ) : ℂ × ℂ :=
  (A 1 0 + i * A 1 1, A 0 0 + i * A 0 1)
/-- Evaluation matrix of the transformed degree-`n` binary monomial basis. -/
def symmetricPowerTransformedEvaluationMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.projVandermonde
    (fun i ↦ (symmetricPowerTransformedCoordinates A i).1)
    (fun i ↦ (symmetricPowerTransformedCoordinates A i).2)
private theorem symmetricPowerTransformed_pairing (A : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : ℕ) :
    (symmetricPowerTransformedCoordinates A j).1 *
          (symmetricPowerTransformedCoordinates A i).2 -
        (symmetricPowerTransformedCoordinates A i).1 *
          (symmetricPowerTransformedCoordinates A j).2 =
      A.det * (j - i) := by
  simp only [symmetricPowerTransformedCoordinates, Matrix.det_fin_two]
  ring
private theorem symmetricPowerEvaluationMatrix_det_ne_zero (n : ℕ) :
    (symmetricPowerEvaluationMatrix n).det ≠ 0 := by
  rw [symmetricPowerEvaluationMatrix, ← Matrix.vandermonde_eq_projVandermonde]
  intro hdet
  rw [Matrix.det_vandermonde_eq_zero_iff] at hdet
  obtain ⟨i, j, hij, hne⟩ := hdet
  apply hne
  apply Fin.ext
  exact_mod_cast hij
private theorem symmetricPowerEvaluationMatrix_isUnit (n : ℕ) :
    IsUnit (symmetricPowerEvaluationMatrix n).det :=
  isUnit_iff_ne_zero.mpr (symmetricPowerEvaluationMatrix_det_ne_zero n)
theorem symmetricPowerTransformedEvaluationMatrix_det (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricPowerTransformedEvaluationMatrix n A).det =
      A.det ^ (n * (n + 1) / 2) * (symmetricPowerEvaluationMatrix n).det := by
  rw [symmetricPowerTransformedEvaluationMatrix, Matrix.det_projVandermonde]
  simp_rw [symmetricPowerTransformed_pairing]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, sum_card_fin_Ioi]
  rw [symmetricPowerEvaluationMatrix, ← Matrix.vandermonde_eq_projVandermonde,
    Matrix.det_vandermonde]
/-- Fundamental two-solution matrix, with solutions in the first row and Serre derivatives below. -/
def symmetricPowerSolutionMatrix (k : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![f z, g z; serreDerivative k f z, serreDerivative k g z]
@[simp]
theorem symmetricPowerSolutionMatrix_det (k : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    (symmetricPowerSolutionMatrix k f g z).det =
      f z * serreDerivative k g z - g z * serreDerivative k f z := by
  simp [symmetricPowerSolutionMatrix, Matrix.det_fin_two]
theorem symmetricPowerTransformedEvaluationMatrix_solution_det (n : ℕ) (k : ℤ)
    (f g : ℍ → ℂ) (z : ℍ) :
    (symmetricPowerTransformedEvaluationMatrix n
      (symmetricPowerSolutionMatrix k f g z)).det =
        (f z * serreDerivative k g z - g z * serreDerivative k f z) ^
          (n * (n + 1) / 2) * (symmetricPowerEvaluationMatrix n).det := by
  rw [symmetricPowerTransformedEvaluationMatrix_det, symmetricPowerSolutionMatrix_det]
private theorem symmetricPower_jet_factorization {n : ℕ} {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ) :
    symmetricPowerBinomialEvaluationMatrix n * (symmetricPowerJetMatrix n k f g z).transpose =
      symmetricPowerTransformedEvaluationMatrix n (symmetricPowerSolutionMatrix k f g z) *
        (symmetricPowerRecursionMatrixAt n b₁ b₀ z).transpose := by
  ext i r
  let c : ℂ := i
  let y : ℍ → ℂ := f + c • g
  have hysol : IsSerreSecondOrderSolution k b₁ b₀ y :=
    IsSerreSecondOrderSolution.add hf (IsSerreSecondOrderSolution.smul c hg)
  have hdy : serreDerivative k y = serreDerivative k f + c • serreDerivative k g := by
    change serreDerivative k (f + c • g) = serreDerivative k f + c • serreDerivative k g
    rw [serreDerivative_add k hf.mdifferentiable (MDifferentiable.const_smul c hg.mdifferentiable),
      serreDerivative_smul k c hg.mdifferentiable]
  have hbin := add_smul_pow_eq_sum_symmetricPowerBasisProduct n c f g
  have hterm (j : ℕ) : MDiff (f ^ (n - j) * g ^ j) :=
    (hf.mdifferentiable.pow (n - j)).mul (hg.mdifferentiable.pow j)
  have hiter := congrArg (serreIter ((n : ℤ) * k) r) hbin
  rw [serreIter_sum_smul (fun j _ ↦ hterm j) _ ((n : ℤ) * k) r] at hiter
  have hexp := serreIter_pow_eq_symmetricPowerExpansion
    (n := n) (r := (r : ℕ))
    hb₁ hb₀ hysol
  have hleft := congrFun hiter.symm z
  have hright := congrFun hexp z
  rw [Matrix.mul_apply]
  calc
    _ = serreIter ((n : ℤ) * k) r (y ^ n) z := by
      simpa [symmetricPowerBinomialEvaluationMatrix_apply, symmetricPowerJetMatrix,
        Matrix.transpose_apply, symmetricPowerBasisProduct_eq, c, y,
        ← Fin.sum_univ_eq_sum_range] using hleft
    _ = _ := by
      rw [hright]
      simp only [Matrix.mul_apply, symmetricPowerExpansion, symmetricPowerMonomial,
        Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Matrix.transpose_apply]
      rw [hdy]
      simp [
        symmetricPowerTransformedEvaluationMatrix, symmetricPowerTransformedCoordinates,
        symmetricPowerSolutionMatrix, symmetricPowerRecursionMatrixAt,
        Matrix.projVandermonde_apply, c, y, mul_comm]
/-- Covariant jet determinant of the complete ordered symmetric-power product family. -/
theorem symmetricPowerJetMatrix_det {n : ℕ} {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ) :
    (symmetricPowerJetMatrix n k f g z).det =
      (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℂ)) *
        (f z * serreDerivative k g z - g z * serreDerivative k f z) ^
          (n * (n + 1) / 2) := by
  have hdet := congrArg Matrix.det
    (symmetricPower_jet_factorization (n := n) hb₁ hb₀ hf hg z)
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [symmetricPowerBinomialEvaluationMatrix_det,
    symmetricPowerTransformedEvaluationMatrix_solution_det,
    symmetricPowerRecursionMatrixAt_det,
    prod_descFactorial_eq_prod_choose_mul_prod_factorial] at hdet
  rw [symmetricPowerEvaluationMatrix, ← Matrix.vandermonde_eq_projVandermonde] at hdet
  have hV : (Matrix.vandermonde (fun i : Fin (n + 1) ↦ (i : ℂ))).det ≠ 0 := by
    simpa [symmetricPowerEvaluationMatrix, ← Matrix.vandermonde_eq_projVandermonde] using
      symmetricPowerEvaluationMatrix_det_ne_zero n
  have hchoose : (∏ j : Fin (n + 1), (n.choose (j : ℕ) : ℂ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'
  apply mul_left_cancel₀ (mul_ne_zero hV hchoose)
  linear_combination hdet
/-- An independent fundamental pair gives a nonsingular symmetric-power jet matrix. -/
theorem symmetricPowerJetMatrix_det_ne_zero {n : ℕ} {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ)
    (hW : f z * serreDerivative k g z - g z * serreDerivative k f z ≠ 0) :
    (symmetricPowerJetMatrix n k f g z).det ≠ 0 := by
  rw [symmetricPowerJetMatrix_det hb₁ hb₀ hf hg]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    exact_mod_cast (Nat.factorial_ne_zero (j : ℕ))) (pow_ne_zero _ hW)
/-- The ordered mixed products form the complete basis of symmetric-power initial jets. -/
noncomputable def symmetricPowerSolutionJetBasis {n : ℕ} {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ)
    (hW : f z * serreDerivative k g z - g z * serreDerivative k f z ≠ 0) :
    Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent <|
    Matrix.linearIndependent_cols_of_det_ne_zero <|
      symmetricPowerJetMatrix_det_ne_zero hb₁ hb₀ hf hg z hW
/-- Two solutions with nonzero covariant Wronskian at one point give a basis of
symmetric-power solutions on a preconnected open subset of the upper half-plane. -/
theorem symmetricPowerBasisProduct_spans_regularDomain {n : ℕ} {k : ℤ}
    {b₁ b₀ f g h : ℍ → ℂ} {V : Set ℂ} {z : ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g)
    (hVopen : IsOpen V) (hVconn : IsPreconnected V) (hzV : z ∈ V)
    (hVupper : V ⊆ {w : ℂ | 0 < w.im})
    (hW : f (ofComplex z) * serreDerivative k g (ofComplex z) -
      g (ofComplex z) * serreDerivative k f (ofComplex z) ≠ 0)
    (hh : AnalyticOnNhd ℂ (h ∘ ofComplex) V)
    (hhode : ∀ w ∈ V, monicSerreOperator (n + 1) (symmetricPowerEliminationCoeff n b₁ b₀)
      (fun r ↦ serreIter ((n : ℤ) * k) r h) (ofComplex w) = 0) :
    ∃ c : Fin (n + 1) → ℂ,
      Set.EqOn (h ∘ ofComplex)
        ((∑ j, c j • symmetricPowerBasisProduct n f g j) ∘ ofComplex) V := by
  classical
  let U : TopologicalSpace.Opens ℂ := ⟨V, hVopen⟩
  let b := symmetricPowerEliminationCoeff n b₁ b₀
  have hb (j : Fin (n + 1)) : DifferentiableOn ℂ (b j ∘ ofComplex) U :=
    fun w hw ↦ (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (symmetricPowerEliminationCoeff_mdifferentiable hb₁ hb₀ j)
      (hVupper hw)).differentiableAt.differentiableWithinAt
  let K : ℤ := (n : ℤ) * k
  have hrestrict (u : ℍ → ℂ) : (fun τ : ℍ ↦ (u ∘ ofComplex) τ) = u := by
    funext τ
    rw [Function.comp_apply, ofComplex_apply_of_im_pos τ.im_pos]
  have hsol (u : ℍ → ℂ) (hu : AnalyticOnNhd ℂ (u ∘ ofComplex) V)
      (heq : ∀ w ∈ V, monicSerreOperator (n + 1) b
        (fun r ↦ serreIter K r u) (ofComplex w) = 0) :
      (covariantOrdinaryEquation (Nat.succ_pos n) hVupper K b hb).IsSolution
        (u ∘ ofComplex) := by
    apply (isSolution_covariantOrdinaryEquation_iff (Nat.succ_pos n) hVupper K b hb _).mpr
    refine ⟨hu, fun w hw ↦ ?_⟩
    simpa only [hrestrict, monicSerreOperator_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply,
      Nat.succ_eq_add_one] using heq w hw
  let J := symmetricPowerJetMatrix n k f g (ofComplex z)
  let v : Fin (n + 1) → ℂ := fun r ↦ serreIter K r h (ofComplex z)
  let c := Matrix.mulVec J⁻¹ v
  have hc : Matrix.mulVec J c = v := by
    have hunit : IsUnit J.det :=
      isUnit_iff_ne_zero.mpr (symmetricPowerJetMatrix_det_ne_zero hb₁ hb₀ hf hg _ hW)
    change Matrix.mulVec J (Matrix.mulVec J⁻¹ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let q := ∑ j, c j • symmetricPowerBasisProduct n f g j
  have hterm (j : Fin (n + 1)) : MDiff (symmetricPowerBasisProduct n f g j) := by
    rw [symmetricPowerBasisProduct_eq]
    exact (hf.mdifferentiable.pow _).mul (hg.mdifferentiable.pow _)
  have hq : AnalyticOnNhd ℂ (q ∘ ofComplex) V := fun w hw ↦
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (MDifferentiable.sum fun j _ ↦ MDifferentiable.const_smul _ (hterm j)) (hVupper hw)
  have hqode : ∀ w ∈ V, monicSerreOperator (n + 1) b
      (fun r ↦ serreIter K r q) (ofComplex w) = 0 := by
    intro w _
    simp only [q, monicSerreOperator_apply, serreIter_sum_smul (fun j _ ↦ hterm j),
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have hj := congrFun (canonicalSymmetricPowerOperator_annihilates_basisProduct j hb₁ hb₀ hf hg)
      (ofComplex w)
    simp only [monicSerreOperator_apply, Pi.zero_apply] at hj
    simp_rw [mul_left_comm _ (c j), ← Finset.mul_sum, ← mul_add, b, K, hj, mul_zero]
  refine ⟨c, (hsol h hh hhode).eqOn_of_isPreconnected_of_iteratedDeriv_eq
    hVconn (hsol q hq hqode) hzV fun r ↦ ?_⟩
  have hjet := (covariantJetEquiv K (n + 1) (ofComplex z)).injective
  have heq : (fun i : Fin (n + 1) ↦ iteratedDeriv i (h ∘ ofComplex) z) =
      (fun i : Fin (n + 1) ↦ iteratedDeriv i (q ∘ ofComplex) z) := by
    apply hjet
    rw [covariantJetEquiv_apply_ofComplex K _ _ (hVupper hzV) (hh z hzV),
      covariantJetEquiv_apply_ofComplex K _ _ (hVupper hzV) (hq z hzV)]
    funext i
    simp only [hrestrict, q,
      serreIter_sum_smul (fun j _ ↦ hterm j), Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [J, v, K, Matrix.mulVec, dotProduct, symmetricPowerJetMatrix, mul_comm]
      using (congrFun hc i).symm
  exact congrFun heq r

/-- The interpolated pullback matrix on degree-`n` binary monomials. Its columns are transformed
monomials, so composition is contravariant. -/
def symmetricPowerPullbackMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (symmetricPowerEvaluationMatrix n)⁻¹ * symmetricPowerTransformedEvaluationMatrix n A
-- Polynomial coordinates are ordered as `(x, y)`, while the original pair is `(y, x)`.
private def symmetricPowerSubstitutionMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix Fin.revPerm Fin.revPerm

private theorem symmetricPowerSubstitutionMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerSubstitutionMatrix (A * B) =
      symmetricPowerSubstitutionMatrix A * symmetricPowerSubstitutionMatrix B := by
  exact (Matrix.submatrix_mul_equiv A B _ Fin.revPerm _).symm

private def symmetricPowerActionPolynomial (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin (n + 1)) : Polynomial ℂ :=
  (Polynomial.X ^ (j : ℕ) : Polynomial ℂ).homogSubst n (symmetricPowerSubstitutionMatrix A)

private theorem symmetricPowerActionPolynomial_eq (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin (n + 1)) :
    symmetricPowerActionPolynomial n A j =
      (Polynomial.C (A 1 1) * Polynomial.X + Polynomial.C (A 1 0)) ^ (j : ℕ) *
        (Polynomial.C (A 0 1) * Polynomial.X + Polynomial.C (A 0 0)) ^ (j.rev : ℕ) := by
  rw [symmetricPowerActionPolynomial, Polynomial.homogSubst_eq_sum, Finset.sum_eq_single (j : ℕ)]
  · simp [symmetricPowerSubstitutionMatrix, Matrix.submatrix_apply, Fin.val_rev,
      Nat.succ_sub_succ_eq_sub]
  · intro i _ hij
    simp [Polynomial.coeff_X_pow, hij]
  · exact fun hj ↦ (hj (Finset.mem_range.mpr j.isLt)).elim

private theorem symmetricPowerActionPolynomial_natDegree_le (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (n + 1)) :
    (symmetricPowerActionPolynomial n A j).natDegree ≤ n :=
  Polynomial.natDegree_homogSubst_le _ _ _

private def symmetricPowerCoefficientMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r j ↦ (symmetricPowerActionPolynomial n A j).coeff r
private theorem symmetricPowerEvaluationMatrix_mul_coefficients (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerEvaluationMatrix n * symmetricPowerCoefficientMatrix n A =
      symmetricPowerTransformedEvaluationMatrix n A := by
  ext i j
  rw [Matrix.mul_apply]
  have heval := (symmetricPowerActionPolynomial n A j).eval_eq_sum_range'
    (Nat.lt_succ_of_le (symmetricPowerActionPolynomial_natDegree_le n A j)) (i : ℂ)
  rw [← Fin.sum_univ_eq_sum_range] at heval
  simp only [symmetricPowerEvaluationMatrix, symmetricPowerCoefficientMatrix,
    Matrix.projVandermonde_apply, Pi.one_apply, one_pow]
  calc
    _ = ∑ r : Fin (n + 1),
        (symmetricPowerActionPolynomial n A j).coeff r * (i : ℂ) ^ (r : ℕ) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = (symmetricPowerActionPolynomial n A j).eval (i : ℂ) := heval.symm
    _ = _ := by
      simp [symmetricPowerActionPolynomial_eq, symmetricPowerTransformedEvaluationMatrix,
        symmetricPowerTransformedCoordinates, Matrix.projVandermonde_apply]
      congr 1 <;> ring
private theorem symmetricPowerPullbackMatrix_eq_coefficients (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerPullbackMatrix n A = symmetricPowerCoefficientMatrix n A := by
  rw [symmetricPowerPullbackMatrix,
    ← symmetricPowerEvaluationMatrix_mul_coefficients n A, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (symmetricPowerEvaluationMatrix_isUnit n), Matrix.one_mul]
private theorem symmetricPowerActionPolynomial_coeff_top (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (n + 1)) :
    (symmetricPowerActionPolynomial n A j).coeff n =
      (A 1 1) ^ (j : ℕ) * (A 0 1) ^ (j.rev : ℕ) := by
  let p := (Polynomial.C (A 1 1) * Polynomial.X + Polynomial.C (A 1 0)) ^ (j : ℕ)
  let q := (Polynomial.C (A 0 1) * Polynomial.X + Polynomial.C (A 0 0)) ^ (j.rev : ℕ)
  have hp : p.natDegree ≤ (j : ℕ) := by
    dsimp [p]
    simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ)
      (Polynomial.natDegree_linear_le (a := A 1 1) (b := A 1 0))
  have hq : q.natDegree ≤ (j.rev : ℕ) := by
    dsimp [q]
    simpa using Polynomial.natDegree_pow_le_of_le (j.rev : ℕ)
      (Polynomial.natDegree_linear_le (a := A 0 1) (b := A 0 0))
  have hmul := Polynomial.coeff_mul_add_eq_of_natDegree_le hp hq
  have hmul' : (p * q).coeff n = p.coeff j * q.coeff j.rev := by
    simpa only [j.add_rev_cast] using hmul
  rw [symmetricPowerActionPolynomial_eq]
  change (p * q).coeff n = _
  rw [hmul', show p.coeff j = (A 1 1) ^ (j : ℕ) by
    dsimp [p]
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := (j : ℕ))
      (n := 1) (Polynomial.natDegree_linear_le (a := A 1 1) (b := A 1 0)),
    show q.coeff j.rev = (A 0 1) ^ (j.rev : ℕ) by
      dsimp [q]
      simpa using Polynomial.coeff_pow_of_natDegree_le (m := (j.rev : ℕ))
        (n := 1) (Polynomial.natDegree_linear_le (a := A 0 1) (b := A 0 0))]
/-- The interpolated matrix acts on every homogeneous binary input, not only the sample points. -/
theorem symmetricPowerPullbackMatrix_homogeneous (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ) (j : Fin (n + 1)) :
    (∑ r : Fin (n + 1), x ^ (r : ℕ) * y ^ (r.rev : ℕ) *
      symmetricPowerPullbackMatrix n A r j) =
        (A 1 1 * x + A 1 0 * y) ^ (j : ℕ) *
          (A 0 1 * x + A 0 0 * y) ^ (j.rev : ℕ) := by
  rw [symmetricPowerPullbackMatrix_eq_coefficients]
  simp only [symmetricPowerCoefficientMatrix]
  rw [show (∑ r : Fin (n + 1), x ^ (r : ℕ) * y ^ (r.rev : ℕ) *
      (symmetricPowerActionPolynomial n A j).coeff r) =
      ∑ r : Fin (n + 1), (symmetricPowerActionPolynomial n A j).coeff r *
        x ^ (r : ℕ) * y ^ (r.rev : ℕ) by
    apply Finset.sum_congr rfl; intro r _; ring]
  by_cases hy : y = 0
  · subst y
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [Fin.val_last, Fin.rev_last]
      rw [symmetricPowerActionPolynomial_coeff_top]
      rw [show x ^ n = x ^ (j : ℕ) * x ^ (j.rev : ℕ) by
        rw [← pow_add, j.add_rev_cast]]
      norm_num
      ring
    · intro r _ hr
      have hrrev : r.rev ≠ 0 := by
        intro h
        apply hr
        rw [← Fin.rev_inj]
        simpa using h
      have hrrevNat : (r.rev : ℕ) ≠ 0 := by exact_mod_cast hrrev
      rw [zero_pow hrrevNat, mul_zero]
    · simp
  · have heval := Polynomial.eval_homogenize
      (symmetricPowerActionPolynomial_natDegree_le n A j) ![x, y] (by simpa using hy)
    have hsum : (∑ r : Fin (n + 1), (symmetricPowerActionPolynomial n A j).coeff r *
        x ^ (r : ℕ) * y ^ (r.rev : ℕ)) =
        MvPolynomial.eval ![x, y] ((symmetricPowerActionPolynomial n A j).homogenize n) := by
      simp only [Fin.val_rev, Nat.succ_sub_succ_eq_sub]
      rw [← MvPolynomial.aeval_eq_eval, Polynomial.aeval_homogenize_eq_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Fin.sum_univ_eq_sum_range (fun i ↦
          (symmetricPowerActionPolynomial n A j).coeff i * x ^ i * y ^ (n - i))]
      simp [mul_assoc]
    rw [hsum, heval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [symmetricPowerActionPolynomial_eq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have hlin (a b : ℂ) : b * (x / y) + a = (b * x + a * y) / y := by
      field_simp
    rw [hlin, hlin, div_pow, div_pow, div_mul_div_comm, ← pow_add, j.add_rev_cast]
    field_simp
/-- Pullback matrices compose contravariantly, as matrices of homogeneous substitution. -/
theorem symmetricPowerPullbackMatrix_mul (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerPullbackMatrix n A * symmetricPowerPullbackMatrix n B =
      symmetricPowerPullbackMatrix n (B * A) := by
  rw [symmetricPowerPullbackMatrix_eq_coefficients n A,
    symmetricPowerPullbackMatrix_eq_coefficients n B,
    symmetricPowerPullbackMatrix_eq_coefficients n (B * A)]
  ext i j
  let p := symmetricPowerActionPolynomial n B j
  have hsum : p = ∑ r : Fin (n + 1), Polynomial.C (p.coeff r) * Polynomial.X ^ (r : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Polynomial.C (p.coeff r) * Polynomial.X ^ r)]
    exact p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
      (symmetricPowerActionPolynomial_natDegree_le n B j))
  have hcomp : symmetricPowerActionPolynomial n (B * A) j =
      p.homogSubst n (symmetricPowerSubstitutionMatrix A) := by
    rw [symmetricPowerActionPolynomial, symmetricPowerSubstitutionMatrix_mul,
      Polynomial.homogSubst_mul_matrix]
    rfl
  simp only [Matrix.mul_apply, symmetricPowerCoefficientMatrix, hcomp]
  conv_rhs => rw [hsum, Polynomial.sum_homogSubst]
  simp only [Polynomial.C_mul_homogSubst, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro r _
  change (symmetricPowerActionPolynomial n A r).coeff i * p.coeff r =
    p.coeff r * (symmetricPowerActionPolynomial n A r).coeff i
  exact mul_comm _ _

/-- The determinant of the degree-`n` pullback action. -/
theorem symmetricPowerPullbackMatrix_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricPowerPullbackMatrix n A).det = A.det ^ (n * (n + 1) / 2) := by
  rw [symmetricPowerPullbackMatrix, Matrix.det_mul, Matrix.det_nonsing_inv,
    symmetricPowerTransformedEvaluationMatrix_det, Ring.inverse_eq_inv]
  field_simp [symmetricPowerEvaluationMatrix_det_ne_zero]
/-- The component-column degree-`n` symmetric-power representation. -/
def symmetricPowerRepresentationMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (symmetricPowerPullbackMatrix n A).transpose

/-- Component-column symmetric-power matrices compose in the ordinary order. -/
theorem symmetricPowerRepresentationMatrix_mul (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerRepresentationMatrix n A * symmetricPowerRepresentationMatrix n B =
      symmetricPowerRepresentationMatrix n (A * B) := by
  rw [symmetricPowerRepresentationMatrix, symmetricPowerRepresentationMatrix,
    symmetricPowerRepresentationMatrix, ← Matrix.transpose_mul,
    symmetricPowerPullbackMatrix_mul n B A]

/-- A component column transforms by the ordinary symmetric-power representation. -/
theorem symmetricPowerRepresentationMatrix_transformation (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ) (j : Fin (n + 1)) :
    (∑ r, symmetricPowerRepresentationMatrix n A j r *
      x ^ (r : ℕ) * y ^ (r.rev : ℕ)) =
        (A 1 1 * x + A 1 0 * y) ^ (j : ℕ) *
          (A 0 1 * x + A 0 0 * y) ^ (j.rev : ℕ) := by
  simp only [symmetricPowerRepresentationMatrix, Matrix.transpose_apply]
  calc
    _ = ∑ r : Fin (n + 1), x ^ (r : ℕ) * y ^ (r.rev : ℕ) *
        symmetricPowerPullbackMatrix n A r j := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := symmetricPowerPullbackMatrix_homogeneous n A x y j

theorem symmetricPowerRepresentationMatrix_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricPowerRepresentationMatrix n A).det = A.det ^ (n * (n + 1) / 2) := by
  rw [symmetricPowerRepresentationMatrix, Matrix.det_transpose,
    symmetricPowerPullbackMatrix_det]
end
end ModularForm
