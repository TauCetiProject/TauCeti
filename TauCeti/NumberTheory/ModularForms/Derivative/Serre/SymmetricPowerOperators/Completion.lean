/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.SymmetricPowerOperators.Core
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Symmetric-power determinants, solution bases, and representations

This file completes the symmetric-power construction with the covariant jet determinant,
regular-domain solution basis, and the actual symmetric-power representation law.
-/

public section

open Complex UpperHalfPlane Derivative
open scoped Manifold MatrixGroups

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

private theorem serreDerivativeIterate_finset_sum {ι : Type*} (s : Finset ι) {k : ℂ}
    {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, MDiff (f i)) (r : ℕ) :
    serreDerivativeIterate k r (∑ i ∈ s, f i) =
      ∑ i ∈ s, serreDerivativeIterate k r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [serreDerivativeIterate_zero_function]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        serreDerivativeIterate_add (hf i (by simp))
          (MDifferentiable.sum fun j hj ↦ hf j (by simp [hj])) r, ih]
      intro j hj
      exact hf j (by simp [hj])
/-- Every standard mixed product of two solutions is annihilated by the canonical operator. -/
theorem canonicalSymmetricPowerOperator_annihilates_basisProduct {n : ℕ} {k : ℤ}
    {b₁ b₀ f g : ℍ → ℂ} (j : Fin (n + 1)) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hfhol : MDiff f) (hghol : MDiff g) (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) :
    (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k)
      (symmetricPowerBasisProduct n f g j) = 0 := by
  apply canonicalSymmetricPowerOperator_annihilates_product_of_polarization hb₁ hb₀
  · intro i
    split_ifs <;> assumption
  · intro i
    split_ifs <;> assumption

/-- The covariant jet, read in the ambient complex coordinate of the upper half-plane. -/
def symmetricPowerJetState (n : ℕ) (k : ℤ) (u : ℍ → ℂ) (z : ℂ) :
    Fin (n + 1) → ℂ :=
  fun r ↦ serreDerivativeIterate ((n : ℂ) * k) r u (ofComplex z)

/-- The analytic first-order companion system of the canonical changing-weight Serre equation. -/
private def symmetricPowerCompanionLinearMapLinear (n : ℕ) (k : ℤ)
    (b₁ b₀ : ℍ → ℂ) (z : ℂ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun v r := 2 * (Real.pi : ℂ) * I *
    ((if hr : (r : ℕ) < n then v ⟨r + 1, by omega⟩ else
        -∑ l : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ l (ofComplex z) * v l) +
      (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹) * EisensteinSeries.E2 (ofComplex z) * v r)
  map_add' v w := by
    funext r
    by_cases hr : (r : ℕ) < n
    · simp [hr]
      ring
    · simp only [hr, ↓reduceDIte, Pi.add_apply]
      rw [show (∑ x, symmetricPowerEliminationCoeff n b₁ b₀ x (ofComplex z) *
          (v x + w x)) =
          (∑ x, symmetricPowerEliminationCoeff n b₁ b₀ x (ofComplex z) * v x) +
          ∑ x, symmetricPowerEliminationCoeff n b₁ b₀ x (ofComplex z) * w x by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      ring
  map_smul' c v := by
    funext r
    by_cases hr : (r : ℕ) < n
    · simp [hr]
      ring
    · simp only [hr, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ x, symmetricPowerEliminationCoeff n b₁ b₀ x (ofComplex z) *
          (c * v x)) = c * ∑ x, symmetricPowerEliminationCoeff n b₁ b₀ x (ofComplex z) *
          v x by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring]
      simp only [RingHom.id_apply]
      ring

/-- The companion endomorphism is continuous on the finite-dimensional jet space. -/
def symmetricPowerCompanionLinearMap (n : ℕ) (k : ℤ) (b₁ b₀ : ℍ → ℂ) (z : ℂ) :
    (Fin (n + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap (symmetricPowerCompanionLinearMapLinear n k b₁ b₀ z)

@[simp]
theorem symmetricPowerCompanionLinearMap_apply (n : ℕ) (k : ℤ)
    (b₁ b₀ : ℍ → ℂ) (z : ℂ) (v : Fin (n + 1) → ℂ) (r : Fin (n + 1)) :
    symmetricPowerCompanionLinearMap n k b₁ b₀ z v r = 2 * (Real.pi : ℂ) * I *
      ((if hr : (r : ℕ) < n then v ⟨r + 1, by omega⟩ else
          -∑ l : Fin (n + 1), symmetricPowerEliminationCoeff n b₁ b₀ l (ofComplex z) * v l) +
        (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹) * EisensteinSeries.E2 (ofComplex z) * v r) :=
  (rfl)

/-- Holomorphic original coefficients give an analytic companion system throughout `ℍ`. -/
theorem symmetricPowerCompanionLinearMap_analyticAt {n : ℕ} {k : ℤ}
    {b₁ b₀ : ℍ → ℂ} (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (symmetricPowerCompanionLinearMap n k b₁ b₀) z := by
  have hdiff : DifferentiableOn ℂ (symmetricPowerCompanionLinearMap n k b₁ b₀)
      {w : ℂ | 0 < w.im} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    rw [TauCeti.differentiableAt_clm_apply]
    intro v
    apply differentiableAt_pi.mpr
    intro r
    have helim (l : Fin (n + 1)) : DifferentiableAt ℂ
        (fun q : ℂ ↦ symmetricPowerEliminationCoeff n b₁ b₀ l (ofComplex q)) w :=
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
        (symmetricPowerEliminationCoeff_mdifferentiable hb₁ hb₀ l) hw).differentiableAt
    have hsum : DifferentiableAt ℂ
        (fun q : ℂ ↦ ∑ l : Fin (n + 1),
          symmetricPowerEliminationCoeff n b₁ b₀ l (ofComplex q) * v l) w :=
      by
        convert (DifferentiableAt.sum (u := (Finset.univ : Finset (Fin (n + 1))))
          fun l _ ↦ (helim l).mul (differentiableAt_const (c := v l))) using 1
        ext q
        simp
    have hE₂ : DifferentiableAt ℂ (fun q : ℂ ↦ EisensteinSeries.E2 (ofComplex q)) w :=
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex E2_mdifferentiable hw).differentiableAt
    rw [show (fun q : ℂ ↦ symmetricPowerCompanionLinearMap n k b₁ b₀ q v r) =
        fun q ↦ 2 * (Real.pi : ℂ) * I *
          ((if hr : (r : ℕ) < n then v ⟨r + 1, by omega⟩ else
              -∑ l : Fin (n + 1),
                symmetricPowerEliminationCoeff n b₁ b₀ l (ofComplex q) * v l) +
            (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹) *
              EisensteinSeries.E2 (ofComplex q) * v r) by
      funext q
      exact symmetricPowerCompanionLinearMap_apply n k b₁ b₀ q v r]
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.add
    · split
      · exact differentiableAt_const (c := v ⟨r + 1, by omega⟩)
      · exact hsum.neg
    · exact (hE₂.const_mul _).mul_const _
  exact hdiff.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- A holomorphic scalar solution gives a solution of the analytic companion system. -/
theorem symmetricPowerJetState_hasDerivAt {n : ℕ} {k : ℤ} {b₁ b₀ u : ℍ → ℂ}
    (hu : MDiff u)
    (hL : (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) u = 0)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (symmetricPowerJetState n k u)
      (symmetricPowerCompanionLinearMap n k b₁ b₀ z
        (symmetricPowerJetState n k u z)) z := by
  apply hasDerivAt_pi.mpr
  intro r
  let F : ℍ → ℂ := serreDerivativeIterate ((n : ℂ) * k) r u
  have hF : MDiff F := serreDerivativeIterate_mdifferentiable hu r
  have hdiff : DifferentiableAt ℂ (F ∘ ofComplex) z := by
    simpa [ofComplex_apply_of_im_pos hz] using mdifferentiableAt_iff.mp (hF (ofComplex z))
  have hderiv : HasDerivAt (F ∘ ofComplex) (deriv (F ∘ ofComplex) z) z :=
    hdiff.hasDerivAt
  apply hderiv.congr_deriv
  have hpi : (2 * (Real.pi : ℂ) * I : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero, Complex.I_ne_zero]
  have hserre : deriv (F ∘ ofComplex) z = 2 * (Real.pi : ℂ) * I *
      (serreDerivative (((n : ℂ) * k) + 2 * (r : ℕ)) F (ofComplex z) +
        ((((n : ℂ) * k) + 2 * (r : ℕ)) * 12⁻¹) *
          EisensteinSeries.E2 (ofComplex z) * F (ofComplex z)) := by
    rw [serreDerivative_apply, normalizedDerivOfComplex]
    simp only [ofComplex_apply_of_im_pos hz]
    field_simp [hpi]
    ring
  rw [hserre]
  change _ = symmetricPowerCompanionLinearMap n k b₁ b₀ z
    (symmetricPowerJetState n k u z) r
  rw [symmetricPowerCompanionLinearMap_apply]
  by_cases hr : (r : ℕ) < n
  · simp only [hr, ↓reduceDIte, symmetricPowerJetState, F]
    rw [← serreDerivativeIterate_succ]
  · have hrn : (r : ℕ) = n := by omega
    have hrLast : r = Fin.last n := Fin.eq_of_val_eq (by simpa using hrn)
    subst r
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, symmetricPowerJetState, F]
    have hLz := congrFun hL (ofComplex z)
    rw [ChangingSerreOperator.apply, Fin.sum_univ_castSucc] at hLz
    simp only [canonicalSymmetricPowerOperator_castSucc,
      canonicalSymmetricPowerOperator_last, Pi.add_apply,
      Pi.zero_apply, one_mul] at hLz
    rw [← serreDerivativeIterate_succ]
    congr 2
    simp only [Finset.sum_apply, Pi.mul_apply] at hLz
    simp only [Fin.val_castSucc, Fin.val_last] at hLz
    linear_combination hLz
/-- The covariant jet matrix: rows are derivative orders; columns are monomial exponents. -/
def symmetricPowerJetMatrix (n : ℕ) (k : ℤ) (f g : ℍ → ℂ) (z : ℍ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r j ↦ serreDerivativeIterate ((n : ℂ) * k) r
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
/-- Projective sample coordinates after the ordered pair is acted on by `A` on the right. -/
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
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hfhol : MDiff f) (hghol : MDiff g)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ) :
    symmetricPowerBinomialEvaluationMatrix n * (symmetricPowerJetMatrix n k f g z).transpose =
      symmetricPowerTransformedEvaluationMatrix n (symmetricPowerSolutionMatrix k f g z) *
        (symmetricPowerRecursionMatrixAt n b₁ b₀ z).transpose := by
  ext i r
  let c : ℂ := i
  let y : ℍ → ℂ := f + c • g
  have hyhol : MDiff y := hfhol.add (MDifferentiable.const_smul c hghol)
  have hysol : IsSerreSecondOrderSolution k b₁ b₀ y :=
    IsSerreSecondOrderSolution.add hfhol (MDifferentiable.const_smul c hghol) hf
      (IsSerreSecondOrderSolution.smul c hg)
  have hdy : serreDerivative k y = serreDerivative k f + c • serreDerivative k g := by
    change serreDerivative k (f + c • g) = serreDerivative k f + c • serreDerivative k g
    rw [serreDerivative_add k hfhol (MDifferentiable.const_smul c hghol),
      serreDerivative_smul k c hghol]
  have hbin := add_smul_pow_eq_sum_symmetricPowerBasisProduct n c f g
  have hterm (j : ℕ) : MDiff (f ^ (n - j) * g ^ j) :=
    (hfhol.pow (n - j)).mul (hghol.pow j)
  have hiter := congrArg (serreDerivativeIterate ((n : ℂ) * k) r) hbin
  rw [serreDerivativeIterate_finset_sum (Finset.range (n + 1))
    (fun j _ ↦ MDifferentiable.const_smul _ (hterm j)) r] at hiter
  simp_rw [serreDerivativeIterate_smul r] at hiter
  have hexp := serreDerivativeIterate_pow_eq_symmetricPowerExpansion
    (n := n) (r := (r : ℕ))
    hb₁ hb₀ hyhol hysol
  have hleft := congrFun hiter.symm z
  have hright := congrFun hexp z
  rw [Matrix.mul_apply]
  calc
    _ = serreDerivativeIterate ((n : ℂ) * k) r (y ^ n) z := by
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
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hfhol : MDiff f) (hghol : MDiff g)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ) :
    (symmetricPowerJetMatrix n k f g z).det =
      (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℂ)) *
        (f z * serreDerivative k g z - g z * serreDerivative k f z) ^
          (n * (n + 1) / 2) := by
  have hdet := congrArg Matrix.det
    (symmetricPower_jet_factorization (n := n) hb₁ hb₀ hfhol hghol hf hg z)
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
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hfhol : MDiff f) (hghol : MDiff g)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ)
    (hW : f z * serreDerivative k g z - g z * serreDerivative k f z ≠ 0) :
    (symmetricPowerJetMatrix n k f g z).det ≠ 0 := by
  rw [symmetricPowerJetMatrix_det hb₁ hb₀ hfhol hghol hf hg]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    exact_mod_cast (Nat.factorial_ne_zero (j : ℕ))) (pow_ne_zero _ hW)
/-- The ordered mixed products form the complete basis of symmetric-power initial jets. -/
noncomputable def symmetricPowerSolutionJetBasis {n : ℕ} {k : ℤ} {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hfhol : MDiff f) (hghol : MDiff g)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g) (z : ℍ)
    (hW : f z * serreDerivative k g z - g z * serreDerivative k f z ≠ 0) :
    Module.Basis (Fin (n + 1)) ℂ (Fin (n + 1) → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent <|
    Matrix.linearIndependent_cols_of_det_ne_zero <|
      symmetricPowerJetMatrix_det_ne_zero hb₁ hb₀ hfhol hghol hf hg z hW
/-- Initial covariant jets determine equality through the actual analytic companion system. -/
private theorem symmetricPowerJetState_eqOn_of_initial
    {n : ℕ} {k : ℤ} {b₁ b₀ h q : ℍ → ℂ} {V : Set ℂ} {z : ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hVopen : IsOpen V) (hVconn : IsPreconnected V) (hzV : z ∈ V)
    (hVupper : V ⊆ {w : ℂ | 0 < w.im}) (hhhol : MDiff h) (hqhol : MDiff q)
    (hh : (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) h = 0)
    (hq : (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) q = 0)
    (hinitial : symmetricPowerJetState n k h z = symmetricPowerJetState n k q z) :
    Set.EqOn (symmetricPowerJetState n k h) (symmetricPowerJetState n k q) V := by
  have hhstate : DifferentiableOn ℂ (symmetricPowerJetState n k h) V := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro r
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (serreDerivativeIterate_mdifferentiable hhhol r)
      (hVupper hw)).differentiableAt
  have hqstate : DifferentiableOn ℂ (symmetricPowerJetState n k q) V := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro r
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (serreDerivativeIterate_mdifferentiable hqhol r)
      (hVupper hw)).differentiableAt
  have hVnhds : V ∈ nhds z := hVopen.mem_nhds hzV
  have hhodestate : ∀ᶠ w in nhds z, HasDerivAt (symmetricPowerJetState n k h)
      (symmetricPowerCompanionLinearMap n k b₁ b₀ w
        (symmetricPowerJetState n k h w)) w :=
    Filter.eventually_of_mem hVnhds fun w hw ↦
      symmetricPowerJetState_hasDerivAt hhhol hh (hVupper hw)
  have hqodestate : ∀ᶠ w in nhds z, HasDerivAt (symmetricPowerJetState n k q)
      (symmetricPowerCompanionLinearMap n k b₁ b₀ w
        (symmetricPowerJetState n k q w)) w :=
    Filter.eventually_of_mem hVnhds fun w hw ↦
      symmetricPowerJetState_hasDerivAt hqhol hq (hVupper hw)
  have hA := symmetricPowerCompanionLinearMap_analyticAt (n := n) (k := k)
    hb₁ hb₀ (hVupper hzV)
  exact (show Set.EqOn (symmetricPowerJetState n k h)
      (symmetricPowerJetState n k q) V from
    TauCeti.eqOn_of_hasDerivAt_clm_apply_add
      (A := symmetricPowerCompanionLinearMap n k b₁ b₀)
      (b := fun _ ↦ 0) (v₁ := symmetricPowerJetState n k h)
      (v₂ := symmetricPowerJetState n k q) (U := V) (z₀ := z)
      hVopen hVconn hzV hA hhstate hqstate
      (by simpa only [add_zero] using hhodestate)
      (by simpa only [add_zero] using hqodestate) hinitial)

/-- Analytic initial-jet uniqueness gives the mixed-product basis on a regular connected domain. -/
theorem symmetricPowerBasisProduct_spans_regularDomain {n : ℕ} {k : ℤ}
    {b₁ b₀ f g h : ℍ → ℂ} {V : Set ℂ} {z : ℂ}
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (hfhol : MDiff f) (hghol : MDiff g)
    (hf : IsSerreSecondOrderSolution k b₁ b₀ f)
    (hg : IsSerreSecondOrderSolution k b₁ b₀ g)
    (hVopen : IsOpen V) (hVconn : IsPreconnected V) (hzV : z ∈ V)
    (hVupper : V ⊆ {w : ℂ | 0 < w.im})
    (hW : f (ofComplex z) * serreDerivative k g (ofComplex z) -
      g (ofComplex z) * serreDerivative k f (ofComplex z) ≠ 0)
    (hhhol : MDiff h)
    (hh : (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) h = 0) :
    ∃ c : Fin (n + 1) → ℂ,
      Set.EqOn (h ∘ ofComplex)
        ((∑ j, c j • symmetricPowerBasisProduct n f g j) ∘ ofComplex) V := by
  classical
  let J := symmetricPowerJetMatrix n k f g (ofComplex z)
  let v : Fin (n + 1) → ℂ :=
    fun r ↦ serreDerivativeIterate ((n : ℂ) * k) r h (ofComplex z)
  let c := Matrix.mulVec J⁻¹ v
  have hunit : IsUnit J.det := isUnit_iff_ne_zero.mpr <|
    symmetricPowerJetMatrix_det_ne_zero hb₁ hb₀ hfhol hghol hf hg (ofComplex z) hW
  have hc : Matrix.mulVec J c = v := by
    change Matrix.mulVec J (Matrix.mulVec J⁻¹ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let q := ∑ j, c j • symmetricPowerBasisProduct n f g j
  have hterm (j : Fin (n + 1)) : MDiff (symmetricPowerBasisProduct n f g j) := by
    rw [symmetricPowerBasisProduct_eq]
    exact (hfhol.pow _).mul (hghol.pow _)
  have hqhol : MDiff q :=
    MDifferentiable.sum fun j _ ↦ MDifferentiable.const_smul _ (hterm j)
  have hq : (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k) q = 0 := by
    change (canonicalSymmetricPowerOperator n b₁ b₀).apply ((n : ℂ) * k)
      (∑ j, c j • symmetricPowerBasisProduct n f g j) = 0
    rw [ChangingSerreOperator.apply_finset_sum _ _ fun j _ ↦
      MDifferentiable.const_smul _ (hterm j)]
    apply Finset.sum_eq_zero; intro j _
    rw [ChangingSerreOperator.apply_smul _,
      canonicalSymmetricPowerOperator_annihilates_basisProduct j hb₁ hb₀ hfhol hghol hf hg]
    simp
  have hinitial : symmetricPowerJetState n k h z = symmetricPowerJetState n k q z := by
    funext r
    change serreDerivativeIterate ((n : ℂ) * k) r h (ofComplex z) =
      serreDerivativeIterate ((n : ℂ) * k) r q (ofComplex z)
    symm
    have hifun := serreDerivativeIterate_finset_sum (k := (n : ℂ) * k) Finset.univ
      (fun j _ ↦ MDifferentiable.const_smul (c j) (hterm j)) r
    simp_rw [serreDerivativeIterate_smul r] at hifun
    have hi := congrFun hifun (ofComplex z)
    have hcr := congrFun hc r
    have hi' : serreDerivativeIterate ((n : ℂ) * k) r q (ofComplex z) =
        ∑ j, c j * serreDerivativeIterate ((n : ℂ) * k) r
          (symmetricPowerBasisProduct n f g j) (ofComplex z) := by
      simpa [q, serreDerivativeIterate_smul, smul_eq_mul] using hi
    have hcr' : (∑ j, c j * serreDerivativeIterate ((n : ℂ) * k) r
        (symmetricPowerBasisProduct n f g j) (ofComplex z)) =
          serreDerivativeIterate ((n : ℂ) * k) r h (ofComplex z) := by
      simpa [J, v, Matrix.mulVec, dotProduct, symmetricPowerJetMatrix, mul_comm] using hcr
    exact hi'.trans hcr'
  have hstate := symmetricPowerJetState_eqOn_of_initial
    hb₁ hb₀ hVopen hVconn hzV hVupper hhhol hqhol hh hq hinitial
  refine ⟨c, fun w hw ↦ ?_⟩
  have hwstate := congrFun (hstate hw) (0 : Fin (n + 1))
  simpa [symmetricPowerJetState, q] using hwstate
/-- The canonical matrix of the degree-`n` symmetric-power action. -/
def symmetricPowerRepresentationMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (symmetricPowerEvaluationMatrix n)⁻¹ * symmetricPowerTransformedEvaluationMatrix n A
private def symmetricPowerActionPolynomial (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (j : Fin (n + 1)) : Polynomial ℂ :=
  (Polynomial.C (A 1 1) * Polynomial.X + Polynomial.C (A 1 0)) ^ (j : ℕ) *
    (Polynomial.C (A 0 1) * Polynomial.X + Polynomial.C (A 0 0)) ^ (j.rev : ℕ)
private theorem symmetricPowerActionPolynomial_natDegree_le (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (n + 1)) :
    (symmetricPowerActionPolynomial n A j).natDegree ≤ n := by
  apply (Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_pow_le_of_le _ Polynomial.natDegree_linear_le)
    (Polynomial.natDegree_pow_le_of_le _ Polynomial.natDegree_linear_le)).trans
  simpa using j.add_rev_cast.le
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
      simp [symmetricPowerActionPolynomial, symmetricPowerTransformedEvaluationMatrix,
        symmetricPowerTransformedCoordinates, Matrix.projVandermonde_apply]
      congr 1 <;> ring
private theorem symmetricPowerRepresentationMatrix_eq_coefficients (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerRepresentationMatrix n A = symmetricPowerCoefficientMatrix n A := by
  rw [symmetricPowerRepresentationMatrix,
    ← symmetricPowerEvaluationMatrix_mul_coefficients n A, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (symmetricPowerEvaluationMatrix_isUnit n), Matrix.one_mul]
private theorem homogeneousCoefficientSum_eq_mul_eval (p : Polynomial ℂ) (n : ℕ)
    (hp : p.natDegree ≤ n) (x y : ℂ) (hy : y ≠ 0) :
    (∑ r : Fin (n + 1), p.coeff r * x ^ (r : ℕ) * y ^ (r.rev : ℕ)) =
      y ^ n * p.eval (x / y) := by
  have heval := p.eval_eq_sum_range' (Nat.lt_succ_of_le hp) (x / y)
  rw [← Fin.sum_univ_eq_sum_range] at heval
  rw [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hr : (r : ℕ) ≤ n := Nat.le_of_lt_succ r.isLt
  rw [div_pow, Fin.val_rev, Nat.succ_sub_succ_eq_sub, pow_sub₀ y hy hr]
  field_simp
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
  rw [symmetricPowerActionPolynomial]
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
theorem symmetricPowerRepresentationMatrix_homogeneous (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ℂ) (j : Fin (n + 1)) :
    (∑ r : Fin (n + 1), x ^ (r : ℕ) * y ^ (r.rev : ℕ) *
      symmetricPowerRepresentationMatrix n A r j) =
        (A 1 1 * x + A 1 0 * y) ^ (j : ℕ) *
          (A 0 1 * x + A 0 0 * y) ^ (j.rev : ℕ) := by
  rw [symmetricPowerRepresentationMatrix_eq_coefficients]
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
  · rw [homogeneousCoefficientSum_eq_mul_eval _ n
      (symmetricPowerActionPolynomial_natDegree_le n A j) x y hy]
    simp only [symmetricPowerActionPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have hlin (a b : ℂ) : b * (x / y) + a = (b * x + a * y) / y := by
      field_simp
    rw [hlin, hlin, div_pow, div_pow, div_mul_div_comm, ← pow_add, j.add_rev_cast]
    field_simp
private theorem symmetricPowerTransformedEvaluationMatrix_mul_representation (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerTransformedEvaluationMatrix n A * symmetricPowerRepresentationMatrix n B =
      symmetricPowerTransformedEvaluationMatrix n (B * A) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [symmetricPowerTransformedEvaluationMatrix, symmetricPowerTransformedCoordinates,
    Matrix.projVandermonde_apply, Matrix.mul_apply]
  convert symmetricPowerRepresentationMatrix_homogeneous n B
    (A 1 0 + (i : ℂ) * A 1 1) (A 0 0 + (i : ℂ) * A 0 1) j using 1
  simp only [Fin.sum_univ_two]
  congr 1 <;> ring
/-- The canonical symmetric-power matrices form the right-action representation. -/
theorem symmetricPowerRepresentationMatrix_mul (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerRepresentationMatrix n A * symmetricPowerRepresentationMatrix n B =
      symmetricPowerRepresentationMatrix n (B * A) := by
  have h : symmetricPowerEvaluationMatrix n *
      (symmetricPowerRepresentationMatrix n A * symmetricPowerRepresentationMatrix n B) =
        symmetricPowerEvaluationMatrix n * symmetricPowerRepresentationMatrix n (B * A) := by
    rw [symmetricPowerRepresentationMatrix_eq_coefficients n A,
      symmetricPowerRepresentationMatrix_eq_coefficients n (B * A), ← Matrix.mul_assoc,
      symmetricPowerEvaluationMatrix_mul_coefficients,
      symmetricPowerTransformedEvaluationMatrix_mul_representation,
      symmetricPowerEvaluationMatrix_mul_coefficients]
  calc
    _ = (symmetricPowerEvaluationMatrix n)⁻¹ *
        (symmetricPowerEvaluationMatrix n *
          (symmetricPowerRepresentationMatrix n A *
            symmetricPowerRepresentationMatrix n B)) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        (symmetricPowerEvaluationMatrix_isUnit n), Matrix.one_mul]
    _ = (symmetricPowerEvaluationMatrix n)⁻¹ *
        (symmetricPowerEvaluationMatrix n * symmetricPowerRepresentationMatrix n (B * A)) := by
      rw [h]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        (symmetricPowerEvaluationMatrix_isUnit n), Matrix.one_mul]
/-- Interpolation characterizes the canonical symmetric-power matrix. -/
theorem symmetricPowerEvaluationMatrix_mul_representation (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricPowerEvaluationMatrix n * symmetricPowerRepresentationMatrix n A =
      symmetricPowerTransformedEvaluationMatrix n A := by
  rw [symmetricPowerRepresentationMatrix, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (symmetricPowerEvaluationMatrix_isUnit n), Matrix.one_mul]
/-- Entrywise transformation law: the matrix sends binary monomials to their right-translates. -/
theorem symmetricPowerRepresentationMatrix_transformation (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (n + 1)) :
    (∑ r, symmetricPowerEvaluationMatrix n i r *
        symmetricPowerRepresentationMatrix n A r j) =
      (symmetricPowerTransformedCoordinates A i).1 ^ (j : ℕ) *
        (symmetricPowerTransformedCoordinates A i).2 ^ (j.rev : ℕ) := by
  have h := congrArg (fun M ↦ M i j) (symmetricPowerEvaluationMatrix_mul_representation n A)
  simpa [Matrix.mul_apply, symmetricPowerTransformedEvaluationMatrix,
    Matrix.projVandermonde_apply] using h
@[simp]
theorem symmetricPowerRepresentationMatrix_one (n : ℕ) :
    symmetricPowerRepresentationMatrix n (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have htransform : symmetricPowerTransformedEvaluationMatrix n 1 =
      symmetricPowerEvaluationMatrix n := by
    ext i j
    simp [symmetricPowerTransformedEvaluationMatrix, symmetricPowerEvaluationMatrix,
      symmetricPowerTransformedCoordinates, Matrix.projVandermonde_apply]
  rw [symmetricPowerRepresentationMatrix, htransform,
    Matrix.nonsing_inv_mul _ (symmetricPowerEvaluationMatrix_isUnit n)]
/-- The determinant of the canonical degree-`n` symmetric-power action. -/
theorem symmetricPowerRepresentationMatrix_det (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (symmetricPowerRepresentationMatrix n A).det = A.det ^ (n * (n + 1) / 2) := by
  rw [symmetricPowerRepresentationMatrix, Matrix.det_mul, Matrix.det_nonsing_inv,
    symmetricPowerTransformedEvaluationMatrix_det, Ring.inverse_eq_inv]
  field_simp [symmetricPowerEvaluationMatrix_det_ne_zero]
end
end ModularForm
