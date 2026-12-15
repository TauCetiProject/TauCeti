/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BinaryTensorCyclicity.CyclicRows
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Canonical binary tensor operator, continuation, and cusp data

Roadmap: TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md, PR 5007.
Accepted PR files packet SHA-256: a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6.
This file constructs the canonical monic operator from the cyclic rows, proves the exact
solution-basis and tensor-continuation criteria, and derives the Euler and cusp data.
-/

public noncomputable section
open Matrix UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.BinaryTensorCyclicity

variable {R : Type*}

/-- The pointwise canonical coefficient row `-C₄ C⁻¹` on the cyclic locus. -/
def canonicalSerreCoefficientRow
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) : Fin 4 → ℂ :=
  -((fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
    (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹)

/-- The canonical row with every derivative obtained from the original four coefficients. -/
def actualCanonicalSerreCoefficientRow (a₁ a₀ b₁ b₀ : ℍ → ℂ) : ℍ → Fin 4 → ℂ :=
  canonicalSerreCoefficientRow a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)

/-- Pointwise, the canonical Serre row satisfies its defining cyclic-matrix equation. -/
theorem canonicalSerreCoefficientRow_vecMul_cyclicMatrix
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0) :
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ᵥ*
        cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
          (da₁ z) (da₀ z) (db₁ z) (db₀ z) =
      -(fun j ↦ cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) := by
  change (-((fun j ↦ cyclicRowFour thirdCyclicRowDerivative
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
      (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
        (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹)) ᵥ* _ = _
  rw [neg_vecMul, vecMul_vecMul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one]

/-- The pointwise cyclic-matrix equation uniquely characterizes the canonical Serre row. -/
theorem eq_canonicalSerreCoefficientRow_of_vecMul_eq
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0)
    (c : Fin 4 → ℂ)
    (hc : c ᵥ* cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
        (da₁ z) (da₀ z) (db₁ z) (db₀ z) =
      -(fun j ↦ cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z)) :
    c = canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z := by
  apply_fun (· ᵥ* (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
    (da₁ z) (da₀ z) (db₁ z) (db₀ z))⁻¹) at hc
  rw [vecMul_vecMul, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one,
    neg_vecMul] at hc
  simpa only [canonicalSerreCoefficientRow] using hc

/-- Each actual canonical coefficient has the required slash weight `2(4-j)`, derived from the
original weight-two/four coefficient hypotheses and native Serre covariance. -/
theorem actualCanonicalSerreCoefficientRow_slash_invariant
    (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hδ : ∀ z, serreCyclicityDelta a₁ a₀ b₁ b₀ z ≠ 0)
    (γ : SL(2, ℤ))
    (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀)
    (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (j : Fin 4) :
    (fun z ↦ actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z j)
        ∣[canonicalCoefficientIntWeight j] γ =
      fun z ↦ actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z j := by
  ext z
  rw [ModularForm.slash_action_eq'_iff]
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let q : Fin 4 → ℂ := actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀ z
  let c : Fin 4 → ℂ := fun m ↦ denom γ z ^ canonicalCoefficientIntWeight m * q m
  have hC := actualCyclicMatrix_apply_smul a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
    ha₁γ ha₀γ hb₁γ hb₀γ z
  have hR : (fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m (γ • z)) =
      fun m ↦ denom γ z ^ fourthCyclicCoefficientIntWeight m *
        actualFourthCyclicRow a₁ a₀ b₁ b₀ m z := by
    funext m
    have hm := actualFourthCyclicRow_slash_invariant a₁ a₀ b₁ b₀
      ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ m
    exact (ModularForm.slash_action_eq'_iff
      (fourthCyclicCoefficientIntWeight m)
      (actualFourthCyclicRow a₁ a₀ b₁ b₀ m) γ z).mp (congrFun hm z)
  have hq := canonicalSerreCoefficientRow_vecMul_cyclicMatrix
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z (by simpa [da₁, db₁, serreCyclicityDelta] using hδ z)
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  have hscale (q' : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
      (fun i ↦ denom γ z ^ canonicalCoefficientIntWeight i * q' i) ᵥ*
          (fun i m ↦ denom γ z ^ (cyclicRowIntWeight i - tensorCoordinateIntWeight m) * M i m) =
        fun m ↦ denom γ z ^ fourthCyclicCoefficientIntWeight m * (q' ᵥ* M) m := by
    ext m
    fin_cases m <;>
      simp [canonicalCoefficientIntWeight, cyclicRowIntWeight, tensorCoordinateIntWeight,
        fourthCyclicCoefficientIntWeight, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hd]
  have hscaled := hscale q (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
    (da₁ z) (da₀ z) (db₁ z) (db₀ z))
  have hc : c ᵥ* cyclicMatrix (a₁ (γ • z)) (a₀ (γ • z))
        (b₁ (γ • z)) (b₀ (γ • z)) (da₁ (γ • z)) (da₀ (γ • z))
        (db₁ (γ • z)) (db₀ (γ • z)) =
      -(fun m ↦ actualFourthCyclicRow a₁ a₀ b₁ b₀ m (γ • z)) := by
    rw [hC]
    change (fun i ↦ denom γ z ^ canonicalCoefficientIntWeight i * q i) ᵥ*
        (fun i m ↦ denom γ z ^ (cyclicRowIntWeight i - tensorCoordinateIntWeight m) *
          cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z) i m) = _
    rw [hscaled]
    change (fun m ↦ denom γ z ^ fourthCyclicCoefficientIntWeight m *
      (canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ᵥ*
        cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
          (da₁ z) (da₀ z) (db₁ z) (db₀ z)) m) = _
    rw [hq, hR]
    ext m
    change denom γ z ^ fourthCyclicCoefficientIntWeight m *
      (-actualFourthCyclicRow a₁ a₀ b₁ b₀ m z) =
        -(denom γ z ^ fourthCyclicCoefficientIntWeight m *
          actualFourthCyclicRow a₁ a₀ b₁ b₀ m z)
    ring
  have heq := eq_canonicalSerreCoefficientRow_of_vecMul_eq
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (γ • z)
    (by simpa [da₁, db₁, serreCyclicityDelta] using hδ (γ • z)) c (by
      simpa [actualFourthCyclicRow, da₁, da₀, db₁, db₀] using hc)
  change canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (γ • z) j =
    denom γ z ^ canonicalCoefficientIntWeight j *
      canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j
  exact congrFun heq.symm j

/-- The adjugate numerator of the canonical coefficient row.  This is a differential polynomial;
the only denominator in the canonical row is the cyclicity obstruction. -/
@[expose] def canonicalSerreCoefficientNumerator
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) : Fin 4 → ℂ :=
  -((fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z) ᵥ*
    (cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z)).adjugate)

/-- Each canonical coefficient is its differential-polynomial adjugate numerator divided by
the single obstruction `δ`. -/
theorem canonicalSerreCoefficientRow_apply_eq_div
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (z : ℍ) (j : Fin 4) :
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j =
      canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j /
        cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) := by
  simp only [canonicalSerreCoefficientRow, canonicalSerreCoefficientNumerator, Matrix.inv_def,
    det_cyclicMatrix, Ring.inverse_eq_inv, div_eq_mul_inv]
  rw [vecMul_smul]
  simp [mul_comm]

/-- The adjugate numerator is holomorphic when its coefficient entries are holomorphic.  This
is the polynomial part of the canonical row, before division by `δ`. -/
theorem canonicalSerreCoefficientNumerator_mdifferentiable
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hda₁ : MDiff da₁) (hda₀ : MDiff da₀) (hdb₁ : MDiff db₁) (hdb₀ : MDiff db₀) (j : Fin 4) :
    MDiff (fun z ↦
      canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z j) := by
  classical
  let r : ℍ → Fin 4 → ℂ := fun z i ↦
    cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i z
  let A : ℍ → Matrix (Fin 4) (Fin 4) ℂ := fun z ↦
    cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
      (da₁ z) (da₀ z) (db₁ z) (db₀ z)
  have hthree_fun (i : Fin 4) :
      (fun z ↦ cyclicRowThree (a₁ z) (a₀ z) (b₁ z) (b₀ z)
        (da₁ z) (da₀ z) (db₁ z) (db₀ z) i) =
        cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i := by
    funext z
    fin_cases i <;> rfl
  have h3a₀ : MDiff (3 * a₀) := by
    convert ha₀.const_smul (3 : ℂ) using 1
  have h3b₀ : MDiff (3 * b₀) := by
    convert hb₀.const_smul (3 : ℂ) using 1
  have h3sum : MDiff (3 * (a₁ + b₁)) := by
    convert (ha₁.add hb₁).const_smul (3 : ℂ) using 1
  have hthree (i : Fin 4) : MDiff (fun z ↦
      cyclicRowThree (a₁ z) (a₀ z) (b₁ z) (b₀ z)
        (da₁ z) (da₀ z) (db₁ z) (db₀ z) i) := by
    rw [hthree_fun]
    fin_cases i
    · simpa [cyclicRowThree] using
        (((hda₀.neg.sub hdb₀).add (ha₁.mul ha₀)).add (hb₁.mul hb₀))
    · simpa [cyclicRowThree, pow_two] using
        (((ha₁.mul ha₁).sub ha₀).sub h3b₀).sub hda₁
    · simpa [cyclicRowThree, pow_two] using
        (((hb₁.mul hb₁).sub h3a₀).sub hb₀).sub hdb₁
    · simpa [cyclicRowThree] using h3sum.neg
  have hthreeF (i : Fin 4) :
      MDiff (cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i) := by
    rw [← hthree_fun]
    exact hthree i
  have hdr (i : Fin 4) : MDiff (thirdCyclicRowDerivative i
      (cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i)) :=
    Derivative.serreDerivative_mdifferentiable _ (hthreeF i)
  have hr (i : Fin 4) : MDiff (fun z ↦ r z i) := by
    change MDiff (cyclicRowFour thirdCyclicRowDerivative
      a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i)
    fin_cases i
    · change MDiff (cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 0)
      rw [congrFun (cyclicRowFour_eq thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀) 0]
      exact ((hdr 0).sub (ha₀.mul (hthreeF 1))).sub (hb₀.mul (hthreeF 2))
    · change MDiff (cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 1)
      rw [congrFun (cyclicRowFour_eq thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀) 1]
      exact (((hdr 1).add (hthreeF 0)).sub (ha₁.mul (hthreeF 1))).sub
        (hb₀.mul (hthreeF 3))
    · change MDiff (cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 2)
      rw [congrFun (cyclicRowFour_eq thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀) 2]
      exact (((hdr 2).add (hthreeF 0)).sub (hb₁.mul (hthreeF 2))).sub
        (ha₀.mul (hthreeF 3))
    · change MDiff (cyclicRowFour thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 3)
      rw [congrFun (cyclicRowFour_eq thirdCyclicRowDerivative
        a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀) 3]
      exact (((hdr 3).add (hthreeF 1)).add (hthreeF 2)).sub
        ((ha₁.add hb₁).mul (hthreeF 3))
  have hA_fun (i k : Fin 4) : (fun z ↦ A z i k) =
      cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i k := by
    funext z
    fin_cases i <;> fin_cases k <;> rfl
  have hArow3 : cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 3 =
      cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ := by
    ext k
    fin_cases k <;> rfl
  have hA (i k : Fin 4) : MDiff (fun z ↦ A z i k) := by
    rw [hA_fun]
    fin_cases i
    · fin_cases k <;> exact mdifferentiable_const
    · fin_cases k <;> exact mdifferentiable_const
    · fin_cases k
      · exact (ha₀.add hb₀).neg
      · exact ha₁.neg
      · exact hb₁.neg
      · exact mdifferentiable_const
    · change MDiff (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 3 k)
      rw [hArow3]
      exact hthreeF k
  have hdet (B : ℍ → Matrix (Fin 4) (Fin 4) ℂ)
      (hB : ∀ i k, MDiff (fun z ↦ B z i k)) : MDiff (fun z ↦ (B z).det) := by
    rw [show (fun z ↦ (B z).det) =
        ∑ σ : Equiv.Perm (Fin 4), fun z ↦ Equiv.Perm.sign σ * ∏ i, B z (σ i) i by
      funext z
      rw [Matrix.det_apply']
      simp only [Finset.sum_apply]]
    apply MDifferentiable.sum
    intro σ _
    exact mdifferentiable_const.mul
      (MDifferentiable.prod (t := Finset.univ) (fun i _ ↦ hB (σ i) i))
  have hadj (i k : Fin 4) : MDiff (fun z ↦ (A z).adjugate i k) := by
    rw [show (fun z ↦ (A z).adjugate i k) =
        fun z ↦ ((A z).updateRow k (Pi.single i 1)).det by
      funext z
      rw [Matrix.adjugate_apply]]
    apply hdet
    intro p q
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact mdifferentiable_const
    · exact hA p q
  have hsum : MDiff (fun z ↦ -∑ i, r z i * (A z).adjugate i j) :=
    (MDifferentiable.sum (t := Finset.univ)
      (fun i _ ↦ (hr i).mul (hadj i j))).neg
  simpa [canonicalSerreCoefficientNumerator, Matrix.vecMul, dotProduct, r, A] using hsum

/-- Numerator analyticity is derived from the four original holomorphic coefficients and their
actual weight-correct Serre derivatives; it is not an additional regularity hypothesis. -/
theorem canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U : Set ℂ) (j : Fin 4)
    (hU : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    AnalyticOnNhd ℂ (fun z ↦ canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
      (UpperHalfPlane.ofComplex z) j) U := by
  have hnum := canonicalSerreCoefficientNumerator_mdifferentiable a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
    ha₁ ha₀ hb₁ hb₀
    (Derivative.serreDerivative_mdifferentiable 2 ha₁)
    (Derivative.serreDerivative_mdifferentiable 4 ha₀)
    (Derivative.serreDerivative_mdifferentiable 2 hb₁)
    (Derivative.serreDerivative_mdifferentiable 4 hb₀) j
  exact ((UpperHalfPlane.mdifferentiable_iff.mp hnum).mono hUH).analyticOnNhd hU

/-- In any supplied complex chart, the canonical coefficients are analytic on the locus where
the analytic obstruction `δ` is nonzero. -/
theorem canonicalSerreCoefficientRow_analyticOnNhd_chart
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (phi : ℂ → ℍ)
    (U : Set ℂ) (j : Fin 4)
    (hnum : AnalyticOnNhd ℂ
      (fun z ↦ canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U)
    (hdelta : AnalyticOnNhd ℂ
      (fun z ↦ cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z))
        (da₁ (phi z)) (db₁ (phi z))) U)
    (hne : ∀ z ∈ U,
      cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z))
        (da₁ (phi z)) (db₁ (phi z)) ≠ 0) :
    AnalyticOnNhd ℂ
      (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U := by
  have heq :
      (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) =
        fun z ↦ canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j /
          cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z))
            (da₁ (phi z)) (db₁ (phi z)) := by
    funext z
    exact canonicalSerreCoefficientRow_apply_eq_div a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j
  rw [heq]
  exact hnum.div hdelta hne

/-- On the regular locus, analyticity of every canonical coefficient follows solely from the
original coefficient holomorphy and nonvanishing of the derived obstruction. -/
theorem canonicalSerreCoefficientRow_analyticOnNhd_chart_of_coefficients
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U : Set ℂ) (j : Fin 4)
    (hU : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hne : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀ (UpperHalfPlane.ofComplex z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
      (UpperHalfPlane.ofComplex z) j) U := by
  apply canonicalSerreCoefficientRow_analyticOnNhd_chart
  · exact canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
      a₁ a₀ b₁ b₀ U j hU hUH ha₁ ha₀ hb₁ hb₀
  · change AnalyticOnNhd ℂ (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U
    exact serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ U hU hUH ha₁ ha₀ hb₁ hb₀
  · exact hne

/-- Across zeros of `δ`, the same analytic numerator/denominator presentation is meromorphic;
no assertion about the orders or classification of the resulting poles is made. -/
theorem canonicalSerreCoefficientRow_meromorphicOn_chart
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ) (phi : ℂ → ℍ)
    (U : Set ℂ) (j : Fin 4)
    (hnum : AnalyticOnNhd ℂ
      (fun z ↦ canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U)
    (hdelta : AnalyticOnNhd ℂ
      (fun z ↦ cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z))
        (da₁ (phi z)) (db₁ (phi z))) U) :
    MeromorphicOn
      (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) U := by
  have heq :
      (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j) =
        fun z ↦ canonicalSerreCoefficientNumerator a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j /
          cyclicityDelta (a₁ (phi z)) (a₀ (phi z)) (b₁ (phi z)) (b₀ (phi z))
            (da₁ (phi z)) (db₁ (phi z)) := by
    funext z
    exact canonicalSerreCoefficientRow_apply_eq_div a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (phi z) j
  rw [heq]
  exact hnum.meromorphicOn.div hdelta.meromorphicOn

/-- Across the zero set of the derived obstruction, meromorphicity likewise follows from the
four original holomorphic coefficients, with no pole-order classification asserted. -/
theorem canonicalSerreCoefficientRow_meromorphicOn_chart_of_coefficients
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U : Set ℂ) (j : Fin 4)
    (hU : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    MeromorphicOn (fun z ↦ canonicalSerreCoefficientRow a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)
      (UpperHalfPlane.ofComplex z) j) U := by
  apply canonicalSerreCoefficientRow_meromorphicOn_chart
  · exact canonicalSerreCoefficientNumerator_analyticOnNhd_chart_of_coefficients
      a₁ a₀ b₁ b₀ U j hU hUH ha₁ ha₀ hb₁ hb₀
  · change AnalyticOnNhd ℂ (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U
    exact serreCyclicityDelta_analyticOnNhd_chart a₁ a₀ b₁ b₀ U hU hUH ha₁ ha₀ hb₁ hb₀

/-- The canonical monic fourth-order Serre operator on the cyclic locus. -/
def canonicalSerreOperator (k l : ℂ)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ productSerreDerivativeFour k l y 1 z +
    canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ
      (fun j ↦ productSerreDerivativeVector k l y 1 j z)

/-- Applying the canonical operator to a function agrees with its displayed monic formula. -/
theorem canonicalSerreOperator_apply (k l : ℂ)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) (z : ℍ) :
    canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y z =
      productSerreDerivativeFour k l y 1 z +
        canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ
          (fun j ↦ productSerreDerivativeVector k l y 1 j z) := by
  simp [canonicalSerreOperator]

/-- On the nonvanishing locus of `δ`, the canonical monic fourth-order relation annihilates every
product of solutions of the two original second-order equations. -/
theorem canonicalSerreRelation_product (k l : ℂ)
    (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀)
    (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0) :
    productSerreDerivativeFour k l f g z +
      canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z ⬝ᵥ
        (fun j ↦ productSerreDerivativeVector k l f g j z) = 0 := by
  have hda₁m : MDiff da₁ := by
    rw [← hda₁]
    exact Derivative.serreDerivative_mdifferentiable 2 ha₁
  have hda₀m : MDiff da₀ := by
    rw [← hda₀]
    exact Derivative.serreDerivative_mdifferentiable 4 ha₀
  have hdb₁m : MDiff db₁ := by
    rw [← hdb₁]
    exact Derivative.serreDerivative_mdifferentiable 2 hb₁
  have hdb₀m : MDiff db₀ := by
    rw [← hdb₀]
    exact Derivative.serreDerivative_mdifferentiable 4 hb₀
  let C := cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z)
  let r : Fin 4 → ℂ :=
    fun j ↦ cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ j z
  let u : Fin 4 → ℂ := fun j ↦ serreTensorJet k l f g j z
  let p : Fin 4 → ℂ := fun j ↦ productSerreDerivativeVector k l f g j z
  let q := canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ z
  have hC : C.det ≠ 0 := by
    simpa [C, det_cyclicMatrix] using hδ
  have hq : q ᵥ* C = -r := by
    change (-(r ᵥ* C⁻¹)) ᵥ* C = -r
    rw [neg_vecMul, vecMul_vecMul,
      nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC), vecMul_one]
  have hCeval :
      (fun i j ↦ cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ i j z) = C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree]
  have hp : C *ᵥ u = p := by
    have h := cyclicMatrix_mulVec_serreTensorJet k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
      hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀
    ext j
    have hj := congrFun h j
    rw [← hCeval]
    simpa [u, p, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
      congrFun hj z
  have hr : r ⬝ᵥ u = productSerreDerivativeFour k l f g z := by
    exact congrFun (cyclicRowFour_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ hf hg ha₁ ha₀ hb₁ hb₀ hda₁m hda₀m hdb₁m hdb₀m hff hgg
      hda₁ hda₀ hdb₁ hdb₀) z
  change productSerreDerivativeFour k l f g z + q ⬝ᵥ p = 0
  rw [← hr, ← hp, dotProduct_mulVec, hq]
  simp

/-- The named canonical operator annihilates every product of actual solutions on the cyclic
locus. -/
theorem canonicalSerreOperator_product (k l : ℂ)
    (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀)
    (z : ℍ)
    (hδ : cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0) :
    canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (f * g) z = 0 := by
  simpa [canonicalSerreOperator, productSerreDerivativeVector, productSerreDerivativeTwo,
    productSerreDerivativeThree, productSerreDerivativeFour] using
    canonicalSerreRelation_product k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ hf hg ha₁ ha₀
      hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ z hδ
/-- The changing-weight four-jet attached to a scalar function of initial weight `K`. -/
def canonicalSerreJet (K : ℂ) (y : ℍ → ℂ) (z : ℍ) : Fin 4 → ℂ :=
  ![y z, Derivative.serreDerivative K y z,
    Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y) z,
    Derivative.serreDerivative (K + 4)
      (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)) z]
/-- The ordinary first-order companion matrix of the canonical Serre equation.  Its diagonal
terms convert the changing-weight Serre derivatives back to ordinary derivatives. -/
def canonicalSerreCompanionMatrix (K E : ℂ) (c : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![K * 12⁻¹ * E, 1, 0, 0;
     0, (K + 2) * 12⁻¹ * E, 1, 0;
     0, 0, (K + 4) * 12⁻¹ * E, 1;
     -c 0, -c 1, -c 2, (K + 6) * 12⁻¹ * E - c 3]
/-- The continuous linear identification sending a matrix to its operator on column vectors. -/
def matrixToContinuousLinearMap :
    Matrix (Fin 4) (Fin 4) ℂ →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) ≃ₗ[ℂ]
        ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ))).toLinearMap.comp
      Matrix.toLin'.toLinearMap)
/-- The canonical first-order system in the complex coordinate on the upper half-plane. -/
def canonicalSerreCompanionSystem (K : ℂ) (c : ℂ → Fin 4 → ℂ) :
    ℂ → (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  fun z ↦ (2 * Real.pi * Complex.I) • matrixToContinuousLinearMap
    (canonicalSerreCompanionMatrix K
      (EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)) (c z))
/-- Component form of the companion system, keeping the Serre jet coordinates opaque. -/
theorem canonicalSerreCompanionSystem_apply (K : ℂ) (c : ℂ → Fin 4 → ℂ)
    (z : ℂ) (q : Fin 4 → ℂ) :
    canonicalSerreCompanionSystem K c z q = (2 * Real.pi * Complex.I) •
      ![q 1 + K * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 0,
        q 2 + (K + 2) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 1,
        q 3 + (K + 4) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 2,
        -(c z ⬝ᵥ q) +
          (K + 6) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) * q 3] := by
  ext i
  fin_cases i <;>
    simp [canonicalSerreCompanionSystem, matrixToContinuousLinearMap,
      canonicalSerreCompanionMatrix,
      dotProduct, Fin.sum_univ_four] <;> ring
/-- Analyticity of the actual companion system follows from the original coefficient
holomorphy and regular-locus condition. -/
theorem canonicalSerreCompanionSystem_analyticAt_of_coefficients (K : ℂ)
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) (U : Set ℂ) (z₀ : ℂ)
    (hU : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet) (hz₀ : z₀ ∈ U)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hne : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀
      (UpperHalfPlane.ofComplex z) ≠ 0) :
    AnalyticAt ℂ (canonicalSerreCompanionSystem K (fun z ↦
      actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
        (UpperHalfPlane.ofComplex z))) z₀ := by
  have hEOn : AnalyticOnNhd ℂ
      (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).mono hUH)
      |>.analyticOnNhd hU
  have hcOn (j : Fin 4) : AnalyticOnNhd ℂ (fun z ↦
      actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
        (UpperHalfPlane.ofComplex z) j) U :=
    canonicalSerreCoefficientRow_analyticOnNhd_chart_of_coefficients
      a₁ a₀ b₁ b₀ U j hU hUH ha₁ ha₀ hb₁ hb₀ hne
  have hM : AnalyticOnNhd ℂ (fun z i j ↦ canonicalSerreCompanionMatrix K
      (EisensteinSeries.E2 (UpperHalfPlane.ofComplex z))
      (actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
        (UpperHalfPlane.ofComplex z)) i j) U := by
    intro z hz
    have hE := hEOn z hz
    have hc (j : Fin 4) := hcOn j z hz
    rw [analyticAt_pi_iff]
    intro i
    rw [analyticAt_pi_iff]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [canonicalSerreCompanionMatrix, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_succ'] <;> fun_prop
  have hL := matrixToContinuousLinearMap.comp_analyticOnNhd hM
  have hscaled : AnalyticOnNhd ℂ (fun z ↦
      (2 * Real.pi * Complex.I) • matrixToContinuousLinearMap
        (canonicalSerreCompanionMatrix K
          (EisensteinSeries.E2 (UpperHalfPlane.ofComplex z))
          (actualCanonicalSerreCoefficientRow a₁ a₀ b₁ b₀
            (UpperHalfPlane.ofComplex z)))) U := by
    intro z hz
    exact (analyticAt_const : AnalyticAt ℂ
      (fun _ : ℂ ↦ (2 * Real.pi * Complex.I : ℂ)) z).smul (hL z hz)
  exact hscaled z₀ hz₀
/-- Ordinary differentiation of a holomorphic upper-half-plane function is its Serre derivative
plus the weight correction. -/
theorem hasDerivAt_comp_ofComplex_serreDerivative (K : ℂ) (y : ℍ → ℂ) (hy : MDiff y)
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt (y ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        (Derivative.serreDerivative K y (UpperHalfPlane.ofComplex z) +
          K * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
            y (UpperHalfPlane.ofComplex z))) z := by
  have hdiff : DifferentiableAt ℂ (y ∘ UpperHalfPlane.ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp hy).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hdiff.hasDerivAt using 1
  simp only [Derivative.serreDerivative_apply, Derivative.normalizedDerivOfComplex]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have htwoPiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [htwoPiI]
  ring
/-- A scalar solution of the actual canonical operator gives a solution of its named companion
system; no independent first-order equation is assumed. -/
theorem canonicalSerreJet_hasDerivAt_companion (K : ℂ)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) (hy : MDiff y)
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet)
    (hop : canonicalSerreOperator K 0 a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y
      (UpperHalfPlane.ofComplex z) = 0) :
    HasDerivAt (fun w ↦ canonicalSerreJet K y (UpperHalfPlane.ofComplex w))
      (canonicalSerreCompanionSystem K (fun w ↦
        canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
          (UpperHalfPlane.ofComplex w)) z
        (canonicalSerreJet K y (UpperHalfPlane.ofComplex z))) z := by
  have hy₁ := Derivative.serreDerivative_mdifferentiable K hy
  have hy₂ := Derivative.serreDerivative_mdifferentiable (K + 2) hy₁
  have hy₃ := Derivative.serreDerivative_mdifferentiable (K + 4) hy₂
  have hfour : Derivative.serreDerivative (K + 6)
      (Derivative.serreDerivative (K + 4)
        (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)))
        (UpperHalfPlane.ofComplex z) =
      -(canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
        (UpperHalfPlane.ofComplex z) ⬝ᵥ canonicalSerreJet K y (UpperHalfPlane.ofComplex z)) := by
    have h := eq_neg_of_add_eq_zero_left hop
    have hjet : (fun j ↦ productSerreDerivativeVector K 0 y 1 j
        (UpperHalfPlane.ofComplex z)) = canonicalSerreJet K y (UpperHalfPlane.ofComplex z) := by
      ext j
      fin_cases j <;>
        simp [canonicalSerreJet, productSerreDerivativeVector, productSerreDerivativeTwo,
          productSerreDerivativeThree]
    rw [hjet] at h
    simpa [canonicalSerreOperator, productSerreDerivativeTwo, productSerreDerivativeThree,
      productSerreDerivativeFour] using h
  rw [canonicalSerreCompanionSystem_apply]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h := hasDerivAt_comp_ofComplex_serreDerivative K y hy z hz
    change HasDerivAt (y ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        (Derivative.serreDerivative K y (UpperHalfPlane.ofComplex z) +
          K * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
            y (UpperHalfPlane.ofComplex z))) z
    exact h
  · have h := hasDerivAt_comp_ofComplex_serreDerivative (K + 2)
      (Derivative.serreDerivative K y) hy₁ z hz
    change HasDerivAt (Derivative.serreDerivative K y ∘ UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)
            (UpperHalfPlane.ofComplex z) +
          (K + 2) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
            Derivative.serreDerivative K y (UpperHalfPlane.ofComplex z))) z
    exact h
  · have h := hasDerivAt_comp_ofComplex_serreDerivative (K + 4)
      (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)) hy₂ z hz
    change HasDerivAt
      (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y) ∘
        UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        (Derivative.serreDerivative (K + 4)
            (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y))
            (UpperHalfPlane.ofComplex z) +
          (K + 4) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
            Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)
              (UpperHalfPlane.ofComplex z))) z
    exact h
  · have h := hasDerivAt_comp_ofComplex_serreDerivative (K + 6)
        (Derivative.serreDerivative (K + 4)
          (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y))) hy₃ z hz
    rw [hfour] at h
    change HasDerivAt
      (Derivative.serreDerivative (K + 4)
        (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y)) ∘
          UpperHalfPlane.ofComplex)
      ((2 * Real.pi * Complex.I) *
        (-(canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
            (UpperHalfPlane.ofComplex z) ⬝ᵥ canonicalSerreJet K y
              (UpperHalfPlane.ofComplex z)) +
          (K + 6) * 12⁻¹ * EisensteinSeries.E2 (UpperHalfPlane.ofComplex z) *
            Derivative.serreDerivative (K + 4)
              (Derivative.serreDerivative (K + 2) (Derivative.serreDerivative K y))
              (UpperHalfPlane.ofComplex z))) z
    exact h
/-- The same bridge with the operator written using its two original input weights. -/
theorem canonicalSerreJet_hasDerivAt_companion_weights (k l : ℂ)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y : ℍ → ℂ) (hy : MDiff y)
    (z : ℂ) (hz : z ∈ upperHalfPlaneSet)
    (hop : canonicalSerreOperator k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y
      (UpperHalfPlane.ofComplex z) = 0) :
    HasDerivAt (fun w ↦ canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex w))
      (canonicalSerreCompanionSystem (k + l) (fun w ↦
        canonicalSerreCoefficientRow a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
          (UpperHalfPlane.ofComplex w)) z
        (canonicalSerreJet (k + l) y (UpperHalfPlane.ofComplex z))) z := by
  have hjet : (fun j ↦ productSerreDerivativeVector k l y 1 j
      (UpperHalfPlane.ofComplex z)) = (fun j ↦
        productSerreDerivativeVector (k + l) 0 y 1 j (UpperHalfPlane.ofComplex z)) := by
    ext j
    fin_cases j <;>
      simp [productSerreDerivativeVector, productSerreDerivativeTwo,
        productSerreDerivativeThree, add_assoc]
  apply canonicalSerreJet_hasDerivAt_companion (k + l)
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ y hy z hz
  simp only [canonicalSerreOperator] at hop ⊢
  rw [← hjet]
  simpa [productSerreDerivativeTwo, productSerreDerivativeThree,
    productSerreDerivativeFour, add_assoc] using hop
/-- Tensor products of two ordered two-dimensional jet frames, with columns ordered
`(0,0),(1,0),(0,1),(1,1)`, matching the displayed tensor-jet coordinate order. -/
def tensorJetFrame [CommRing R] (F G : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![F 0 0 * G 0 0, F 0 1 * G 0 0, F 0 0 * G 0 1, F 0 1 * G 0 1;
     F 1 0 * G 0 0, F 1 1 * G 0 0, F 1 0 * G 0 1, F 1 1 * G 0 1;
     F 0 0 * G 1 0, F 0 1 * G 1 0, F 0 0 * G 1 1, F 0 1 * G 1 1;
     F 1 0 * G 1 0, F 1 1 * G 1 0, F 1 0 * G 1 1, F 1 1 * G 1 1]
/-- Determinant of the tensor-product jet frame in the displayed coordinate convention. -/
theorem det_tensorJetFrame [CommRing R] (F G : Matrix (Fin 2) (Fin 2) R) :
    (tensorJetFrame F G).det = F.det ^ 2 * G.det ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [tensorJetFrame, Matrix.det_fin_three, Matrix.det_fin_two, Fin.sum_univ_four,
    Fin.succAbove]
  ring

/-- Tensor continuation respects composition of the two supplied continuation matrices. -/
theorem tensorJetFrame_mul [CommRing R] (F₁ F₂ G₁ G₂ : Matrix (Fin 2) (Fin 2) R) :
    tensorJetFrame F₁ G₁ * tensorJetFrame F₂ G₂ = tensorJetFrame (F₁ * F₂) (G₁ * G₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorJetFrame, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring

/-- The tensor continuation of two identity matrices is the identity. -/
@[simp]
theorem tensorJetFrame_one [CommRing R] :
    tensorJetFrame (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensorJetFrame]

/-- The continuation representation obtained by tensoring the two supplied rank-two
representations, in the coordinate convention fixed by `tensorJetFrame`. -/
def tensorContinuationRepresentation [CommRing R] :
    (Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) →*
      Matrix (Fin 4) (Fin 4) R where
  toFun p := tensorJetFrame p.1 p.2
  map_one' := tensorJetFrame_one
  map_mul' p q := by
    simpa using (tensorJetFrame_mul p.1 q.1 p.2 q.2).symm

/-- Tensor the two supplied rank-two continuation representations. -/
def tensorContinuationRepresentationOf [CommRing R] {G : Type*} [Monoid G]
    (rhoF rhoG : G →* Matrix (Fin 2) (Fin 2) R) :
    G →* Matrix (Fin 4) (Fin 4) R where
  toFun gamma := tensorJetFrame (rhoF gamma) (rhoG gamma)
  map_one' := by simp
  map_mul' gamma eta := by
    rw [map_mul, map_mul]
    exact (tensorJetFrame_mul (rhoF gamma) (rhoF eta) (rhoG gamma) (rhoG eta)).symm

/-- Right action of a matrix on an ordered frame of scalar functions. -/
def orderedFrameRightAction [CommRing R] {n : ℕ} {X : Type*}
    (f : Fin n → X → R) (A : Matrix (Fin n) (Fin n) R) : Fin n → X → R :=
  fun j x ↦ ∑ i, f i x * A i j

/-- The four ordered products of two ordered pairs of scalar functions. -/
def orderedProductSolutions [Mul R] (f g : Fin 2 → ℍ → R) : Fin 4 → ℍ → R :=
  ![f 0 * g 0, f 1 * g 0, f 0 * g 1, f 1 * g 1]

/-- Left tensor index in the fixed order `(0,0),(1,0),(0,1),(1,1)`. -/
def tensorLeftIndex : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Right tensor index in the fixed order `(0,0),(1,0),(0,1),(1,1)`. -/
def tensorRightIndex : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The actual four product functions transform by the tensor matrix whenever the two supplied
rank-two frames transform on the right.  This is the function-level continuation action, not
merely the abstract matrix monoid homomorphism. -/
theorem orderedProductSolutions_orderedFrameRightAction [CommRing R]
    (f g : Fin 2 → ℍ → R) (A B : Matrix (Fin 2) (Fin 2) R) :
    orderedProductSolutions (orderedFrameRightAction f A) (orderedFrameRightAction g B) =
      orderedFrameRightAction (orderedProductSolutions f g) (tensorJetFrame A B) := by
  funext m z
  fin_cases m <;>
    simp [orderedProductSolutions, orderedFrameRightAction, tensorJetFrame,
      Fin.sum_univ_two, Fin.sum_univ_four] <;>
    ring

/-- Consequently, supplied analytic continuations of the two actual rank-two solution frames act
on their four products through `rhoF ⊗ rhoG` in the fixed tensor-coordinate convention. -/
theorem orderedProductSolutions_continuation [CommRing R] {G : Type*} [Monoid G]
    (f g : Fin 2 → ℍ → R) (continueF continueG : G → Fin 2 → ℍ → R)
    (rhoF rhoG : G →* Matrix (Fin 2) (Fin 2) R)
    (hF : ∀ gamma, continueF gamma = orderedFrameRightAction f (rhoF gamma))
    (hG : ∀ gamma, continueG gamma = orderedFrameRightAction g (rhoG gamma))
    (gamma : G) :
    orderedProductSolutions (continueF gamma) (continueG gamma) =
      orderedFrameRightAction (orderedProductSolutions f g)
        (tensorContinuationRepresentationOf rhoF rhoG gamma) := by
  rw [hF gamma, hG gamma]
  exact orderedProductSolutions_orderedFrameRightAction f g (rhoF gamma) (rhoG gamma)

/-- The actual changing-weight Serre Wronskian of the four ordered products. -/
def orderedProductSerreWronskian (k l : ℂ) (f g : Fin 2 → ℍ → ℂ) (z : ℍ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i m ↦ productSerreDerivativeVector k l (f (tensorLeftIndex m))
    (g (tensorRightIndex m)) i z

/-- Products of two holomorphic local solution pairs are holomorphic. -/
theorem orderedProductSolutions_mdifferentiable
    (f g : Fin 2 → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (hg : ∀ j, MDiff (g j)) :
    ∀ m, MDiff (orderedProductSolutions f g m) := by
  intro m
  fin_cases m
  · exact (hf 0).mul (hg 0)
  · exact (hf 1).mul (hg 0)
  · exact (hf 0).mul (hg 1)
  · exact (hf 1).mul (hg 1)

/-- The actual product Serre Wronskian factors as the cyclic matrix times the tensor product of
the two supplied fundamental jet frames. -/
theorem orderedProductSerreWronskian_eq_mul_tensorJetFrame (k l : ℂ)
    (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i))
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (f i)) =
      -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i)
    (hgg : ∀ i, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) =
      -b₁ * Derivative.serreDerivative l (g i) - b₀ * g i)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀)
    (hF : ∀ z, F z = !![f 0 z, f 1 z;
      Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z])
    (hG : ∀ z, G z = !![g 0 z, g 1 z;
      Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z]) (z : ℍ) :
    orderedProductSerreWronskian k l f g z =
      cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (da₀ z) (db₁ z) (db₀ z) *
        tensorJetFrame (F z) (G z) := by
  ext i m
  have h (m : Fin 4) := congrFun (congrFun
      (cyclicMatrix_mulVec_serreTensorJet k l
        (f (tensorLeftIndex m)) (g (tensorRightIndex m)) a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
        (hf _) (hg _) ha₁ ha₀ hb₁ hb₀ (hff _) (hgg _) hda₁ hda₀ hdb₁ hdb₀) i) z
  fin_cases m
  · have h' := (h 0).symm
    simpa [orderedProductSerreWronskian, tensorLeftIndex, tensorRightIndex, hF z, hG z,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorJetFrame,
      serreTensorJet, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo,
      cyclicRowThree] using h'
  · have h' := (h 1).symm
    simpa [orderedProductSerreWronskian, tensorLeftIndex, tensorRightIndex, hF z, hG z,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorJetFrame,
      serreTensorJet, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo,
      cyclicRowThree] using h'
  · have h' := (h 2).symm
    simpa [orderedProductSerreWronskian, tensorLeftIndex, tensorRightIndex, hF z, hG z,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorJetFrame,
      serreTensorJet, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo,
      cyclicRowThree] using h'
  · have h' := (h 3).symm
    simpa [orderedProductSerreWronskian, tensorLeftIndex, tensorRightIndex, hF z, hG z,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorJetFrame,
      serreTensorJet, cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo,
      cyclicRowThree] using h'

/-- When the two equations coincide, the two mixed columns of the product-derivative matrix
coincide.  Thus the four ordered products cannot form a four-dimensional basis in this actual
degenerate case. -/
theorem cyclicMatrix_self_col_one_eq_col_two [CommRing R]
    (a₁ a₀ da₁ da₀ : R) :
    (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀).col 1 =
      (cyclicMatrix a₁ a₀ a₁ a₀ da₁ da₀ da₁ da₀).col 2 := by
  ext i
  fin_cases i <;>
    simp [cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree]
  ring

/-- The four product functions' Wronskian is the cyclicity determinant times the squares of the
two original Wronskians. -/
theorem det_cyclicMatrix_mul_tensorJetFrame [CommRing R]
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) (F G : Matrix (Fin 2) (Fin 2) R) :
    (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ * tensorJetFrame F G).det =
      cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ * F.det ^ 2 * G.det ^ 2 := by
  rw [Matrix.det_mul, det_cyclicMatrix, det_tensorJetFrame, mul_assoc]

/-- For two independently invertible fundamental frames, nonvanishing of `δ` is exactly linear
independence of the four product columns. -/
theorem productJetColumns_linearIndependent_iff [Field R]
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) (F G : Matrix (Fin 2) (Fin 2) R)
    (hF : F.det ≠ 0) (hG : G.det ≠ 0) :
    LinearIndependent R
        (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ * tensorJetFrame F G).col ↔
      cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0 := by
  rw [Matrix.linearIndependent_col_iff, Matrix.nonsingular_iff_det_ne_zero,
    det_cyclicMatrix_mul_tensorJetFrame]
  simp [hF, hG]

/-- The four actual ordered products form an analytic local solution basis exactly on the cyclic
locus, when the two supplied rank-two jet frames are fundamental. -/
theorem orderedProductSolutions_isAnalyticLocalBasis_iff (k l : ℂ)
    (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i))
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (f i)) =
      -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i)
    (hgg : ∀ i, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) =
      -b₁ * Derivative.serreDerivative l (g i) - b₀ * g i)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀)
    (hF : ∀ z, F z = !![f 0 z, f 1 z;
      Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z])
    (hG : ∀ z, G z = !![g 0 z, g 1 z;
      Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z])
    (z : ℍ) (hFdet : (F z).det ≠ 0) (hGdet : (G z).det ≠ 0) :
    (∀ m, MDiff (orderedProductSolutions f g m)) ∧
        LinearIndependent ℂ (orderedProductSerreWronskian k l f g z).col ↔
      cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z) (da₁ z) (db₁ z) ≠ 0 := by
  rw [orderedProductSerreWronskian_eq_mul_tensorJetFrame k l f g a₁ a₀ b₁ b₀
    da₁ da₀ db₁ db₀ F G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀ hF hG z]
  constructor
  · exact fun h ↦ (productJetColumns_linearIndependent_iff _ _ _ _ _ _ _ _ _ _ hFdet hGdet).mp h.2
  · intro hδ
    exact ⟨orderedProductSolutions_mdifferentiable f g hf hg,
      (productJetColumns_linearIndependent_iff _ _ _ _ _ _ _ _ _ _ hFdet hGdet).mpr hδ⟩

/-- Explicit linear combination of four vector-valued solutions. -/
@[expose] def fourSolutionLinearCombination {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (c : Fin 4 → ℂ) (p : Fin 4 → ℂ → E) : ℂ → E :=
  fun z ↦ c 0 • p 0 z + c 1 • p 1 z + c 2 • p 2 z + c 3 • p 3 z

/-- Native monic-ODE uniqueness upgrades an invertible four-column fundamental frame from
pointwise independence to spanning of the full analytic local solution space.  In applications,
`p` is the four product-jet frame and `A` is the companion system of the canonical operator. -/
theorem exists_eqOn_fourSolutionLinearCombination_of_fundamentalSystem
    (A : ℂ → (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ))
    (U : Set ℂ) (z₀ : ℂ) (p : Fin 4 → ℂ → (Fin 4 → ℂ))
    (y : ℂ → (Fin 4 → ℂ))
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hA : AnalyticAt ℂ A z₀)
    (hp : ∀ i z, z ∈ U → HasDerivAt (p i) (A z (p i z)) z)
    (hy : ∀ z, z ∈ U → HasDerivAt y (A z (y z)) z)
    (hdet : Matrix.det (fun r i ↦ p i z₀ r) ≠ 0) :
    ∃ c, Set.EqOn y (fourSolutionLinearCombination c p) U := by
  let W : Matrix (Fin 4) (Fin 4) ℂ := fun r i ↦ p i z₀ r
  let c : Fin 4 → ℂ := W⁻¹ *ᵥ y z₀
  let v : ℂ → (Fin 4 → ℂ) :=
    c 0 • p 0 + c 1 • p 1 + c 2 • p 2 + c 3 • p 3
  have hW : W.det ≠ 0 := by simpa [W] using hdet
  have hv₀ : v z₀ = y z₀ := by
    have hmul : W * W⁻¹ = 1 :=
      mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW)
    calc
      v z₀ = W *ᵥ c := by
        ext r
        simp [v, W, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, mul_comm]
      _ = (W * W⁻¹) *ᵥ y z₀ := by simp [c, Matrix.mulVec_mulVec]
      _ = y z₀ := by rw [hmul]; simp
  have hv : ∀ z, z ∈ U → HasDerivAt v (A z (v z)) z := by
    intro z hz
    have h₀ := (hp 0 z hz).const_smul (c 0)
    have h₁ := (hp 1 z hz).const_smul (c 1)
    have h₂ := (hp 2 z hz).const_smul (c 2)
    have h₃ := (hp 3 z hz).const_smul (c 3)
    simpa [v, map_add, map_smul] using
      (((h₀.add h₁).add h₂).add h₃)
  have hydiff : DifferentiableOn ℂ y U := fun z hz ↦
    (hy z hz).differentiableAt.differentiableWithinAt
  have hvdiff : DifferentiableOn ℂ v U := fun z hz ↦
    (hv z hz).differentiableAt.differentiableWithinAt
  have hUnhd := hU.mem_nhds hz₀
  refine ⟨c, ?_⟩
  have hEq : Set.EqOn y v U :=
    TauCeti.eqOn_of_hasDerivAt_clm_apply_add (A := A)
      (b := fun _ : ℂ ↦ (0 : Fin 4 → ℂ)) (v₁ := y) (v₂ := v)
      hU hUconn hz₀ hA hydiff hvdiff
      (Filter.eventually_of_mem hUnhd fun z hz ↦ by simpa using hy z hz)
      (Filter.eventually_of_mem hUnhd fun z hz ↦ by simpa using hv z hz) hv₀.symm
  intro z hz
  simpa [v, fourSolutionLinearCombination] using hEq hz
/-- On a connected regular domain, every actual solution of the canonical tensor operator is a
constant linear combination of the four actual products.  The companion equations, analyticity,
and product equations are all derived here from the scalar operator and the two input equations. -/
theorem exists_eqOn_orderedProductLinearCombination_of_canonicalSerreOperator
    (k l : ℂ) (f g : Fin 2 → ℍ → ℂ) (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (F G : ℍ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) (z₀ : ℂ) (y : ℍ → ℂ)
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hUH : U ⊆ upperHalfPlaneSet) (hz₀ : z₀ ∈ U)
    (hf : ∀ i, MDiff (f i)) (hg : ∀ i, MDiff (g i))
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : ∀ i, Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k (f i)) =
      -a₁ * Derivative.serreDerivative k (f i) - a₀ * f i)
    (hgg : ∀ i, Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l (g i)) =
      -b₁ * Derivative.serreDerivative l (g i) - b₀ * g i)
    (hF : ∀ z, F z = !![f 0 z, f 1 z;
      Derivative.serreDerivative k (f 0) z, Derivative.serreDerivative k (f 1) z])
    (hG : ∀ z, G z = !![g 0 z, g 1 z;
      Derivative.serreDerivative l (g 0) z, Derivative.serreDerivative l (g 1) z])
    (hFdet : (F (UpperHalfPlane.ofComplex z₀)).det ≠ 0)
    (hGdet : (G (UpperHalfPlane.ofComplex z₀)).det ≠ 0)
    (hδ : ∀ z ∈ U, serreCyclicityDelta a₁ a₀ b₁ b₀
      (UpperHalfPlane.ofComplex z) ≠ 0)
    (hy : MDiff y)
    (hyop : ∀ z ∈ U, canonicalSerreOperator k l a₁ a₀ b₁ b₀
      (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
      (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀) y
      (UpperHalfPlane.ofComplex z) = 0) :
    ∃ c, Set.EqOn (y ∘ UpperHalfPlane.ofComplex)
      (fourSolutionLinearCombination c (fun m z ↦
        orderedProductSolutions f g m (UpperHalfPlane.ofComplex z))) U := by
  let da₁ := Derivative.serreDerivative 2 a₁
  let da₀ := Derivative.serreDerivative 4 a₀
  let db₁ := Derivative.serreDerivative 2 b₁
  let db₀ := Derivative.serreDerivative 4 b₀
  let K := k + l
  let c : ℂ → Fin 4 → ℂ := fun z ↦ canonicalSerreCoefficientRow
    a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ (UpperHalfPlane.ofComplex z)
  let A := canonicalSerreCompanionSystem K c
  let p : Fin 4 → ℂ → (Fin 4 → ℂ) := fun m z ↦
    canonicalSerreJet K (orderedProductSolutions f g m) (UpperHalfPlane.ofComplex z)
  let Y : ℂ → (Fin 4 → ℂ) := fun z ↦ canonicalSerreJet K y (UpperHalfPlane.ofComplex z)
  have hA : AnalyticAt ℂ A z₀ := by
    simpa [A, c, K, da₁, da₀, db₁, db₀, actualCanonicalSerreCoefficientRow] using
      canonicalSerreCompanionSystem_analyticAt_of_coefficients K a₁ a₀ b₁ b₀ U z₀
        hU hUH hz₀ ha₁ ha₀ hb₁ hb₀ hδ
  have hprod (i j : Fin 2) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun w ↦ canonicalSerreJet K (f i * g j) (UpperHalfPlane.ofComplex w))
        (A z (canonicalSerreJet K (f i * g j) (UpperHalfPlane.ofComplex z))) z := by
    apply canonicalSerreJet_hasDerivAt_companion_weights k l a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
      (f i * g j) ((hf i).mul (hg j)) z (hUH hz)
    apply canonicalSerreOperator_product k l (f i) (g j) a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ (hf i) (hg j) ha₁ ha₀ hb₁ hb₀ (hff i) (hgg j)
      (by rfl) (by rfl) (by rfl) (by rfl) (UpperHalfPlane.ofComplex z)
    simpa [da₁, db₁, serreCyclicityDelta] using hδ z hz
  have hp : ∀ m z, z ∈ U → HasDerivAt (p m) (A z (p m z)) z := by
    intro m z hz
    fin_cases m
    · simpa [p, orderedProductSolutions] using hprod 0 0 z hz
    · simpa [p, orderedProductSolutions] using hprod 1 0 z hz
    · simpa [p, orderedProductSolutions] using hprod 0 1 z hz
    · simpa [p, orderedProductSolutions] using hprod 1 1 z hz
  have hY : ∀ z, z ∈ U → HasDerivAt Y (A z (Y z)) z := by
    intro z hz
    exact canonicalSerreJet_hasDerivAt_companion_weights k l a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ y hy z (hUH hz)
        (by simpa [da₁, da₀, db₁, db₀] using hyop z hz)
  have hdet : Matrix.det (fun r m ↦ p m z₀ r) ≠ 0 := by
    have hW := orderedProductSerreWronskian_eq_mul_tensorJetFrame k l f g a₁ a₀ b₁ b₀
      da₁ da₀ db₁ db₀ F G hf hg ha₁ ha₀ hb₁ hb₀ hff hgg (by rfl) (by rfl)
        (by rfl) (by rfl) hF hG (UpperHalfPlane.ofComplex z₀)
    have hne : (orderedProductSerreWronskian k l f g
        (UpperHalfPlane.ofComplex z₀)).det ≠ 0 := by
      rw [hW, det_cyclicMatrix_mul_tensorJetFrame]
      exact mul_ne_zero (mul_ne_zero (by simpa [da₁, db₁, serreCyclicityDelta] using hδ z₀ hz₀)
        (pow_ne_zero 2 hFdet)) (pow_ne_zero 2 hGdet)
    rw [show (fun r m ↦ p m z₀ r) = orderedProductSerreWronskian k l f g
        (UpperHalfPlane.ofComplex z₀) by
      ext r m
      fin_cases m <;> fin_cases r <;>
        simp [p, K, canonicalSerreJet, orderedProductSerreWronskian, orderedProductSolutions,
          tensorLeftIndex, tensorRightIndex, productSerreDerivativeVector,
          productSerreDerivativeTwo, productSerreDerivativeThree]]
    exact hne
  obtain ⟨q, hq⟩ := exists_eqOn_fourSolutionLinearCombination_of_fundamentalSystem
    A U z₀ p Y hU hUconn hz₀ hA hp hY hdet
  refine ⟨q, fun z hz ↦ ?_⟩
  have hzq := congrFun (hq hz) 0
  simpa [Y, p, canonicalSerreJet, fourSolutionLinearCombination] using hzq
/-- The four tensor indicial exponents in the coordinate order used throughout this file. -/
@[expose] def tensorIndicialSpectrum [Add R] (alpha beta : Fin 2 → R) : Fin 4 → R :=
  ![alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1]

/-- The four entries of the tensor indicial spectrum in tensor-coordinate order. -/
theorem tensorIndicialSpectrum_eq [Add R] (alpha beta : Fin 2 → R) :
    tensorIndicialSpectrum alpha beta =
      ![alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := rfl

/-- The tensor spectrum consists exactly of all pairwise sums, with multiplicity and without a
distinctness assumption. -/
theorem range_tensorIndicialSpectrum [AddCommMonoid R] (alpha beta : Fin 2 → R) :
    Set.range (tensorIndicialSpectrum alpha beta) =
      {alpha i + beta j | (i : Fin 2) (j : Fin 2)} := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    fin_cases m
    · exact ⟨0, 0, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

/-- The tensor indicial spectrum as an indexed multiset.  Unlike `Set.range`, this retains
repeated pairwise sums. -/
@[expose] def tensorIndicialMultiset [Add R] (alpha beta : Fin 2 → R) : Multiset R :=
  [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1]

/-- The indexed multiset contains the four pairwise sums in the tensor-coordinate order, with
no distinctness hypothesis. -/
theorem tensorIndicialMultiset_eq [Add R] (alpha beta : Fin 2 → R) :
    tensorIndicialMultiset alpha beta =
      [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := rfl

/-- The Euler companion matrix of a monic second-order equation. -/
def secondOrderEulerCompanion [CommRing R] (a₁ a₀ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -a₀, -a₁]

/-- Tensoring eigenvectors of the two supplied Euler companion matrices gives an eigenvector of
the actual tensor first-order matrix, with eigenvalue the corresponding pairwise sum. -/
theorem tensorSystemMatrix_mulVec_tensorJetFrame_col [CommRing R]
    (a₁ a₀ b₁ b₀ : R) (alpha beta : Fin 2 → R)
    (F G : Matrix (Fin 2) (Fin 2) R)
    (hF : ∀ i, secondOrderEulerCompanion a₁ a₀ *ᵥ F.col i = alpha i • F.col i)
    (hG : ∀ j, secondOrderEulerCompanion b₁ b₀ *ᵥ G.col j = beta j • G.col j)
    (m : Fin 4) :
    tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m =
      tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m := by
  have hf₀ := congrFun (hF (tensorLeftIndex m)) 0
  have hf₁ := congrFun (hF (tensorLeftIndex m)) 1
  have hg₀ := congrFun (hG (tensorRightIndex m)) 0
  have hg₁ := congrFun (hG (tensorRightIndex m)) 1
  fin_cases m <;> ext i <;> fin_cases i <;>
    dsimp only [secondOrderEulerCompanion, tensorSystemMatrix, tensorJetFrame, tensorLeftIndex,
      tensorRightIndex, tensorIndicialSpectrum, Matrix.of_apply] at hf₀ hf₁ hg₀ hg₁ ⊢
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Matrix.cons_val_succ',
      Fin.zero_eta, Fin.isValue, Function.comp_apply, Pi.smul_apply, col_apply, smul_eq_mul]
      at hf₀ hf₁ hg₀ hg₁ ⊢
  all_goals first
    | (linear_combination G 0 0 * hf₀ + F 0 0 * hg₀)
    | (linear_combination G 0 0 * hf₁ + F 1 0 * hg₀)
    | (linear_combination F 0 0 * hg₁ + G 1 0 * hf₀)
    | (linear_combination G 1 0 * hf₁ + F 1 0 * hg₁)
    | (linear_combination G 0 0 * hf₀ + F 0 1 * hg₀)
    | (linear_combination G 0 0 * hf₁ + F 1 1 * hg₀)
    | (linear_combination F 0 1 * hg₁ + G 1 0 * hf₀)
    | (linear_combination G 1 0 * hf₁ + F 1 1 * hg₁)
    | (linear_combination G 0 1 * hf₀ + F 0 0 * hg₀)
    | (linear_combination G 0 1 * hf₁ + F 1 0 * hg₀)
    | (linear_combination F 0 0 * hg₁ + G 1 1 * hf₀)
    | (linear_combination G 1 1 * hf₁ + F 1 0 * hg₁)
    | (linear_combination G 0 1 * hf₀ + F 0 1 * hg₀)
    | (linear_combination G 0 1 * hf₁ + F 1 1 * hg₀)
    | (linear_combination F 0 1 * hg₁ + G 1 1 * hf₀)
    | (linear_combination G 1 1 * hf₁ + F 1 1 * hg₁)

/-- Invertible supplied Euler eigenframes give a full eigenbasis of the actual tensor matrix.
The accompanying spectrum is a multiset, so coincident pairwise sums are retained. -/
theorem tensorEulerEigenbasis_and_spectrum [Field R]
    (a₁ a₀ b₁ b₀ : R) (alpha beta : Fin 2 → R)
    (F G : Matrix (Fin 2) (Fin 2) R)
    (hF : ∀ i, secondOrderEulerCompanion a₁ a₀ *ᵥ F.col i = alpha i • F.col i)
    (hG : ∀ j, secondOrderEulerCompanion b₁ b₀ *ᵥ G.col j = beta j • G.col j)
    (hFdet : F.det ≠ 0) (hGdet : G.det ≠ 0) :
    (tensorJetFrame F G).Nonsingular ∧
      (∀ m, tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ (tensorJetFrame F G).col m =
        tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m) ∧
      tensorIndicialMultiset alpha beta =
        [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] := by
  refine ⟨Matrix.nonsingular_iff_det_ne_zero.mpr ?_, ?_, tensorIndicialMultiset_eq alpha beta⟩
  · rw [det_tensorJetFrame]
    simp [hFdet, hGdet]
  · exact tensorSystemMatrix_mulVec_tensorJetFrame_col a₁ a₀ b₁ b₀ alpha beta F G hF hG

/-- Cauchy coefficients of two cusp power series. -/
def tensorCuspCoefficient (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), a m * b (n - m)

/-- Two convergent supplied cusp expansions give the actual convergent product expansion. -/
theorem hasSum_tensorCuspCoefficient (a b : ℕ → ℂ) (q : ℂ)
    (ha : Summable (fun n ↦ a n * q ^ n)) (hb : Summable (fun n ↦ b n * q ^ n)) :
    HasSum (fun n ↦ tensorCuspCoefficient a b n * q ^ n)
      ((∑' n, a n * q ^ n) * (∑' n, b n * q ^ n)) := by
  have hp : Summable (fun x : ℕ × ℕ ↦
      (a x.1 * q ^ x.1) * (b x.2 * q ^ x.2)) :=
    summable_mul_of_summable_norm ha.norm hb.norm
  rw [ha.tsum_mul_tsum_eq_tsum_sum_range hb hp]
  have heq : (fun n ↦ tensorCuspCoefficient a b n * q ^ n) =
      (fun n ↦ ∑ m ∈ Finset.range (n + 1),
        (a m * q ^ m) * (b (n - m) * q ^ (n - m))) := by
    funext n
    rw [tensorCuspCoefficient, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hmn : m + (n - m) = n := Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hm)
    have hpow : q ^ m * q ^ (n - m) = q ^ n := by rw [← pow_add, hmn]
    rw [← hpow]
    ring
  rw [heq]
  have hs : Summable (fun n ↦ ∑ m ∈ Finset.range (n + 1),
      (a m * q ^ m) * (b (n - m) * q ^ (n - m))) :=
    summable_sum_mul_range_of_summable_mul
      (f := fun n ↦ a n * q ^ n) (g := fun n ↦ b n * q ^ n) hp
  exact hs.hasSum

/-- At a supplied cusp Euler chart, a nonzero constant term of `δ` gives the cyclic endpoint,
while the two convergent fundamental expansions produce all four convergent tensor expansions
and the pairwise-sum indicial spectrum, with multiplicity retained. -/
theorem cuspTensorSpectrum_and_expansions
    (alpha beta : Fin 2 → ℂ) (a b : Fin 2 → ℕ → ℂ) (q : ℂ)
    (a₁₀ a₀₀ b₁₀ b₀₀ da₁₀ db₁₀ : ℂ)
    (F G : Matrix (Fin 2) (Fin 2) ℂ)
    (hδ₀ : cyclicityDelta a₁₀ a₀₀ b₁₀ b₀₀ da₁₀ db₁₀ ≠ 0)
    (hF : ∀ i, secondOrderEulerCompanion a₁₀ a₀₀ *ᵥ F.col i = alpha i • F.col i)
    (hG : ∀ j, secondOrderEulerCompanion b₁₀ b₀₀ *ᵥ G.col j = beta j • G.col j)
    (hFdet : F.det ≠ 0) (hGdet : G.det ≠ 0)
    (ha : ∀ i, Summable (fun n ↦ a i n * q ^ n))
    (hb : ∀ j, Summable (fun n ↦ b j n * q ^ n)) :
    cyclicityDelta a₁₀ a₀₀ b₁₀ b₀₀ da₁₀ db₁₀ ≠ 0 ∧
      (tensorJetFrame F G).Nonsingular ∧
      (∀ m, tensorSystemMatrix a₁₀ a₀₀ b₁₀ b₀₀ *ᵥ (tensorJetFrame F G).col m =
        tensorIndicialSpectrum alpha beta m • (tensorJetFrame F G).col m) ∧
      tensorIndicialMultiset alpha beta =
        [alpha 0 + beta 0, alpha 1 + beta 0, alpha 0 + beta 1, alpha 1 + beta 1] ∧
      ∀ m, HasSum
        (fun n ↦ tensorCuspCoefficient (a (tensorLeftIndex m))
          (b (tensorRightIndex m)) n * q ^ n)
        ((∑' n, a (tensorLeftIndex m) n * q ^ n) *
          (∑' n, b (tensorRightIndex m) n * q ^ n)) := by
  obtain ⟨hFG, heig, hspec⟩ := tensorEulerEigenbasis_and_spectrum
    a₁₀ a₀₀ b₁₀ b₀₀ alpha beta F G hF hG hFdet hGdet
  refine ⟨hδ₀, hFG, heig, hspec, ?_⟩
  intro m
  exact hasSum_tensorCuspCoefficient _ _ q (ha _) (hb _)

/-- The ordinary equations `D² - 1` and `D² - 4` have nonzero cyclicity obstruction `12`. -/
theorem ordinary_cyclicityDelta : cyclicityDelta (0 : ℤ) (-1) 0 (-4) 0 0 = 12 := by decide

/-- Equal ordinary equations have zero cyclicity obstruction, so the four-dimensional endpoint
does not apply. -/
theorem equalEquation_cyclicityDelta : cyclicityDelta (0 : ℤ) (-1) 0 (-1) 0 0 = 0 := by decide

/-- The zero graded derivative used by constant-coefficient ordinary equations. -/
def zeroRowDerivative [Zero R] : Fin 4 → R → R := fun _ _ ↦ 0

/-- For `D² - 1` and `D² - 4`, the fourth cyclic row is `(41,0,0,20)`. -/
theorem ordinary_cyclicRowFour :
    cyclicRowFour zeroRowDerivative (0 : ℚ) (-1) 0 (-4) 0 0 0 0 = ![41, 0, 0, 20] := by
  ext j
  fin_cases j <;> norm_num [cyclicRowFour_eq, zeroRowDerivative]

/-- The resulting canonical equation is exactly `D⁴ - 10D² + 9`. -/
theorem ordinary_canonicalCoefficientRow :
    canonicalCoefficientRow zeroRowDerivative (0 : ℚ) (-1) 0 (-4) 0 0 0 0 =
    ![9, 0, -10, 0] := by
  symm
  apply eq_canonicalCoefficientRow_of_vecMul_eq zeroRowDerivative (0 : ℚ) (-1) 0 (-4) 0 0 0 0
  · norm_num [cyclicityDelta]
  · ext j
    fin_cases j <;>
      norm_num [cyclicRowFour_eq, zeroRowDerivative, cyclicMatrix, cyclicRowZero, cyclicRowOne,
        cyclicRowTwo, cyclicRowThree, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

end TauCeti.BinaryTensorCyclicity
