/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ParabolicFourierODE.FullDerivativeRecovery

/-!
# Parabolic Fourier coefficients and their matrix differential equation

For a real-analytic, weight-harmonic function with parabolic covariance and nonzero width `w`,
`IsRealAnalytic.modeCoeff_isModeSolution` proves that each coefficient `v` is twice
continuously differentiable at positive height and satisfies the coefficient equation
`v'' + (k/y) v' + ((2 π k/y) B − 4 π² B²) v = 0` at every positive height,
where `B = (n I + A)/w`. For positive width, the Fourier series recovers the function and all
partial derivatives of total order at most two, uniformly on each closed rectangle at positive
height and pointwise at every real horizontal coordinate.
-/

public section

noncomputable section

open Complex Laplacian MeasureTheory Set
open scoped Interval Matrix UpperHalfPlane

namespace TauCeti.ParabolicFourierODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact matrix differential operator forced by the native weight-Laplacian sign convention.
It is intentionally defined on all real `y`; the mode equation is asserted only for `y > 0`. -/
public def modeOperator (k : ℝ) (B : Matrix ι ι ℂ) (v : ℝ → ι → ℂ) (y : ℝ) : ι → ℂ :=
  deriv (deriv v) y +
    ((k / y : ℝ) : ℂ) • deriv v y +
      ((2 * (Real.pi : ℂ) * k / y) • B - (4 * (Real.pi : ℂ) ^ 2) • (B ^ 2)) *ᵥ v y

/-- A coefficient function solves the parabolic matrix mode equation when it is twice
continuously differentiable on the positive heights and the exact operator vanishes at every
positive height. -/
public def IsModeSolution (k : ℝ) (B : Matrix ι ι ℂ) (v : ℝ → ι → ℂ) : Prop :=
  ContDiffOn ℝ 2 v (Ioi 0) ∧ ∀ y, 0 < y → modeOperator k B v y = 0

/-- Defining formula for the parabolic matrix mode operator. -/
theorem modeOperator_apply (k : ℝ) (B : Matrix ι ι ℂ) (v : ℝ → ι → ℂ) (y : ℝ) :
    modeOperator k B v y =
      deriv (deriv v) y +
        ((k / y : ℝ) : ℂ) • deriv v y +
          ((2 * (Real.pi : ℂ) * k / y) • B -
            (4 * (Real.pi : ℂ) ^ 2) • (B ^ 2)) *ᵥ v y :=
  modeOperator.eq_1 k B v y

/-- Characterization of solutions to the parabolic matrix mode equation. -/
theorem isModeSolution_iff {k : ℝ} {B : Matrix ι ι ℂ} {v : ℝ → ι → ℂ} :
    IsModeSolution k B v ↔
      ContDiffOn ℝ 2 v (Ioi 0) ∧ ∀ y, 0 < y → modeOperator k B v y = 0 :=
  Iff.rfl

/-- Every coefficient extracted from an actual real-analytic, weight-harmonic parabolically
covariant function is twice continuously differentiable at positive height and solves the exact
matrix mode equation there. -/
theorem IsRealAnalytic.modeCoeff_isModeSolution {F : ℍ → ι → ℂ}
    (hF : IsRealAnalytic F) {w : ℝ} (hw : w ≠ 0) {A : Matrix ι ι ℂ}
    (hcov : IsParabolicCovariant w A F) {k : ℝ} (hH : IsWeightHarmonic k F)
    (n : ℤ) : IsModeSolution k (modeMatrix w A n)
      (modeCoeff w (modeMatrix w A n) F) := by
  refine ⟨(hF.modeCoeff_contDiffOn w (modeMatrix w A n)).of_le (by simp), fun y hy ↦ ?_⟩
  rw [modeOperator_apply, hF.second_deriv_modeCoeff w (modeMatrix w A n) hy,
    hF.deriv_modeCoeff w (modeMatrix w A n) hy]
  let B := modeMatrix w A n
  let M : Matrix ι ι ℂ :=
    (2 * (Real.pi : ℂ) * k / y) • B - (4 * (Real.pi : ℂ) ^ 2) • (B ^ 2)
  let G0 : ι → ℂ := ∫ x in (0 : ℝ)..w, gaugeIntegrand B F y x
  let G1 : ι → ℂ := ∫ x in (0 : ℝ)..w, gaugeVerticalDerivative B F y x
  let G2 : ι → ℂ := ∫ x in (0 : ℝ)..w, gaugeVerticalSecondDerivative B F y x
  have hraw : G2 + ((k / y : ℝ) : ℂ) • G1 + M *ᵥ G0 = 0 := by
    exact hF.integral_coordinate_eq hw hcov hH n hy
  -- Rewrite the three local integrals in their width-normalized coefficient form.
  rw [modeCoeffVerticalSecond_def, modeCoeffVertical_def, modeCoeff_def]
  change ((w : ℂ)⁻¹ • G2) + ((k / y : ℝ) : ℂ) • ((w : ℂ)⁻¹ • G1) +
      M *ᵥ ((w : ℂ)⁻¹ • G0) = 0
  rw [Matrix.mulVec_smul]
  calc
    _ = (w : ℂ)⁻¹ • (G2 + ((k / y : ℝ) : ℂ) • G1 + M *ᵥ G0) := by
      module
    _ = 0 := by rw [hraw, smul_zero]

end TauCeti.ParabolicFourierODE
