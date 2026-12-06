/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Cauchy–Schwarz Gram defect and Robertson–Schrödinger uncertainty

For two vectors `x`, `y` of a complex inner product space, the Gram determinant
`gramDefectC x y = ‖x‖² ‖y‖² - ‖⟪x, y⟫‖²` is nonnegative by Cauchy–Schwarz. Written in terms of
the real and imaginary parts of `⟪x, y⟫`, this yields the quadratic Robertson–Schrödinger
uncertainty inequality and its linear consequence `|⟪x, y⟫.im| ≤ ‖x‖ ‖y‖`.

Adapted from `naype888-cloud/nava-robertson-schrodinger` (`D1_CauchyGramInequality` and
`D2_Robertson`) for Tau Ceti (`QuantumFoundations` §4.2).
-/

@[expose] public noncomputable section

namespace InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared norm of a fluctuation vector. -/
def varianceC (x : H) : ℝ := ‖x‖ ^ 2

/-- The Gram determinant `‖x‖² ‖y‖² - ‖⟪x, y⟫‖²` of two vectors in a complex inner product
space. -/
def gramDefectC (x y : H) : ℝ :=
  varianceC x * varianceC y - ‖@inner ℂ H _ x y‖ ^ 2

/-- **Cauchy–Schwarz as a Gram defect.** The Gram determinant is nonnegative. -/
theorem gramDefectC_nonneg (x y : H) : 0 ≤ gramDefectC x y := by
  have hxy : ‖@inner ℂ H _ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hleft : 0 ≤ ‖x‖ * ‖y‖ - ‖@inner ℂ H _ x y‖ := sub_nonneg.mpr hxy
  have hright : 0 ≤ ‖x‖ * ‖y‖ + ‖@inner ℂ H _ x y‖ :=
    add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  calc
    0 ≤ (‖x‖ * ‖y‖ - ‖@inner ℂ H _ x y‖) *
        (‖x‖ * ‖y‖ + ‖@inner ℂ H _ x y‖) := mul_nonneg hleft hright
    _ = gramDefectC x y := by simp [gramDefectC, varianceC, pow_two]; ring

/-- Cauchy–Schwarz is saturated iff the Gram defect vanishes. -/
theorem gramDefectC_eq_zero_iff (x y : H) :
    gramDefectC x y = 0 ↔ ‖@inner ℂ H _ x y‖ = ‖x‖ * ‖y‖ := by
  have hxy : ‖@inner ℂ H _ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hi : 0 ≤ ‖@inner ℂ H _ x y‖ := norm_nonneg _
  constructor
  · intro hzero
    simp only [gramDefectC, varianceC, pow_two] at hzero
    nlinarith [hi, hxy]
  · intro heq
    unfold gramDefectC varianceC
    rw [heq]
    ring

/-- The real part of the inner product of two fluctuation vectors (covariance coordinate). -/
def covarianceC (x y : H) : ℝ := (@inner ℂ H _ x y).re

/-- Twice the imaginary part of the inner product (commutator coordinate for operator
fluctuations). -/
def commutatorCoordinateC (x y : H) : ℝ := 2 * (@inner ℂ H _ x y).im

/-- **Robertson–Schrödinger uncertainty.** Positivity of the Gram defect in real and imaginary
coordinates: `cov² + (comm / 2)² ≤ ‖x‖² ‖y‖²`. -/
theorem robertsonSchrodinger_from_gram (x y : H) :
    covarianceC x y ^ 2 + (commutatorCoordinateC x y / 2) ^ 2 ≤
      varianceC x * varianceC y := by
  have hgram := gramDefectC_nonneg x y
  have hnorm :
      ‖@inner ℂ H _ x y‖ ^ 2 =
        (@inner ℂ H _ x y).re ^ 2 + (@inner ℂ H _ x y).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hbase : ‖@inner ℂ H _ x y‖ ^ 2 ≤ varianceC x * varianceC y :=
    sub_nonneg.mp hgram
  rw [hnorm] at hbase
  simpa [covarianceC, commutatorCoordinateC] using hbase

/-- **Linear Robertson uncertainty** from the Gram-coordinate bound:
`|Im ⟪x, y⟫| ≤ ‖x‖ ‖y‖`. -/
theorem abs_im_inner_le_norm_mul_norm (x y : H) :
    |(@inner ℂ H _ x y).im| ≤ ‖x‖ * ‖y‖ := by
  have hrs := robertsonSchrodinger_from_gram x y
  have hsq : (@inner ℂ H _ x y).im ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    have hcov : 0 ≤ covarianceC x y ^ 2 := sq_nonneg _
    have hvar : varianceC x * varianceC y = (‖x‖ * ‖y‖) ^ 2 := by
      simp [varianceC]; ring
    linarith [show (commutatorCoordinateC x y / 2) ^ 2 = (@inner ℂ H _ x y).im ^ 2 by
      simp [commutatorCoordinateC]]
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt (by simpa [sq_abs] using hsq)

/-- Abstract Robertson–Schrödinger saturation. -/
def RSSaturated (x y : H) : Prop :=
  covarianceC x y ^ 2 + (commutatorCoordinateC x y / 2) ^ 2 =
    varianceC x * varianceC y

/-- Robertson–Schrödinger is saturated iff the Gram defect vanishes. -/
theorem robertsonSchrodinger_saturated_iff_gram_zero (x y : H) :
    RSSaturated x y ↔ gramDefectC x y = 0 := by
  have hnorm :
      ‖@inner ℂ H _ x y‖ ^ 2 =
        (@inner ℂ H _ x y).re ^ 2 + (@inner ℂ H _ x y).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [RSSaturated, gramDefectC, covarianceC, commutatorCoordinateC]
  rw [hnorm]
  constructor <;> intro h <;> linarith

end InnerProductSpace
