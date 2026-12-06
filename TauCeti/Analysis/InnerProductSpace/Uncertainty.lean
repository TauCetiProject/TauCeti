/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.Gram.Pair

/-!
# Robertson–Schrödinger uncertainty from the pair Gram defect

For two vectors `x`, `y` of a complex inner product space, expressing the pair Gram defect
`TauCeti.gramDefect ℂ x y = ‖x‖² ‖y‖² - ‖⟪x, y⟫_ℂ‖²` in terms of the real and imaginary parts of
`⟪x, y⟫_ℂ` yields the quadratic Robertson–Schrödinger uncertainty inequality and its linear
consequence `|Im ⟪x, y⟫_ℂ| ≤ ‖x‖ ‖y‖`.

Adapted from `naype888-cloud/nava-robertson-schrodinger` (`D1_CauchyGramInequality` and
`D2_Robertson`).
-/

public section

noncomputable section

namespace InnerProductSpace

open scoped InnerProductSpace

universe u

variable {H : Type u} [SeminormedAddCommGroup H]

/-- The squared norm of a fluctuation vector. -/
def varianceC (x : H) : ℝ := ‖x‖ ^ 2

@[simp]
theorem varianceC_eq (x : H) : varianceC x = ‖x‖ ^ 2 := by
  unfold varianceC
  rfl

variable [InnerProductSpace ℂ H]

/-- The real part of the inner product of two fluctuation vectors (covariance coordinate). -/
def covarianceC (x y : H) : ℝ := (⟪x, y⟫_ℂ).re

@[simp]
theorem covarianceC_eq (x y : H) : covarianceC x y = (⟪x, y⟫_ℂ).re := by
  unfold covarianceC
  rfl

/-- Twice the imaginary part of the inner product (commutator coordinate for operator
fluctuations). -/
def commutatorCoordinateC (x y : H) : ℝ := 2 * (⟪x, y⟫_ℂ).im

@[simp]
theorem commutatorCoordinateC_eq (x y : H) : commutatorCoordinateC x y = 2 * (⟪x, y⟫_ℂ).im := by
  unfold commutatorCoordinateC
  rfl

/-- **Robertson–Schrödinger uncertainty.** Positivity of the Gram defect in real and imaginary
coordinates: `cov² + (comm / 2)² ≤ varianceC x * varianceC y`. -/
theorem robertsonSchrodinger (x y : H) :
    covarianceC x y ^ 2 + (commutatorCoordinateC x y / 2) ^ 2 ≤
      varianceC x * varianceC y := by
  have hgram : 0 ≤ TauCeti.gramDefect ℂ x y := TauCeti.gramDefect_nonneg (𝕜 := ℂ) x y
  have hnorm : ‖⟪x, y⟫_ℂ‖ ^ 2 = (⟪x, y⟫_ℂ).re ^ 2 + (⟪x, y⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [TauCeti.gramDefect_def, sub_nonneg, hnorm] at hgram
  simpa [covarianceC, commutatorCoordinateC, varianceC] using hgram

/-- **Linear Robertson uncertainty**: `|Im ⟪x, y⟫_ℂ| ≤ ‖x‖ ‖y‖`. -/
theorem abs_im_inner_le_norm_mul_norm (x y : H) :
    |(⟪x, y⟫_ℂ).im| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_im_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)

/-- Abstract Robertson–Schrödinger saturation. -/
def RSSaturated (x y : H) : Prop :=
  covarianceC x y ^ 2 + (commutatorCoordinateC x y / 2) ^ 2 =
    varianceC x * varianceC y

@[simp]
theorem rsSaturated_iff (x y : H) :
    RSSaturated x y ↔
      covarianceC x y ^ 2 + (commutatorCoordinateC x y / 2) ^ 2 =
        varianceC x * varianceC y := by
  unfold RSSaturated
  rfl

/-- Robertson–Schrödinger is saturated iff the Gram defect vanishes. -/
theorem robertsonSchrodinger_saturated_iff_gram_zero (x y : H) :
    RSSaturated x y ↔ TauCeti.gramDefect ℂ x y = 0 := by
  have hnorm : ‖⟪x, y⟫_ℂ‖ ^ 2 = (⟪x, y⟫_ℂ).re ^ 2 + (⟪x, y⟫_ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [RSSaturated, TauCeti.gramDefect_def, covarianceC, commutatorCoordinateC, varianceC]
  rw [hnorm]
  constructor <;> intro h <;> linarith

end InnerProductSpace
