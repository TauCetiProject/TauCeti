/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import Mathlib.Analysis.Analytic.Basic

/-! # Integer-weight untwisting in the upper-half-plane disc coordinate -/

public section

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open Complex

namespace UpperHalfPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The rational inverse of the disc coordinate, as a complex-valued function. -/
noncomputable def discCoordinateInv (z : ℍ) (t : ℂ) : ℂ :=
  ((z : ℂ) - conj (z : ℂ) * t) / (1 - t)

/-- The rational formula for the inverse disc coordinate. -/
theorem discCoordinateInv_apply (z : ℍ) (t : ℂ) :
    discCoordinateInv z t = ((z : ℂ) - conj (z : ℂ) * t) / (1 - t) := by
  simp only [discCoordinateInv]

/-- The rational inverse agrees with the inverse of the disc homeomorphism on its domain. -/
theorem discCoordinateInv_eq_symm (z : ℍ) (t : Complex.UnitDisc) :
    discCoordinateInv z t = ((discCoordinateHomeomorph z).symm t : ℂ) :=
  (coe_discCoordinateHomeomorph_symm_apply z t).symm

/-- The rational inverse evaluates to the original point at its disc coordinate. -/
theorem discCoordinateInv_discCoordinate (z w : ℍ) :
    discCoordinateInv z (discCoordinate z w) = (w : ℂ) := by
  simpa only [coe_discCoordinateHomeomorph_apply, Homeomorph.symm_apply_apply] using
    discCoordinateInv_eq_symm z (discCoordinateHomeomorph z w)

/-- Multiply the pullback of a section by its integer-weight factor. The expression is total
using `ofComplex`; its inverse-chart interpretation holds on the open unit disc. -/
noncomputable def ellipticWeightGauge (z : ℍ) (k : ℤ) (F : ℍ → V) (t : ℂ) : V :=
  (discCoordinateInv z t - conj (z : ℂ)) ^ k • F (ofComplex (discCoordinateInv z t))

/-- Evaluation of the weight gauge at the rational inverse-chart point. -/
theorem ellipticWeightGauge_apply (z : ℍ) (k : ℤ) (F : ℍ → V) (t : ℂ) :
    ellipticWeightGauge z k F t =
      (discCoordinateInv z t - conj (z : ℂ)) ^ k • F (ofComplex (discCoordinateInv z t)) := by
  simp only [ellipticWeightGauge]

/-- The gauge at the coordinate of an upper-half-plane point is its weighted section value. -/
theorem ellipticWeightGauge_discCoordinate (z : ℍ) (k : ℤ) (F : ℍ → V) (w : ℍ) :
    ellipticWeightGauge z k F (discCoordinate z w) =
      ((w : ℂ) - conj (z : ℂ)) ^ k • F w := by
  rw [ellipticWeightGauge, discCoordinateInv_discCoordinate, ofComplex_apply]

/-- The gauge is holomorphic where the original section is holomorphic in the inverse chart. -/
theorem differentiableAt_ellipticWeightGauge (z : ℍ) (k : ℤ) (F : ℍ → V) {t : ℂ}
    (ht : ‖t‖ < 1)
    (hF : DifferentiableAt ℂ (F ∘ ofComplex) (discCoordinateInv z t)) :
    DifferentiableAt ℂ (ellipticWeightGauge z k F) t := by
  have hP : DifferentiableAt ℂ (discCoordinateInv z) t :=
    (analyticOnNhd_discCoordinateHomeomorph_symm z t (by simpa using ht)).differentiableAt
  have hne : discCoordinateInv z t - conj (z : ℂ) ≠ 0 := by
    rw [show discCoordinateInv z t = _ from discCoordinateInv_eq_symm z (Complex.UnitDisc.mk t ht)]
    exact coe_sub_conj_ne_zero z _
  exact ((hP.sub_const _).zpow (Or.inl hne)).smul (hF.comp _ hP)

/-- In a fixed-point chart, the weight factor at the center replaces the varying denominator. -/
theorem ellipticWeightGauge_discCoordinate_smul (g : SL(2, ℝ)) {z : ℍ}
    (hfix : g • z = z) (w : ℍ) {k : ℤ} (F : ℍ → V) (A : V →L[ℂ] V)
    (hF : F (g • w) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) w ^ k • A (F w)) :
    ellipticWeightGauge z k F (discCoordinate z (g • w)) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ k •
        A (ellipticWeightGauge z k F (discCoordinate z w)) := by
  rw [ellipticWeightGauge_discCoordinate, ellipticWeightGauge_discCoordinate, hF,
    coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hfix, map_smul]
  simp only [mul_zpow, inv_zpow, smul_smul]
  congr 1
  have hd := zpow_ne_zero k (denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) w)
  field_simp [hd]

end UpperHalfPlane
