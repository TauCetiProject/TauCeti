/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import Mathlib.Analysis.Analytic.Basic

/-!
# Integer-weight untwisting in the upper-half-plane disc coordinate

The factor `(w - conj z) ^ k` transforms automorphy at the fixed point `z` into
constant equivariance. The inverse gauge reconstructs the section on the upper half-plane.
-/

public section

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open Complex Filter Topology

namespace UpperHalfPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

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
@[simp]
theorem ellipticWeightGauge_discCoordinate (z : ℍ) (k : ℤ) (F : ℍ → V) (w : ℍ) :
    ellipticWeightGauge z k F (discCoordinate z w) =
      ((w : ℂ) - conj (z : ℂ)) ^ k • F w := by
  rw [ellipticWeightGauge, discCoordinateInv_discCoordinate, ofComplex_apply]

/-- At the disc origin, the gauge multiplies the section value at the elliptic point. -/
@[simp]
theorem ellipticWeightGauge_zero (z : ℍ) (k : ℤ) (F : ℍ → V) :
    ellipticWeightGauge z k F 0 = ((z : ℂ) - conj (z : ℂ)) ^ k • F z := by
  rw [ellipticWeightGauge_apply, discCoordinateInv_zero, ofComplex_apply]

/-- The gauge is holomorphic where the original section is holomorphic in the inverse chart. -/
theorem differentiableAt_ellipticWeightGauge (z : ℍ) (k : ℤ) (F : ℍ → V) {t : ℂ}
    (ht : ‖t‖ < 1)
    (hF : DifferentiableAt ℂ (F ∘ ofComplex) (discCoordinateInv z t)) :
    DifferentiableAt ℂ (ellipticWeightGauge z k F) t := by
  have hP : DifferentiableAt ℂ (discCoordinateInv z) t :=
    (analyticAt_discCoordinateInv z ht).differentiableAt
  have hne : discCoordinateInv z t - conj (z : ℂ) ≠ 0 := by
    rw [discCoordinateInv_eq_symm_mk z ht]
    exact coe_sub_conj_ne_zero z _
  exact ((hP.sub_const _).zpow (Or.inl hne)).smul (hF.comp _ hP)

/-- In a fixed-point chart, the weight factor at the center replaces the varying denominator. -/
theorem ellipticWeightGauge_discCoordinate_smul (g : SL(2, ℝ)) {z : ℍ}
    (hfix : g • z = z) (w : ℍ) {k : ℤ} (F : ℍ → V) (A : V →ₗ[ℂ] V)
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

/-- Reconstruction of an upper-half-plane function from its disc germ. -/
noncomputable def inverseEllipticWeightGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) : V :=
  ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) • H (UpperHalfPlane.discCoordinate τ₀ z)
/-- The inverse gauge multiplies by the opposite weight factor. -/
theorem inverseEllipticWeightGauge_apply (τ₀ : ℍ) (k : ℤ) (H : ℂ → V) (z : ℍ) :
    inverseEllipticWeightGauge τ₀ k H z =
      ((z : ℂ) - (starRingEnd ℂ) (τ₀ : ℂ)) ^ (-k) •
        H (UpperHalfPlane.discCoordinate τ₀ z) := by
  rw [inverseEllipticWeightGauge]
/-- Reconstruction is a left inverse for every integer weight. -/
@[simp]
theorem inverseEllipticWeightGauge_ellipticWeightGauge (τ₀ : ℍ) (k : ℤ) (F : ℍ → V)
    (z : ℍ) : inverseEllipticWeightGauge τ₀ k (ellipticWeightGauge τ₀ k F) z = F z := by
  rw [inverseEllipticWeightGauge_apply, ellipticWeightGauge_discCoordinate, ← mul_smul,
    zpow_neg_mul_zpow_self k (UpperHalfPlane.coe_sub_conj_ne_zero τ₀ z), one_smul]
/-- The gauge is also a right inverse throughout the open unit disc. -/
theorem ellipticWeightGauge_inverseEllipticWeightGauge (τ₀ : ℍ) (k : ℤ) (H : ℂ → V)
    {t : ℂ} (ht : ‖t‖ < 1) :
    ellipticWeightGauge τ₀ k (inverseEllipticWeightGauge τ₀ k H) t = H t := by
  rw [ellipticWeightGauge_apply, discCoordinateInv_eq_symm_mk τ₀ ht, ofComplex_apply,
    inverseEllipticWeightGauge_apply, discCoordinate_discCoordinateHomeomorph_symm,
    Complex.UnitDisc.coe_mk, ← mul_smul, ← zpow_add₀ (coe_sub_conj_ne_zero _ _),
    add_neg_cancel, zpow_zero, one_smul]

/-- The gauge is analytic at a disc point if the section is analytic at its inverse-chart point. -/
theorem analyticAt_ellipticWeightGauge (z : ℍ) {k : ℤ} {F : ℍ → V} {t : ℂ}
    (ht : ‖t‖ < 1) (hF : AnalyticAt ℂ (F ∘ ofComplex) (discCoordinateInv z t)) :
    AnalyticAt ℂ (ellipticWeightGauge z k F) t := by
  have hinv := analyticAt_discCoordinateInv z ht
  have hne : discCoordinateInv z t - conj (z : ℂ) ≠ 0 := by
    rw [discCoordinateInv_eq_symm_mk z ht]
    exact coe_sub_conj_ne_zero z _
  rw [funext (ellipticWeightGauge_apply z k F)]
  exact ((hinv.fun_sub analyticAt_const).fun_zpow hne).fun_smul (hF.comp hinv)

/-- An analytic disc germ reconstructs an analytic upper-half-plane germ in the same chart. -/
theorem analyticAt_inverseEllipticWeightGauge (τ₀ w : ℍ) {k : ℤ} {H : ℂ → V}
    (hH : AnalyticAt ℂ H (discCoordinate τ₀ w)) :
    AnalyticAt ℂ (inverseEllipticWeightGauge τ₀ k H ∘ ofComplex) (w : ℂ) := by
  have hn := coe_sub_conj_ne_zero τ₀ w
  have hd : AnalyticAt ℂ (fun z : ℂ ↦ (z - (τ₀ : ℂ)) / (z - conj (τ₀ : ℂ))) (w : ℂ) :=
    (analyticAt_id.fun_sub analyticAt_const).fun_div
      (analyticAt_id.fun_sub analyticAt_const) hn
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ (z - conj (τ₀ : ℂ)) ^ (-k) •
      H ((z - (τ₀ : ℂ)) / (z - conj (τ₀ : ℂ)))) (w : ℂ) :=
    ((analyticAt_id.fun_sub analyticAt_const).fun_zpow hn).fun_smul
      (hH.comp_of_eq hd (discCoordinate_def τ₀ w).symm)
  apply ha.congr
  filter_upwards [eventuallyEq_coe_comp_ofComplex w.im_pos] with z hz
  simp only [Function.comp_apply, inverseEllipticWeightGauge_apply, discCoordinate_def,
    Function.comp_apply, id_eq] at hz ⊢
  rw [hz]

/-- A single automorphy equation becomes constant equivariance in the disc coordinate at `τ₀`. -/
theorem ellipticWeightGauge_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →ₗ[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀) {t : ℂ} (ht : ‖t‖ < 1)
    (hF : F (γ • (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm
          (Complex.UnitDisc.mk t ht)) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht))) ^ k •
        ρ (F ((UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)))) :
    ellipticWeightGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (ellipticWeightGauge τ₀ k F t) := by
  let z := (UpperHalfPlane.discCoordinateHomeomorph τ₀).symm (Complex.UnitDisc.mk t ht)
  have hz : UpperHalfPlane.discCoordinate τ₀ z = t :=
    UpperHalfPlane.discCoordinate_discCoordinateHomeomorph_symm τ₀ (Complex.UnitDisc.mk t ht)
  rw [← hz, ← discCoordinate_specialLinearGroup_smul_eq_inv_denom_sq_mul γ τ₀ hfix]
  exact ellipticWeightGauge_discCoordinate_smul γ hfix z F ρ hF
/-- Constant equivariance in the disc chart gives weight automorphy of the reconstruction. -/
theorem inverseEllipticWeightGauge_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →ₗ[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀) (z : ℍ)
    (hH : H ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 *
        UpperHalfPlane.discCoordinate τ₀ z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (H (UpperHalfPlane.discCoordinate τ₀ z))) :
    inverseEllipticWeightGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseEllipticWeightGauge τ₀ k H z) := by
  let u := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀
  let p := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
  have hu : u ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hp : p ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  rw [inverseEllipticWeightGauge,
    discCoordinate_specialLinearGroup_smul_eq_inv_denom_sq_mul γ τ₀ hfix]
  rw [hH, UpperHalfPlane.coe_specialLinearGroup_smul_sub_conj_of_smul_eq_self hfix]
  have heq (x : ℂ) : (x * p⁻¹ * u) ^ (-k) * u ^ k = p ^ k * x ^ (-k) := by
    rw [mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
    field_simp [zpow_ne_zero k hp, zpow_ne_zero k hu]
    rw [zpow_neg_mul_zpow_self k hu, one_div]
  rw [← mul_smul, heq, inverseEllipticWeightGauge, map_smul, mul_smul]
/-- An automorphy germ pulls back through the disc coordinate at `τ₀` to a constant-equivariant
germ. -/
theorem ellipticWeightGauge_eventually_equivariant (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →ₗ[ℂ] V) (F : ℍ → V) (hfix : γ • τ₀ = τ₀)
    (hF : ∀ᶠ z in 𝓝 τ₀, F (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k • ρ (F z)) :
    ∀ᶠ t in 𝓝 0, ellipticWeightGauge τ₀ k F
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k •
        ρ (ellipticWeightGauge τ₀ k F t) := by
  have hinv : ContinuousAt (discCoordinateInv τ₀) 0 :=
    (analyticAt_discCoordinateInv τ₀ (by simp)).continuousAt
  have hof : ContinuousAt ofComplex (discCoordinateInv τ₀ 0) := by
    rw [discCoordinateInv_zero]
    exact (contMDiffAt_ofComplex (n := 0) τ₀.im_pos).continuousAt
  have htend : Tendsto (ofComplex ∘ discCoordinateInv τ₀) (𝓝 0) (𝓝 τ₀) := by
    simpa only [Function.comp_apply, discCoordinateInv_zero, ofComplex_apply] using
      (hof.comp hinv).tendsto
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one, htend.eventually hF] with t ht hf
  have ht' : ‖t‖ < 1 := by simpa using ht
  apply ellipticWeightGauge_equivariant γ τ₀ ρ F hfix ht'
  simpa only [Function.comp_apply, discCoordinateInv_eq_symm_mk τ₀ ht', ofComplex_apply]
    using hf
/-- An equivariant disc germ reconstructs an automorphic upper-half-plane germ. -/
theorem inverseEllipticWeightGauge_eventually_automorphic (γ : SL(2, ℝ)) (τ₀ : ℍ) {k : ℤ}
    (ρ : V →ₗ[ℂ] V) (H : ℂ → V) (hfix : γ • τ₀ = τ₀)
    (hH : ∀ᶠ t in 𝓝 0, H
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀)⁻¹ ^ 2 * t) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ₀) ^ k • ρ (H t)) :
    ∀ᶠ z in 𝓝 τ₀, inverseEllipticWeightGauge τ₀ k H (γ • z) =
      (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z) ^ k •
        ρ (inverseEllipticWeightGauge τ₀ k H z) := by
  have htend : Tendsto (UpperHalfPlane.discCoordinate τ₀) (𝓝 τ₀) (𝓝 0) := by
    simpa only [UpperHalfPlane.discCoordinate_self] using
      (UpperHalfPlane.continuous_discCoordinate τ₀).continuousAt.tendsto (x := τ₀)
  filter_upwards [htend.eventually hH] with z hz
  exact inverseEllipticWeightGauge_automorphic γ τ₀ ρ H hfix z hz

end UpperHalfPlane
