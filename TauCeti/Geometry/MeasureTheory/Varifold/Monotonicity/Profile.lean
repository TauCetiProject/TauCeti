/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Basic
import TauCeti.MeasureTheory.Integral.Radial.Comparison

/-!
# Monotonicity of the mass ratio of a varifold for a smooth profile

Let `V` be a `k`-varifold of locally bounded first variation on an open set `W` of a
finite-dimensional real inner product space `E`, and let `B_ρ₀(x) ⊆ W`. Suppose that the first
variation is controlled by the weight on the balls about `x`, `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for
`0 < t < ρ₀`. This file proves that for a nonincreasing `C¹` profile `φ`, constant near `0` and
vanishing on `[1, ∞)`,

`ρ ↦ e^{Λρ} ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` is non-decreasing on `(0, ρ₀)`

(`Euclidean.monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div`). It is the smooth form of
the monotonicity of `e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`, in which the indicator of the ball is replaced by
`φ(|y - x| / ρ)`.

The first variation is tested with the radial cut-off fields `X_ρ(y) = φ(|y - x| / ρ) (y - x)` of
`Euclidean.radialCutoffField`. The weighted monotonicity identity
`Euclidean.hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul` differentiates
`ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` in `ρ`; for a nonincreasing profile `φ` its normal-part term is
nonnegative, and the bound on `‖δV‖`, transferred from balls to radial profiles by the layer-cake
formula (`TauCeti.lintegral_ofReal_comp_dist_le_mul`), controls `δV(X_ρ)`.

## Main results

* `Euclidean.monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div`: the monotonicity of
  `e^{Λρ} ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` for a smooth nonincreasing profile `φ`.

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 5.
* L. Simon, *Lectures on Geometric Measure Theory*, §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Real
open scoped Distributions Topology ENNReal NNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {φ : ℝ → ℝ} {x : E} {ρ₀ : ℝ} {Λ : ℝ≥0}
  [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-! ### The first variation of a radial cut-off field -/

/-- A continuous radial profile vanishing on `[1, ∞)` and rescaled to a closed ball in `W` is
integrable against the weight: the case `c = 1` of `integrable_comp_norm_sub_div_mul`, pushed
forward to the weight. -/
private theorem integrable_comp_norm_sub_div [IsFiniteMeasureOnCompacts V] (hφ : Continuous φ)
    (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {s : ℝ} (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    Integrable (fun y ↦ φ (‖y - x‖ / s)) (weight V) := by
  rw [weight_def]
  refine (integrable_map_measure (g := fun y ↦ φ (‖y - x‖ / s))
    (hφ.comp (by fun_prop)).aestronglyMeasurable
    (measurable_subtypeVal.comp measurable_fst).aemeasurable).2 ?_
  simpa only [Function.comp_def, mul_one] using integrable_comp_norm_sub_div_mul (V := V)
    (B := 1) hφ hφ1 hs le_rfl hsW (c := fun _ ↦ 1) aestronglyMeasurable_const
    fun _ _ ↦ abs_one.le

/-- **The first variation of a radial cut-off field is controlled by the weight.** If
`‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then for a nonincreasing profile `φ` and
`0 < s < ρ₀`, `δV(X_s) ≤ Λ s ∫ φ(|y - x| / s) d‖V‖`, since `|X_s(y)| ≤ s φ(|y - x| / s)`. -/
private theorem firstVariation_radialCutoffField_le [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hφa : Antitone φ) {s : ℝ} (hs : s ∈ Ioo 0 ρ₀) (hsW : closedBall x s ⊆ W) :
    firstVariation V (radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs.1 hsW) ≤
      Λ * s * ∫ y, φ (‖y - x‖ / s) ∂weight V := by
  set X := radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs.1 hsW
  have hφnn (t : ℝ) : 0 ≤ φ t :=
    (hφ1 _ (le_max_right t 1)).symm.le.trans (hφa (le_max_left t 1))
  have hX (y : W) : ‖X y‖ₑ ≤ ENNReal.ofReal s * ENNReal.ofReal (φ (dist (y : E) x / s)) := by
    rw [← ENNReal.ofReal_mul hs.1.le, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [coe_radialCutoffField, norm_smul, mul_one, Real.norm_of_nonneg (hφnn _), dist_eq_norm]
    rcases lt_or_ge ‖(y : E) - x‖ s with h | h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h.le (hφnn _)
    · simp [hφ1 _ ((one_le_div hs.1).2 h)]
  -- Transfer the bound on balls to the radial profile `y ↦ φ(|y - x| / s)`.
  have hcomp := TauCeti.lintegral_ofReal_comp_dist_le_mul (ψ := fun r ↦ φ (r / s))
    (μ := (firstVariationMeasure V).map (↑)) (ν := weight V) (c := Λ)
    (hφ.continuous.comp (continuous_id.div_const s))
    (fun a _ b _ hab ↦ hφa (div_le_div_of_nonneg_right hab hs.1.le))
    (fun r hr ↦ hφ1 _ ((one_le_div hs.1).2 hr)) hs.2 fun t ht ↦ by
      rw [Measure.map_apply measurable_subtypeVal measurableSet_ball,
        firstVariationMeasure_preimage_coe hV isOpen_ball]
      exact hδ t ht
  have hmeas : Measurable fun y : E ↦ ENNReal.ofReal (φ (dist y x / s)) :=
    (hφ.continuous.comp ((continuous_id.dist continuous_const).div_const s)).measurable
      |>.ennreal_ofReal
  rw [lintegral_map hmeas measurable_subtypeVal] at hcomp
  have hint := integrable_comp_norm_sub_div (V := V) hφ.continuous hφ1 hs.1 hsW
  have key : ENNReal.ofReal (firstVariation V X) ≤
      ENNReal.ofReal (Λ * s * ∫ y, φ (‖y - x‖ / s) ∂weight V) := calc
    _ ≤ ‖firstVariation V X‖ₑ := Real.ofReal_le_eNorm _
    _ ≤ ∫⁻ y, ‖X y‖ₑ ∂firstVariationMeasure V := by
      rw [firstVariationMeasure_def]
      exact Distribution.enorm_apply_le_lintegral_massMeasure hV.hasLocallyFiniteMass X
    _ ≤ ∫⁻ y, ENNReal.ofReal s * ENNReal.ofReal (φ (dist (y : E) x / s))
        ∂firstVariationMeasure V := lintegral_mono hX
    _ ≤ ENNReal.ofReal s * (Λ * ∫⁻ y, ENNReal.ofReal (φ (dist y x / s)) ∂weight V) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
    _ = _ := by
      simp_rw [dist_eq_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ hφnn _),
        ENNReal.ofReal_mul (mul_nonneg Λ.coe_nonneg hs.1.le), ENNReal.ofReal_mul Λ.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
      ring
  have hI : 0 ≤ ∫ y, φ (‖y - x‖ / s) ∂weight V := integral_nonneg fun _ ↦ hφnn _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg Λ.coe_nonneg hs.1.le) hI)).1 key

/-! ### Monotonicity for a smooth profile -/

/-- For a nonincreasing profile `φ`, the normal-part integral
`s ↦ ∫ φ(|y - x| / s) |P^⊥(y - x)|² / |y - x|² dV(y, P)` of the weighted monotonicity identity has
nonnegative derivative. -/
private theorem deriv_integral_comp_norm_sub_div_mul_nonneg [IsFiniteMeasureOnCompacts V]
    (hφ : ContDiff ℝ 1 φ) (hφ1 : ∀ t, 1 ≤ t → φ t = 0) (hφa : Antitone φ) {s R : ℝ}
    (hs : 0 < s) (hsR : s < R) (hRW : closedBall x R ⊆ W) :
    0 ≤ deriv (fun s' ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s') *
      (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) s := by
  have hy : Continuous fun p : W × grassmannian ℝ E k ↦ (p.1 : E) :=
    continuous_subtypeVal.comp continuous_fst
  have hPv : Continuous fun p : W × grassmannian ℝ E k ↦ (p.2 : E →L[ℝ] E) (p.1 - x) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply (hy.sub continuous_const)
  rw [(hasDerivAt_integral_comp_norm_sub_div_mul hφ hφ1 hs hsR hRW (B := 1)
    (c := fun p ↦ ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2)
    ((((hy.sub continuous_const).sub hPv).norm.measurable.pow_const 2).div
      ((hy.sub continuous_const).norm.measurable.pow_const 2)).aestronglyMeasurable
    fun p _ ↦ ?_).deriv]
  · refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 hs.le))
      (integral_nonpos fun p ↦ ?_)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hφa.deriv_nonpos) (by positivity)
  · exact grassmannian.abs_norm_sub_apply_sq_div_le_one p.2.property _

/-- At each radius `s ∈ (0, ρ₀)`, the function `s ↦ e^{Λs} s⁻ᵏ ∫ φ(|y - x| / s) d‖V‖` has a
nonnegative derivative, by the weighted monotonicity identity. -/
private theorem exists_hasDerivAt_exp_mul_integral_nonneg [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hφa : Antitone φ) {s : ℝ} (hs : s ∈ Ioo 0 ρ₀) :
    ∃ d, HasDerivAt (fun s ↦ exp (Λ * s) * (s ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / s) ∂weight V))
      d s ∧ 0 ≤ d := by
  have hsW : closedBall x s ⊆ W := (closedBall_subset_ball hs.2).trans hW
  have hRW : closedBall x ((s + ρ₀) / 2) ⊆ W :=
    (closedBall_subset_ball (by linarith [hs.2])).trans hW
  have hG := hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul (V := V) hφ hφ0 hφ1
    (contDiffOn_const (c := (1 : ℝ))) hs.1 hsW
  simp only [mul_one, one_mul, fderiv_const_apply, zero_apply, mul_zero, integral_zero,
    zero_sub] at hG
  -- The normal-part term is nonnegative.
  have hJ := deriv_integral_comp_norm_sub_div_mul_nonneg (V := V) hφ hφ1 hφa hs.1
    (by linarith [hs.2] : s < (s + ρ₀) / 2) hRW
  -- The first-variation term is controlled by the weight.
  have hδX := firstVariation_radialCutoffField_le hV hδ hφ hφ0 hφ1 hφa hs hsW
  set D := firstVariation V
    (radialCutoffField φ (fun _ ↦ 1) x s hφ hφ0 hφ1 contDiffOn_const hs.1 hsW)
  set J' := deriv (fun s ↦ ∫ p, φ (‖(p.1 : E) - x‖ / s) *
    (‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 / ‖(p.1 : E) - x‖ ^ 2) ∂V) s
  set I := ∫ y, φ (‖y - x‖ / s) ∂weight V
  have hpow : s ^ (-(k : ℤ) - 1) * s = s ^ (-(k : ℤ)) := by
    rw [zpow_sub_one₀ hs.1.ne', mul_assoc, inv_mul_cancel₀ hs.1.ne', mul_one]
  have h1 : s ^ (-(k : ℤ) - 1) * D ≤ Λ * (s ^ (-(k : ℤ)) * I) := by
    calc _ ≤ s ^ (-(k : ℤ) - 1) * (Λ * s * I) :=
          mul_le_mul_of_nonneg_left hδX (zpow_nonneg hs.1.le _)
      _ = Λ * (s ^ (-(k : ℤ) - 1) * s * I) := by ring
      _ = _ := by rw [hpow]
  have h2 : 0 ≤ Λ * (s ^ (-(k : ℤ)) * I) + (s ^ (-(k : ℤ)) * J' + s ^ (-(k : ℤ) - 1) * -D) := by
    rw [mul_neg]
    nlinarith [mul_nonneg (zpow_nonneg hs.1.le (-(k : ℤ))) hJ]
  refine ⟨_, ((hasDerivAt_id' s).const_mul (Λ : ℝ)).exp.mul hG, ?_⟩
  convert mul_nonneg (exp_pos (Λ * s)).le h2 using 1
  ring

/-- **Monotonicity for a smooth profile.** Let `V` have locally bounded first variation,
`B_ρ₀(x) ⊆ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`. Then for every nonincreasing
`C¹` profile `φ`, constant near `0` and vanishing on `[1, ∞)`,
`s ↦ e^{Λs} s⁻ᵏ ∫ φ(|y - x| / s) d‖V‖` is non-decreasing on `(0, ρ₀)`. -/
theorem monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t))
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ =ᶠ[𝓝 0] fun _ ↦ φ 0) (hφ1 : ∀ t, 1 ≤ t → φ t = 0)
    (hφa : Antitone φ) :
    MonotoneOn (fun s ↦ exp (Λ * s) * (s ^ (-(k : ℤ)) * ∫ y, φ (‖y - x‖ / s) ∂weight V))
      (Ioo 0 ρ₀) := by
  have h := fun s (hs : s ∈ Ioo 0 ρ₀) ↦
    exists_hasDerivAt_exp_mul_integral_nonneg hV hW hδ hφ hφ0 hφ1 hφa hs
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 ρ₀)
    (fun s hs ↦ (h s hs).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_ <;>
    rw [interior_Ioo]
  · exact fun s hs ↦ (h s hs).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro s hs
    obtain ⟨d, hd, hd0⟩ := h s hs
    rwa [hd.deriv]

end Euclidean
