/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Restrict
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity
import TauCeti.MeasureTheory.Integral.Radial.Comparison

/-!
# Monotonicity of the mass ratio and densities of Euclidean varifolds

Let `V` be a `k`-varifold on an open set `W` of a finite-dimensional real inner product space `E`,
`x ∈ E` and `ρ₀ > 0` with `B_ρ₀(x) ⊆ W`. If the first variation of `V` is controlled by its weight
on the balls about `x`, `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then

`ρ ↦ e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))` is non-decreasing on `(0, ρ₀)`

(`Euclidean.monotoneOn_exp_mul_densityRatio`, stated with the density ratio
`‖V‖(B_ρ(x)) / (ω_k ρᵏ)`). This is the monotonicity formula of Allard in its inequality form,
without the term `∫ r^{-k-2} |P^⊥(y - x)|² dV` that the monotonicity identity adds. For a
stationary varifold the mass ratio itself is non-decreasing
(`Euclidean.IsStationary.monotoneOn_densityRatio`).

A non-decreasing function on `(0, ρ₀)` has a limit at `0⁺`, so the `k`-dimensional density
`Θ^k(‖V‖, x)` exists (`Euclidean.hasDensity_upperDensity`) and is finite, bounded by
`e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every `0 < ρ < ρ₀`
(`Euclidean.upperDensity_le_exp_mul_densityRatio`). In particular the density of a stationary
varifold exists and is finite at every point of `W`.

The proof tests the first variation with the radial cut-off fields
`X_ρ(y) = φ(|y - x| / ρ) (y - x)` of `Euclidean.radialCutoffField`. The weighted monotonicity
identity `Euclidean.hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul` differentiates
`ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` in `ρ`; for a nonincreasing profile `φ` its normal-part term is
nonnegative, and the bound on `‖δV‖`, transferred from balls to radial profiles by the layer-cake
formula (`TauCeti.lintegral_ofReal_comp_dist_le_mul`), controls `δV(X_ρ)`. Letting the profiles
increase to the indicator of `(-∞, 1)` gives the statement for the balls.

## Main results

* `Euclidean.monotoneOn_exp_mul_densityRatio`: the monotonicity of `e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`.
* `Euclidean.hasDensity_upperDensity`, `Euclidean.upperDensity_lt_top`: the density of the weight
  exists and is finite at a point of `W` where `‖δV‖ ≤ Λ ‖V‖` on all small balls.
* `Euclidean.IsStationary.hasDensity_upperDensity`: the density of a stationary varifold exists
  at every point of `W`.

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

/-! ### Profiles increasing to the indicator of `(-∞, 1)` -/

/-- The smooth profiles `t ↦ smoothTransition ((n + 2) (1 - t))`: they are `1` on `(-∞, 1/2]`,
`0` on `[1, ∞)` and increase to the indicator of `(-∞, 1)` as `n → ∞`. -/
private def ballProfile (n : ℕ) (t : ℝ) : ℝ :=
  smoothTransition ((n + 2) * (1 - t))

private theorem contDiff_ballProfile (n : ℕ) : ContDiff ℝ 1 (ballProfile n) :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

private theorem ballProfile_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ballProfile n t :=
  smoothTransition.nonneg _

private theorem ballProfile_le_one (n : ℕ) (t : ℝ) : ballProfile n t ≤ 1 :=
  smoothTransition.le_one _

private theorem ballProfile_of_one_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : ballProfile n t = 0 :=
  smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

private theorem ballProfile_eventuallyEq (n : ℕ) :
    ballProfile n =ᶠ[𝓝 0] fun _ ↦ ballProfile n 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h0 : ballProfile n 0 = 1 := smoothTransition.one_of_one_le (by nlinarith [hn])
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [h0]
  exact smoothTransition.one_of_one_le (by nlinarith [hn, mem_Iio.1 ht])

private theorem antitone_ballProfile (n : ℕ) : Antitone (ballProfile n) := fun _ _ hab ↦
  smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem tendsto_ballProfile (t : ℝ) :
    Tendsto (fun n ↦ ballProfile n t) atTop (𝓝 ((Iio 1).indicator 1 t)) := by
  rcases lt_or_ge t 1 with ht | ht
  · rw [indicator_of_mem ht, Pi.one_apply]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1 - t))
    have h1t : 0 < 1 - t := sub_pos.2 ht
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hn : 1 / (1 - t) ≤ n := hN.trans (Nat.cast_le.2 hn)
    rw [div_le_iff₀ h1t] at hn
    exact (smoothTransition.one_of_one_le (by nlinarith)).symm
  · rw [indicator_of_notMem (not_lt.2 ht)]
    simp only [ballProfile_of_one_le _ ht, tendsto_const_nhds]

/-! ### The first variation of a radial cut-off field -/

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

/-- A continuous radial profile vanishing on `[1, ∞)` and rescaled to a closed ball in `W` is
integrable against the weight. -/
private theorem integrable_comp_norm_sub_div [IsFiniteMeasureOnCompacts V] (hφ : Continuous φ)
    (hφ1 : ∀ t, 1 ≤ t → φ t = 0) {s : ℝ} (hs : 0 < s) (hsW : closedBall x s ⊆ W) :
    Integrable (fun y ↦ φ (‖y - x‖ / s)) (weight V) := by
  have hzero (y : E) (hy : y ∉ closedBall x s) : φ (‖y - x‖ / s) = 0 := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact hφ1 _ ((one_le_div hs).2 hy.le)
  exact integrable_weight_of_hasCompactSupport
    (hφ.comp ((continuous_id.sub continuous_const).norm.div_const s))
    (HasCompactSupport.intro (isCompact_closedBall x s) hzero)
    ((closure_minimal (fun y hy ↦ by_contra fun h ↦ Function.mem_support.1 hy (hzero y h))
      isClosed_closedBall).trans hsW)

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
  · -- `|P^⊥ v| ≤ |v|` for the projection `P^⊥ = 1 - P`.
    have h := (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.1
      (grassmannian.isStarProjection p.2.property)).norm_sub_apply_le ((p.1 : E) - x)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by gcongr) (by positivity)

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

/-- **Monotonicity for a smooth profile.** If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`,
then for every nonincreasing `C¹` profile `φ`, constant near `0` and vanishing on `[1, ∞)`,
`s ↦ e^{Λs} s⁻ᵏ ∫ φ(|y - x| / s) d‖V‖` is non-decreasing on `(0, ρ₀)`. -/
private theorem monotoneOn_exp_mul_integral [IsFiniteMeasureOnCompacts V]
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

/-! ### Passing to the balls -/

/-- **The monotonicity of the mass ratio, in real form.** -/
private theorem monotoneOn_exp_mul_toReal_weight [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun s ↦ exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal))
      (Ioo 0 ρ₀) := by
  -- The profile integrals converge to the masses of the balls.
  have hlim (s : ℝ) (hs : s ∈ Ioo 0 ρ₀) : Tendsto (fun n ↦ exp (Λ * s) *
      (s ^ (-(k : ℤ)) * ∫ y, ballProfile n (‖y - x‖ / s) ∂weight V)) atTop
      (𝓝 (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
    have hfin : weight V (ball x s) ≠ ∞ := (measure_mono ball_subset_closedBall).trans_lt
      (weight_lt_top_of_isCompact (isCompact_closedBall x s)
        ((closedBall_subset_ball hs.2).trans hW)) |>.ne
    rw [← measureReal_def, ← integral_indicator_one measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence ((ball x s).indicator 1)
      (fun n ↦ ((contDiff_ballProfile n).continuous.comp
        ((continuous_id.sub continuous_const).norm.div_const s)).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const hfin))
      (fun n ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · by_cases hy : y ∈ ball x s
      · rw [indicator_of_mem hy, Pi.one_apply, Real.norm_of_nonneg (ballProfile_nonneg _ _)]
        exact ballProfile_le_one _ _
      · rw [mem_ball, dist_eq_norm, not_lt] at hy
        rw [ballProfile_of_one_le n ((one_le_div hs.1).2 hy), norm_zero]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · convert tendsto_ballProfile (‖y - x‖ / s) using 2
      simp only [indicator, mem_ball, dist_eq_norm, mem_Iio, div_lt_one hs.1, Pi.one_apply]
  intro a ha b hb hab
  exact le_of_tendsto_of_tendsto' (hlim a ha) (hlim b hb) fun n ↦
    monotoneOn_exp_mul_integral hV hW hδ (contDiff_ballProfile n) (ballProfile_eventuallyEq n)
      (fun _ ↦ ballProfile_of_one_le n) (antitone_ballProfile n) ha hb hab

/-- On the balls `B_t(x) ⊆ W`, the bound `‖δV‖ ≤ Λ ‖V‖` makes the restriction of `V` to `B_ρ₀(x)`
a varifold of locally bounded first variation. -/
private theorem hasLocallyBoundedFirstVariation_restrictOpens_ball [IsFiniteMeasureOnCompacts V]
    {W' : Opens E} (hW' : (W' : Set E) = ball x ρ₀) (h : W' ≤ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    HasLocallyBoundedFirstVariation (restrictOpens V h) := by
  have hW : ball x ρ₀ ⊆ W := hW' ▸ SetLike.coe_subset_coe.2 h
  rw [hasLocallyBoundedFirstVariation_iff]
  intro U _ _ hUW
  rw [hW'] at hUW
  obtain ⟨r, hr, hUr⟩ := exists_lt_subset_ball isClosed_closure hUW
  rcases le_or_gt ρ₀ 0 with hρ₀ | hρ₀
  · rw [subset_empty_iff.1 (subset_closure.trans (hUW.trans (ball_eq_empty.2 hρ₀).subset)),
      firstVariationMass_empty]
    exact ENNReal.zero_ne_top
  set t := max r (ρ₀ / 2)
  have ht : t ∈ Ioo 0 ρ₀ := ⟨lt_max_of_lt_right (half_pos hρ₀), max_lt hr (half_lt_self hρ₀)⟩
  rw [firstVariationMass_restrictOpens]
  refine ne_top_of_le_ne_top ?_ ((firstVariationMass_mono (inter_subset_left.trans
    (subset_closure.trans (hUr.trans (ball_subset_ball (le_max_left r _)))))).trans (hδ t ht))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top ((measure_mono ball_subset_closedBall).trans_lt
    (weight_lt_top_of_isCompact (isCompact_closedBall x t)
      ((closedBall_subset_ball ht.2).trans hW))).ne

/-- The density ratio of the weight at a radius `s > 0`, multiplied by `e^{Λs}`, in terms of the
real mass ratio, when the closed ball of radius `s` about `x` lies in `W`. -/
private theorem ofReal_exp_mul_densityRatio_eq [IsFiniteMeasureOnCompacts V] {s : ℝ} (hs : 0 < s)
    (hsW : closedBall x s ⊆ W) :
    ENNReal.ofReal (exp (Λ * s)) * (weight V).densityRatio k x s =
      ENNReal.ofReal (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal)) /
        TauCeti.unitBallVolume k := by
  have hfin : weight V (ball x s) ≠ ∞ := ((measure_mono ball_subset_closedBall).trans_lt
    (weight_lt_top_of_isCompact (isCompact_closedBall x s) hsW)).ne
  rw [Measure.densityRatio_def, eball_ofReal, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_mul (zpow_nonneg hs.le _), ENNReal.ofReal_toReal hfin, zpow_neg, zpow_natCast,
    ENNReal.ofReal_inv_of_pos (pow_pos hs k), ENNReal.ofReal_pow hs.le, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (TauCeti.unitBallVolume_ne_zero k))
      (Or.inl (TauCeti.unitBallVolume_ne_top k))]
  ring

/-! ### Monotonicity of the mass ratio -/

/-- **The monotonicity formula, inequality form** (Simon, *Lectures on Geometric Measure Theory*,
40.2). Let `V` be a varifold on `W`, finite on compact sets, `x ∈ E` and `B_ρ₀(x) ⊆ W`.
If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for `0 < t < ρ₀`, then
`ρ ↦ e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem monotoneOn_exp_mul_densityRatio [IsFiniteMeasureOnCompacts V] (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun ρ ↦ ENNReal.ofReal (exp (Λ * ρ)) * (weight V).densityRatio k x ρ)
      (Ioo 0 ρ₀) := by
  -- Work with the restriction of `V` to `B_ρ₀(x)`, which has locally bounded first variation.
  obtain ⟨W', hW'⟩ : ∃ W' : Opens E, (W' : Set E) = ball x ρ₀ := ⟨⟨_, isOpen_ball⟩, rfl⟩
  have h : W' ≤ W := SetLike.coe_subset_coe.1 (by rw [hW']; exact hW)
  have hw {t : ℝ} (ht : t ≤ ρ₀) : weight (restrictOpens V h) (ball x t) = weight V (ball x t) := by
    rw [weight_restrictOpens, Measure.restrict_apply measurableSet_ball, hW',
      inter_eq_left.2 (ball_subset_ball ht)]
  have hδ' (t : ℝ) (ht : t ∈ Ioo 0 ρ₀) :
      firstVariationMass (restrictOpens V h) (ball x t) ≤
        Λ * weight (restrictOpens V h) (ball x t) := by
    rw [firstVariationMass_restrictOpens, hw ht.2.le]
    exact (firstVariationMass_mono inter_subset_left).trans (hδ t ht)
  have hmono := monotoneOn_exp_mul_toReal_weight
    (hasLocallyBoundedFirstVariation_restrictOpens_ball hW' h hδ) hW'.symm.subset hδ'
  intro a ha b hb hab
  dsimp only
  rw [ofReal_exp_mul_densityRatio_eq ha.1 ((closedBall_subset_ball ha.2).trans hW),
    ofReal_exp_mul_densityRatio_eq hb.1 ((closedBall_subset_ball hb.2).trans hW)]
  refine ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal ?_) _
  simpa only [hw ha.2.le, hw hb.2.le] using hmono ha hb hab

/-- **The density is bounded by the mass ratios.** If `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for
`0 < t < ρ₀`, with `B_ρ₀(x) ⊆ W`, then `Θ^{*k}(‖V‖, x) ≤ e^{Λρ} ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every
`0 < ρ < ρ₀`. -/
theorem upperDensity_le_exp_mul_densityRatio [IsFiniteMeasureOnCompacts V] (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤ ENNReal.ofReal (exp (Λ * ρ)) * (weight V).densityRatio k x ρ := by
  rw [Measure.upperDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ.1] with σ hσ
  calc (weight V).densityRatio k x σ
      ≤ ENNReal.ofReal (exp (Λ * σ)) * (weight V).densityRatio k x σ :=
        le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
          (one_le_exp (mul_nonneg Λ.coe_nonneg hσ.1.le)))
    _ ≤ _ := monotoneOn_exp_mul_densityRatio hW hδ ⟨hσ.1, hσ.2.trans hρ.2⟩ hρ hσ.2.le

/-- Near a point `x ∈ W` at which `‖δV‖ ≤ Λ ‖V‖` on all small balls, the bound holds on the balls
of radius below some `ρ₀ > 0` with `B_ρ₀(x) ⊆ W`. -/
private theorem exists_pos_ball_subset_forall_firstVariationMass_le (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    ∃ ρ₀ > 0, ball x ρ₀ ⊆ W ∧
      ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t) := by
  obtain ⟨u, hu, hut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hδ
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact ⟨min u ε, lt_min hu hε, (ball_subset_ball (min_le_right _ _)).trans hεW,
    fun t ht ↦ hut ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩

/-- **Existence of the density** (Simon, *Lectures on Geometric Measure Theory*, 40.5).
If `x ∈ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small `t > 0`, then the `k`-dimensional
density `Θ^k(‖V‖, x)` of the weight exists; it is finite by `Euclidean.upperDensity_lt_top`. -/
theorem hasDensity_upperDensity [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    (weight V).HasDensity k x ((weight V).upperDensity k x) := by
  obtain ⟨ρ₀, hρ₀, hW, hδ⟩ := exists_pos_ball_subset_forall_firstVariationMass_le hx hδ
  have hg := (monotoneOn_exp_mul_densityRatio (k := k) hW hδ).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.2 hρ₀) (OrderBot.bddBelow _)
  have hexp : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (exp (-(Λ * ρ)))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun ρ : ℝ ↦ ENNReal.ofReal (exp (-(Λ * ρ))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL := ENNReal.Tendsto.mul hexp (Or.inl one_ne_zero) hg (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hL
  have hd : (weight V).HasDensity k x _ := Measure.hasDensity_iff.2 <| hL.congr fun ρ ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel, exp_zero,
      ENNReal.ofReal_one, one_mul]
  rwa [hd.upperDensity_eq]

/-- **Finiteness of the density.** If `x ∈ W` and `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` for all small
`t > 0`, then `Θ^{*k}(‖V‖, x) < ∞`. -/
theorem upperDensity_lt_top [IsFiniteMeasureOnCompacts V] (hx : x ∈ W)
    (hδ : ∀ᶠ t in 𝓝[>] 0, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    (weight V).upperDensity k x < ∞ := by
  obtain ⟨ρ₀, hρ₀, hW, hδ⟩ := exists_pos_ball_subset_forall_firstVariationMass_le hx hδ
  have hρ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨half_pos hρ₀, half_lt_self hρ₀⟩
  refine (upperDensity_le_exp_mul_densityRatio hW hδ hρ).trans_lt ?_
  rw [ofReal_exp_mul_densityRatio_eq hρ.1 ((closedBall_subset_ball hρ.2).trans hW)]
  exact ENNReal.div_lt_top ENNReal.ofReal_ne_top (TauCeti.unitBallVolume_ne_zero k)

/-! ### Stationary varifolds -/

/-- **Monotonicity for stationary varifolds** (the case `Λ = 0` of Simon, *Lectures on Geometric
Measure Theory*, 40.2). If `V` is stationary in `W` and `B_ρ₀(x) ⊆ W`, then the mass ratio
`ρ ↦ ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` is non-decreasing on `(0, ρ₀)`. -/
theorem IsStationary.monotoneOn_densityRatio [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hW : ball x ρ₀ ⊆ W) : MonotoneOn ((weight V).densityRatio k x) (Ioo 0 ρ₀) := by
  simpa using monotoneOn_exp_mul_densityRatio (Λ := 0) hW fun t _ ↦ by
    simp [hV.firstVariationMass_eq_zero]

/-- **The density of a stationary varifold exists** at every point of `W`. -/
theorem IsStationary.hasDensity_upperDensity [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hx : x ∈ W) : (weight V).HasDensity k x ((weight V).upperDensity k x) :=
  Euclidean.hasDensity_upperDensity (Λ := 0) hx (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

/-- **The density of a stationary varifold is finite** at every point of `W`. -/
theorem IsStationary.upperDensity_lt_top [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hx : x ∈ W) : (weight V).upperDensity k x < ∞ :=
  Euclidean.upperDensity_lt_top (Λ := 0) hx (Eventually.of_forall fun t ↦ by
    simp [hV.firstVariationMass_eq_zero])

end Euclidean
