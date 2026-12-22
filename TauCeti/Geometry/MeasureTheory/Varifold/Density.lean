/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Restrict
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Basic
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Identity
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
varifold exists and is finite at every point of `W`, and is bounded by every mass ratio
`‖V‖(B_ρ(x)) / (ω_k ρᵏ)` with `B_ρ₀(x) ⊆ W` and `0 < ρ < ρ₀`
(`Euclidean.IsStationary.upperDensity_le_densityRatio`).

The statement for the balls drops the nonnegative normal term from
`Euclidean.exp_mul_add_integral_le_of_firstVariationMass_le`.

The file also proves the analogous statement for a smooth profile `φ`, by testing the first
variation with the radial cut-off fields `X_ρ(y) = φ(|y - x| / ρ) (y - x)` of
`Euclidean.radialCutoffField`. The weighted monotonicity identity
`Euclidean.hasDerivAt_zpow_neg_mul_integral_comp_norm_sub_div_mul` differentiates
`ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` in `ρ`; for a nonincreasing profile `φ` its normal-part term is
nonnegative, and the bound on `‖δV‖`, transferred from balls to radial profiles by the layer-cake
formula (`TauCeti.lintegral_ofReal_comp_dist_le_mul`), controls `δV(X_ρ)`.

## Main results

* `Euclidean.monotoneOn_exp_mul_zpow_neg_mul_integral_comp_norm_sub_div`: the monotonicity of
  `e^{Λρ} ρ⁻ᵏ ∫ φ(|y - x| / ρ) d‖V‖` for a smooth nonincreasing profile `φ`.
* `Euclidean.monotoneOn_exp_mul_densityRatio`: the monotonicity of `e^{Λρ} ρ⁻ᵏ ‖V‖(B_ρ(x))`.
* `Euclidean.hasDensity_upperDensity`, `Euclidean.upperDensity_lt_top`: the density of the weight
  exists and is finite at a point of `W` where `‖δV‖ ≤ Λ ‖V‖` on all small balls.
* `Euclidean.IsStationary.hasDensity_upperDensity`: the density of a stationary varifold exists
  at every point of `W`.
* `Euclidean.IsStationary.upperDensity_le_densityRatio`: the density of a stationary varifold is
  at most each of its mass ratios on balls in `W`.
* `Euclidean.IsStationary.hasDensity_weight`: for a stationary varifold the density
  `Θᵏ(‖V‖, x)` exists and
  `ω_k Θᵏ(‖V‖, x) = ρ⁻ᵏ ‖V‖(B_ρ(x)) - ∫_{r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV`, by letting the inner
  radius of `Euclidean.IsStationary.monotonicity_identity` decrease to `0`.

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

/-! ### The first variation of a radial cut-off field -/

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E} {V : Measure (W × grassmannian ℝ E k)}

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

/-! ### Passing to the density ratio -/

/-- **The monotonicity of the mass ratio, in real form**: the case of
`Euclidean.exp_mul_add_integral_le_of_firstVariationMass_le` in which the nonnegative normal term
is dropped. -/
private theorem monotoneOn_exp_mul_toReal_weight [IsFiniteMeasureOnCompacts V]
    (hV : HasLocallyBoundedFirstVariation V) (hW : ball x ρ₀ ⊆ W)
    (hδ : ∀ t ∈ Ioo 0 ρ₀, firstVariationMass V (ball x t) ≤ Λ * weight V (ball x t)) :
    MonotoneOn (fun s ↦ exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal))
      (Ioo 0 ρ₀) := fun _ ha _ hb hab ↦
  (le_add_of_nonneg_right (integral_nonneg fun _ ↦ by positivity)).trans
    (exp_mul_add_integral_le_of_firstVariationMass_le hV ha.1 hab
      ((closedBall_subset_ball hb.2).trans hW) fun t ht ↦
        hδ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)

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
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (weight_ball_ne_top ((closedBall_subset_ball ht.2).trans hW))

/-- The density ratio of the weight at a radius `s > 0`, multiplied by `e^{Λs}`, in terms of the
real mass ratio, when the closed ball of radius `s` about `x` lies in `W`. -/
private theorem ofReal_exp_mul_densityRatio_eq [IsFiniteMeasureOnCompacts V] {s : ℝ} (hs : 0 < s)
    (hsW : closedBall x s ⊆ W) :
    ENNReal.ofReal (exp (Λ * s)) * (weight V).densityRatio k x s =
      ENNReal.ofReal (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal)) /
        TauCeti.unitBallVolume k := by
  -- Clear `toReal` and the negative power on the right.
  have hR : ENNReal.ofReal (exp (Λ * s) * (s ^ (-(k : ℤ)) * (weight V (ball x s)).toReal)) =
      ENNReal.ofReal (exp (Λ * s)) * ((ENNReal.ofReal s ^ k)⁻¹ * weight V (ball x s)) := by
    rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul (zpow_nonneg hs.le _),
      ENNReal.ofReal_toReal (weight_ball_ne_top hsW), zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hs k), ENNReal.ofReal_pow hs.le]
  -- Write both sides as products of inverses.
  rw [hR, Measure.densityRatio_eq_measure_ball_div]
  simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (TauCeti.unitBallVolume_ne_zero k))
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

/-- **The density of a stationary varifold is bounded by its mass ratios.** If `V` is stationary
in `W` and `B_ρ₀(x) ⊆ W`, then `Θ^{*k}(‖V‖, x) ≤ ‖V‖(B_ρ(x)) / (ω_k ρᵏ)` for every
`0 < ρ < ρ₀`. -/
theorem IsStationary.upperDensity_le_densityRatio [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hW : ball x ρ₀ ⊆ W) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) :
    (weight V).upperDensity k x ≤ (weight V).densityRatio k x ρ := by
  simpa using upperDensity_le_exp_mul_densityRatio (Λ := 0) hW (fun t _ ↦ by
    simp [hV.firstVariationMass_eq_zero]) hρ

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

/-! ### The density of a stationary varifold through the monotonicity identity -/

section

open TauCeti

variable {σ ρ : ℝ}

/-- The annuli `{σ ≤ r < ρ}` exhaust the punctured ball as `σ` decreases to `0`. -/
private theorem aecover_annulus {ι : Type*} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l (𝓝 0)) :
    AECover (V.restrict {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}) l
      fun i ↦ {p | u i ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} := by
  have hr : Measurable fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ := by fun_prop
  refine ⟨?_, fun i ↦ (measurableSet_le measurable_const hr).inter
    (measurableSet_lt hr measurable_const)⟩
  filter_upwards [ae_restrict_mem ((measurableSet_lt measurable_const hr).inter
    (measurableSet_lt hr measurable_const))] with p hp
  filter_upwards [hu.eventually (Iio_mem_nhds hp.1)] with i hi
  exact ⟨le_of_lt hi, hp.2⟩

/-- For a positive inner radius, integrating over the annulus against the restriction of `V` to the
punctured ball is integrating against `V`. -/
private theorem restrict_restrict_annulus (hσ : 0 < σ) :
    (V.restrict {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}).restrict
      {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} =
      V.restrict {p | σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} := by
  have hr : Measurable fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ := by fun_prop
  have hS : MeasurableSet {p : W × grassmannian ℝ E k |
      σ ≤ ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)
  rw [Measure.restrict_restrict hS]
  congr 1
  exact inter_eq_left.2 fun p hp ↦ ⟨hσ.trans_le hp.1, hp.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The integrand `r⁻ᵏ⁻² |P^⊥(y - x)|²` vanishes on the pairs in the ball `{r < ρ}` outside the
punctured ball, where `r = 0`. -/
private theorem zpow_mul_norm_sub_apply_sq_eq_zero {p : W × grassmannian ℝ E k}
    (hp : p ∈ {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ} \
      {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}) :
    ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) * ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 = 0 := by
  have h0 : ‖(p.1 : E) - x‖ = 0 :=
    le_antisymm (not_lt.1 fun h ↦ hp.2 ⟨h, hp.1⟩) (norm_nonneg _)
  simp only [norm_eq_zero.1 h0, map_zero, sub_zero, norm_zero]
  simp

/-- For a stationary varifold, `r⁻ᵏ⁻² |P^⊥(y - x)|²` is integrable over a ball whose closure lies in
`W`. -/
theorem IsStationary.integrableOn_zpow_mul_norm_sub_apply_sq [IsFiniteMeasureOnCompacts V]
    (hV : IsStationary V) (hρW : closedBall x ρ ⊆ W) :
    IntegrableOn (fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2) {p | ‖(p.1 : E) - x‖ < ρ} V := by
  have hr : Measurable fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ := by fun_prop
  rcases le_or_gt ρ 0 with hρ | hρ
  · have : {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ} = ∅ :=
      eq_empty_of_forall_notMem fun p hp ↦ (hρ.trans (norm_nonneg ((p.1 : E) - x))).not_gt hp
    simp [this]
  -- The annuli with inner radii `ρ / (n + 1)` have integrals bounded by the mass ratio.
  have hu : Tendsto (fun n : ℕ ↦ ρ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ
  have hu0 (n : ℕ) : 0 < ρ * (1 / ((n : ℝ) + 1)) := by positivity
  have huρ (n : ℕ) : ρ * (1 / ((n : ℝ) + 1)) ≤ ρ :=
    mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).2 (by simp))
  have hi := (aecover_annulus (V := V) (x := x) (ρ := ρ)
    hu).integrable_of_integral_bounded_of_nonneg_ae (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ))
    (f := fun p ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
      ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2)
    (fun n ↦ by
      rw [IntegrableOn, restrict_restrict_annulus (hu0 n)]
      exact Euclidean.integrableOn_zpow_mul_norm_sub_apply_sq (hu0 n) hρW)
    (ae_of_all _ fun p ↦ by positivity) (Eventually.of_forall fun n ↦ by
      rw [restrict_restrict_annulus (hu0 n), ← hV.monotonicity_identity (hu0 n) (huρ n) hρW]
      exact sub_le_self _ (by positivity))
  exact IntegrableOn.of_forall_sdiff_eq_zero hi (measurableSet_lt hr measurable_const)
    fun p hp ↦ zpow_mul_norm_sub_apply_sq_eq_zero hp

/-- **The density of a stationary varifold.** Let `V` be stationary in `W` and the closed ball of
radius `ρ > 0` about `x` in `W`. Then the density `Θᵏ(‖V‖, x)` exists, and

`ω_k Θᵏ(‖V‖, x) = ρ⁻ᵏ ‖V‖(B_ρ(x)) - ∫_{r < ρ} r⁻ᵏ⁻² |P^⊥(y - x)|² dV(y, P)`

(Simon, *Lectures on Geometric Measure Theory*, 40.3). -/
theorem IsStationary.hasDensity_weight [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hρ : 0 < ρ) (hρW : closedBall x ρ ⊆ W) :
    (weight V).HasDensity k x (ENNReal.ofReal (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ) -
      ∫ p in {p | ‖(p.1 : E) - x‖ < ρ}, ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
        ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V) / unitBallVolume k) := by
  have hr : Measurable fun p : W × grassmannian ℝ E k ↦ ‖(p.1 : E) - x‖ := by fun_prop
  set F : W × grassmannian ℝ E k → ℝ := fun p ↦ ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
    ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2
  have hpunct : ∫ p in {p | ‖(p.1 : E) - x‖ < ρ}, F p ∂V =
      ∫ p in {p | 0 < ‖(p.1 : E) - x‖ ∧ ‖(p.1 : E) - x‖ < ρ}, F p ∂V :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_lt hr measurable_const)
      (fun p hp ↦ hp.2) fun p hp ↦ zpow_mul_norm_sub_apply_sq_eq_zero hp
  -- The annular integrals converge to the integral over the ball.
  have hlim := (aecover_annulus (V := V) (x := x) (ρ := ρ) (l := 𝓝[>] 0) (u := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds)).integral_tendsto_of_countably_generated
    ((hV.integrableOn_zpow_mul_norm_sub_apply_sq hρW).mono_set fun p hp ↦ hp.2)
  rw [← hpunct] at hlim
  have hlim' := ENNReal.tendsto_ofReal (hlim.const_sub
    (ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)))
  rw [Measure.hasDensity_iff]
  refine (ENNReal.Tendsto.div_const hlim' (Or.inr (unitBallVolume_ne_zero k))).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hρ] with s hs
  have hω : 0 < (unitBallVolume k).toReal :=
    ENNReal.toReal_pos (unitBallVolume_ne_zero k) (unitBallVolume_ne_top k)
  rw [id, restrict_restrict_annulus hs.1, ← hV.monotonicity_identity hs.1 hs.2 hρW, sub_sub_cancel,
    ← ENNReal.ofReal_toReal (unitBallVolume_ne_top k), ← ENNReal.ofReal_div_of_pos hω,
    Measure.densityRatio_eq_ofReal k (weight_ball_ne_top
      ((closedBall_subset_closedBall hs.2).trans hρW)), zpow_neg, zpow_natCast]
  congr 1
  ring

end

end Euclidean
