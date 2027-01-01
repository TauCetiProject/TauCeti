/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.ComplexRotation

/-!
# The mean value property for circle-invariant weights

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let `ρ`
be a real weight on `V` with `ρ (c x) = ρ x` for all complex `c` of modulus one. The integral of an
entire function against `ρ` is its value at `0` times the total mass of `ρ`
(`Differentiable.integral_smul_eq_smul_apply_zero`). Indeed `μ` and `ρ` are invariant under the
rotations `x ↦ c x`, and the average of `g (c x)` over the circle `|c| = 1` is `g 0`.

Gaussian weights and circle-invariant convolution kernels are special cases.
-/

public section

open Function MeasureTheory Set
open scoped Real

/-- **The mean value property for circle-invariant weights.** If `ρ (c x) = ρ x` whenever `‖c‖ = 1`,
and `g` is an entire function such that `ρ • g` is integrable, then `∫ ρ • g = (∫ ρ) • g 0`. -/
theorem Differentiable.integral_smul_eq_smul_apply_zero {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V}
    [μ.IsAddHaarMeasure] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {g : V → W}
    (hg : Differentiable ℂ g) {ρ : V → ℝ} (hρ : ∀ (c : ℂ) (x : V), ‖c‖ = 1 → ρ (c • x) = ρ x)
    (hi : Integrable (fun x ↦ ρ x • g x) μ) :
    ∫ x, ρ x • g x ∂μ = (∫ x, ρ x ∂μ) • g 0 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc 0 (2 * π))) :=
    ⟨by simp [uIoc]⟩
  have hc (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  -- The rotations by all angles form a measure preserving map of the product with the angle.
  have hrot : MeasurePreserving (fun y : ℝ × V ↦ (y.1, circleMap 0 1 y.1 • y.2))
      ((volume.restrict (uIoc 0 (2 * π))).prod μ) ((volume.restrict (uIoc 0 (2 * π))).prod μ) :=
    (MeasurePreserving.id _).skew_product (g := fun θ x ↦ circleMap 0 1 θ • x)
      (by fun_prop) (.of_forall fun θ ↦ (μ.measurePreserving_smul_of_norm_eq_one (hc θ)).map_eq)
  have hint : Integrable (uncurry fun (θ : ℝ) (x : V) ↦ ρ x • g (circleMap 0 1 θ • x))
      ((volume.restrict (uIoc 0 (2 * π))).prod μ) := by
    refine (hrot.integrable_comp_of_integrable (hi.comp_snd _)).congr (.of_forall fun y ↦ ?_)
    simp only [comp_apply, uncurry, hρ _ _ (hc _)]
  have hθ (θ : ℝ) : ∫ x, ρ x • g (circleMap 0 1 θ • x) ∂μ = ∫ x, ρ x • g x ∂μ := by
    rw [← μ.integral_comp_smul_of_norm_eq_one (hc θ) fun x ↦ ρ x • g x]
    simp only [hρ _ _ (hc θ)]
  -- The mean value property on the circle through `x`.
  have hmean (x : V) : ∫ θ in (0 : ℝ)..2 * π, g (circleMap 0 1 θ • x) = (2 * π) • g 0 := by
    have hd : Differentiable ℂ fun c : ℂ ↦ g (c • x) := by fun_prop
    have h := hd.diffContOnCl.circleAverage (c := 0) (R := 1)
    rw [Real.circleAverage_def, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
    simpa using h
  have hswap := intervalIntegral_integral_swap hint
  simp only [hθ, intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul,
    hmean, smul_comm _ (2 * π), integral_smul, integral_smul_const] at hswap
  exact smul_right_injective W Real.two_pi_pos.ne' hswap
