/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection

/-!
# Testing conditional positivity with bounded continuous functions

For a real integrable random variable `Y` and a measurable observation `X` in a
pseudometrizable Borel space, assume the restriction of the measure to `σ(X)` is σ-finite.
Then `E[Y | X] ≥ 0` almost everywhere if and only if
`E[g(X) Y] ≥ 0` for every nonnegative bounded continuous `g`. This lets an identity
available only for continuous tests give a sign on every event determined by `X`.

The approximation uses `Integrable.exists_boundedContinuous_integral_sub_le` for the
pushforward of `‖Y‖ dμ` by `X`. This measure is finite even when `μ` is infinite.
-/

public section

open BoundedContinuousFunction Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {X : Ω → E} {Y : Ω → ℝ}

/-- If all nonnegative bounded continuous functions of `X` pair nonnegatively with `Y`, then
the integral of `Y` over every event `{X ∈ s}` with `s` Borel is nonnegative. -/
theorem Integrable.setIntegral_preimage_nonneg_of_forall_integral_mul_nonneg
    (hY : Integrable Y μ) (hX : Measurable X)
    (h : ∀ g : E →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ ω, g (X ω) * Y ω ∂μ)
    {s : Set E} (hs : MeasurableSet s) : 0 ≤ ∫ ω in X ⁻¹' s, Y ω ∂μ := by
  let ν := μ.withDensity fun ω ↦ ‖Y ω‖ₑ
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hY.hasFiniteIntegral.ne
  let f := s.indicator fun _ ↦ (1 : ℝ)
  have hf : Integrable f (ν.map X) := (integrable_const _).indicator hs
  have hfY : (fun ω ↦ f (X ω) * Y ω) = (X ⁻¹' s).indicator Y := by
    funext ω
    simp only [f, ← indicator_comp_right, ← indicator_mul_left, Function.comp_apply, one_mul]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le hε
  -- Taking the absolute value preserves continuity and can only improve the approximation.
  have hpos := h g.normComp fun x ↦ by simp [coe_normComp]
  simp only [coe_normComp, Function.comp_apply] at hpos
  have hgY := hY.bdd_mul (g.continuous.norm.measurable.comp hX).aestronglyMeasurable
    (.of_forall fun ω ↦ (norm_norm _).trans_le (g.norm_coe_le_norm (X ω)))
  simp only [Function.comp_def] at hgY
  have hfg : ∫ x, ‖f x - ‖g x‖‖ ∂ν.map X ≤ ε := by
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hf.sub hgi).norm (.of_forall fun x ↦ ?_)) hg
    have hx : 0 ≤ f x := indicator_nonneg (by simp) _
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hx] using
      abs_abs_sub_abs_le_abs_sub (f x) (g x)
  -- Pull the error back to the original space, where it bounds the pairing error.
  rw [integral_map hX.aemeasurable (hf.sub' hgi.norm).norm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hY.aestronglyMeasurable.eNorm
      (.of_forall fun _ ↦ eNorm_lt_top)] at hfg
  refine hpos.trans (sub_le_iff_le_add'.1 ?_)
  rw [← integral_indicator (hs.preimage hX), ← hfY, ← integral_sub hgY
    (hfY.symm ▸ hY.indicator (hs.preimage hX))]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← sub_mul, norm_mul]
  simpa only [norm_sub_rev, smul_eq_mul, toReal_eNorm, mul_comm] using hfg

/-- Conditional nonnegativity given `X` is equivalent to nonnegative pairings with every
nonnegative bounded continuous function of `X`. -/
theorem Integrable.condExp_comap_nonneg_iff (hY : Integrable Y μ) (hX : Measurable X)
    [SigmaFinite (μ.trim hX.comap_le)] :
    0 ≤ᵐ[μ] μ[Y | MeasurableSpace.comap X inferInstance] ↔
      ∀ g : E →ᵇ ℝ, (∀ x, 0 ≤ g x) → 0 ≤ ∫ ω, g (X ω) * Y ω ∂μ := by
  constructor
  · intro h g hg
    have hm := (g.continuous.measurable.comp (comap_measurable X)).stronglyMeasurable
    have hi := hY.bdd_mul (g.continuous.measurable.comp hX).aestronglyMeasurable
      (.of_forall fun ω ↦ g.norm_coe_le_norm (X ω))
    have he := integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hm hi hY)
    simp only [Pi.mul_def, Function.comp_def] at he
    rw [← integral_condExp hX.comap_le, he]
    exact integral_nonneg_of_ae (h.mono fun ω hω ↦ mul_nonneg (hg _) hω)
  · intro h
    refine TauCeti.ae_nonneg_of_forall_setIntegral_nonneg_of_aestronglyMeasurable
      hX.comap_le integrable_condExp stronglyMeasurable_condExp.aestronglyMeasurable
      fun s hs _ ↦ ?_
    rw [setIntegral_condExp hX.comap_le hY hs]
    obtain ⟨t, ht, rfl⟩ := hs
    exact hY.setIntegral_preimage_nonneg_of_forall_integral_mul_nonneg hX h ht

end MeasureTheory
