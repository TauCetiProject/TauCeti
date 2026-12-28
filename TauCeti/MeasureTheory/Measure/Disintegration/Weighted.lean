/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Pointwise uniqueness of disintegrations into weighted laws

A measure `ρ` on a product `B × X` may be given by weights `W b : Ω → ℝ≥0∞` and maps
`Φ b : Ω → X`, parametrised by `b : B`, on a measure space `(Ω, P)`:

`∫⁻ z, H z ∂ρ = ∫⁻ b, ∫⁻ ω, W b ω * H (b, Φ b ω) ∂P ∂μ`.

The fibre of `ρ` over `b` is then the image of the weighted measure `W b • P` under `Φ b`. This
determines it for almost every `b` only. If `W b ω` and `Φ b ω` depend continuously on `b` and the
weights are dominated, the fibres depend continuously on `b`, so two such representations of the
same measure have the same fibre over every `b`.

The fibres are finite measures, so they are compared through bounded continuous functions. Unlike
`TauCeti.eq_of_continuous_lintegral_of_disintegration`, which treats regular fibres of possibly
infinite mass by compactly supported functions, this needs no local compactness: `X` may be any
pseudometrizable space, for instance an infinite-dimensional Banach space.

## Main results

* `TauCeti.lintegral_mul_comp_eq_of_disintegration`: two continuous dominated families of weighted
  laws which disintegrate the same measure agree at every parameter.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace TauCeti

variable {Ω B X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {W : B → Ω → ℝ≥0∞} {Φ : B → Ω → X}

/-- The image of `W b • P` under `Φ b`. -/
private noncomputable def fiberMeasure (P : Measure Ω) (W : B → Ω → ℝ≥0∞) (Φ : B → Ω → X) (b : B) :
    Measure X :=
  (P.withDensity (W b)).map (Φ b)

private theorem lintegral_fiberMeasure {b : B} (hW : AEMeasurable (W b) P)
    (hΦ : AEMeasurable (Φ b) P) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂fiberMeasure P W Φ b = ∫⁻ ω, W b ω * h (Φ b ω) ∂P := by
  rw [fiberMeasure,
    lintegral_map' hh.aemeasurable (hΦ.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hW (hh.comp_aemeasurable hΦ)

private theorem isFiniteMeasure_fiberMeasure {b : B} (h : ∫⁻ ω, W b ω ∂P ≠ ∞) :
    IsFiniteMeasure (fiberMeasure P W Φ b) := by
  have : IsFiniteMeasure (P.withDensity (W b)) := isFiniteMeasure_withDensity h
  unfold fiberMeasure
  infer_instance

/-- The integral of `h` over the part of `ρ` above `s`, from the integration formula. -/
private theorem lintegral_indicator_mul_eq_setLIntegral_fiberMeasure [MeasurableSpace B]
    {μ : Measure B} {ρ : Measure (B × X)} (hW : ∀ b, AEMeasurable (W b) P)
    (hΦ : ∀ b, AEMeasurable (Φ b) P)
    (hρ : ∀ H : B × X → ℝ≥0∞, Measurable H →
      ∫⁻ z, H z ∂ρ = ∫⁻ b, ∫⁻ ω, W b ω * H (b, Φ b ω) ∂P ∂μ)
    {s : Set B} (hs : MeasurableSet s) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, s.indicator 1 z.1 * h z.2 ∂ρ = ∫⁻ b in s, ∫⁻ x, h x ∂fiberMeasure P W Φ b ∂μ := by
  rw [hρ _ (by fun_prop), ← lintegral_indicator hs]
  refine lintegral_congr fun b ↦ ?_
  by_cases hb : b ∈ s <;> simp [hb, lintegral_fiberMeasure (hW b) (hΦ b) hh]

variable [TopologicalSpace B] [FirstCountableTopology B] [TopologicalSpace X] [BorelSpace X]

private theorem continuous_lintegral_fiberMeasure {g : Ω → ℝ≥0∞}
    (hW : ∀ b, AEMeasurable (W b) P) (hWg : ∀ b, ∀ᵐ ω ∂P, W b ω ≤ g ω) (hg : ∫⁻ ω, g ω ∂P ≠ ∞)
    (hWc : ∀ b, ∀ᵐ ω ∂P, ContinuousAt (W · ω) b) (hΦ : ∀ b, AEMeasurable (Φ b) P)
    (hΦc : ∀ b, ∀ᵐ ω ∂P, ContinuousAt (Φ · ω) b) (f : X →ᵇ ℝ≥0) :
    Continuous fun b ↦ ∫⁻ x, f x ∂fiberMeasure P W Φ b := by
  have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  simp only [fun b ↦ lintegral_fiberMeasure (hW b) (hΦ b) hf]
  refine continuous_lintegral_of_dominated (bound := fun ω ↦ g ω * nnDist f 0)
    (fun b ↦ (hW b).mul (hf.comp_aemeasurable (hΦ b)))
    (fun b ↦ (hWg b).mono fun ω hω ↦ mul_le_mul' hω
      (ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)))
    (by simpa only [lintegral_mul_const' _ _ ENNReal.coe_ne_top] using
      ENNReal.mul_ne_top hg ENNReal.coe_ne_top) fun b ↦ ?_
  filter_upwards [hWc b, hΦc b,
    ae_lt_top' (hW b) ((lintegral_mono_ae (hWg b)).trans_lt hg.lt_top).ne] with ω h₁ h₂ h₃
  exact ENNReal.Tendsto.mul h₁ (.inr ENNReal.coe_ne_top)
    ((ENNReal.continuous_coe.comp f.continuous).continuousAt.comp h₂) (.inr h₃.ne)

/-- **Pointwise uniqueness of weighted disintegrations.** Let the measure `ρ` on `B × X` be
disintegrated over `μ` in two ways: its fibre over `b` is the image of `W b • P` under `Φ b`, and it
is the image of `W' b • P'` under `Φ' b`. If, at each `b`, the weights and the maps are almost
surely continuous in the parameter, and each family of weights is dominated by a function of finite
integral, then the two fibres agree over every `b`, and not only over almost every `b`. No local
compactness of `B` or `X` is needed. -/
theorem lintegral_mul_comp_eq_of_disintegration {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [MeasurableSpace B] [OpensMeasurableSpace B] [HasOuterApproxClosed X] {μ : Measure B}
    [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {ρ : Measure (B × X)} {W' : B → Ω' → ℝ≥0∞} {Φ' : B → Ω' → X} {g : Ω → ℝ≥0∞} {g' : Ω' → ℝ≥0∞}
    (hW : ∀ b, AEMeasurable (W b) P) (hWg : ∀ b, ∀ᵐ ω ∂P, W b ω ≤ g ω) (hg : ∫⁻ ω, g ω ∂P ≠ ∞)
    (hWc : ∀ b, ∀ᵐ ω ∂P, ContinuousAt (W · ω) b) (hΦ : ∀ b, AEMeasurable (Φ b) P)
    (hΦc : ∀ b, ∀ᵐ ω ∂P, ContinuousAt (Φ · ω) b)
    (hW' : ∀ b, AEMeasurable (W' b) P') (hWg' : ∀ b, ∀ᵐ ω ∂P', W' b ω ≤ g' ω)
    (hg' : ∫⁻ ω, g' ω ∂P' ≠ ∞) (hWc' : ∀ b, ∀ᵐ ω ∂P', ContinuousAt (W' · ω) b)
    (hΦ' : ∀ b, AEMeasurable (Φ' b) P') (hΦc' : ∀ b, ∀ᵐ ω ∂P', ContinuousAt (Φ' · ω) b)
    (hρ : ∀ H : B × X → ℝ≥0∞, Measurable H →
      ∫⁻ z, H z ∂ρ = ∫⁻ b, ∫⁻ ω, W b ω * H (b, Φ b ω) ∂P ∂μ)
    (hρ' : ∀ H : B × X → ℝ≥0∞, Measurable H →
      ∫⁻ z, H z ∂ρ = ∫⁻ b, ∫⁻ ω, W' b ω * H (b, Φ' b ω) ∂P' ∂μ)
    (b : B) {h : X → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, W b ω * h (Φ b ω) ∂P = ∫⁻ ω, W' b ω * h (Φ' b ω) ∂P' := by
  have (b : B) : IsFiniteMeasure (fiberMeasure P W Φ b) :=
    isFiniteMeasure_fiberMeasure ((lintegral_mono_ae (hWg b)).trans_lt hg.lt_top).ne
  have (b : B) : IsFiniteMeasure (fiberMeasure P' W' Φ' b) :=
    isFiniteMeasure_fiberMeasure ((lintegral_mono_ae (hWg' b)).trans_lt hg'.lt_top).ne
  have key : fiberMeasure P W Φ b = fiberMeasure P' W' Φ' b := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hf : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    have hc := continuous_lintegral_fiberMeasure hW hWg hg hWc hΦ hΦc f
    have hc' := continuous_lintegral_fiberMeasure hW' hWg' hg' hWc' hΦ' hΦc' f
    refine congrFun (Measure.eq_of_ae_eq (μ := μ) (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      hc.measurable hc'.measurable fun s hs _ ↦ ?_) hc hc') b
    rw [← lintegral_indicator_mul_eq_setLIntegral_fiberMeasure hW hΦ hρ hs hf,
      lintegral_indicator_mul_eq_setLIntegral_fiberMeasure hW' hΦ' hρ' hs hf]
  rw [← lintegral_fiberMeasure (hW b) (hΦ b) hh, key, lintegral_fiberMeasure (hW' b) (hΦ' b) hh]

end TauCeti
