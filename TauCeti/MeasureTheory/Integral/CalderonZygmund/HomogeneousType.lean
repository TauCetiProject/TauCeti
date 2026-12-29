/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.Haar

/-!
# Calderón–Zygmund operators on spaces of homogeneous type

`HasMeasureStandardKernel` is the ball-volume version of `HasStandardKernel`. In the
setting of Coifman and Weiss (*Analyse harmonique non-commutative sur certains espaces
homogènes*, Chapter III), bounded closed sets need not be compact. We require the kernel
representation outside bounded closed sets carrying the input, and prove absolute
convergence there from the kernel estimates.

On a finite-dimensional real inner product space the two formulations agree after
rescaling the constant by the volume of the unit ball. The ball-volume formulation
uses exponents at most one, so a larger exponent can first be reduced to one.
-/

public section

open MeasureTheory Metric
open scoped NNReal

namespace TauCeti

/-- A Calderón–Zygmund operator on functions valued in a complex Banach space `F`, with
scalar kernel `K` in the ball-volume normalization.
The kernel estimates concern only distinct points. The representation is required almost
everywhere outside each bounded closed set carrying the input. -/
structure HasMeasureStandardKernel {X F : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : Lp F 2 μ →L[ℂ] Lp F 2 μ) (K : X → X → ℂ) (C : ℝ≥0) (δ : ℝ) : Prop extends
    IsMeasureStandardKernel K μ C δ where
  /-- The Hölder exponent is at most one. -/
  exponent_le_one : δ ≤ 1
  /-- Off a bounded closed set carrying the input, the operator acts by integration. -/
  ae_apply_eq_integral : ∀ (f : Lp F 2 μ) (s : Set X), Bornology.IsBounded s → IsClosed s →
    (∀ᵐ x ∂μ, x ∉ s → f x = 0) → ∀ᵐ x ∂μ, x ∉ s → T f x = ∫ y, K x y • f y ∂μ

namespace HasMeasureStandardKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {T : Lp F 2 μ →L[ℂ] Lp F 2 μ} {K : X → X → ℂ} {C : ℝ≥0} {δ : ℝ}

/-- Increase the kernel constant while retaining the same representation. -/
theorem mono (h : HasMeasureStandardKernel T K C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    HasMeasureStandardKernel T K C' δ :=
  ⟨h.toIsMeasureStandardKernel.mono hC, h.exponent_le_one, h.ae_apply_eq_integral⟩

/-- Lower the exponent to a common positive lower bound for a family of operators. -/
theorem mono_exponent (h : HasMeasureStandardKernel T K C δ) {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : HasMeasureStandardKernel T K C δ' :=
  ⟨h.toIsMeasureStandardKernel.mono_exponent hδ' hle, hle.trans h.exponent_le_one,
    h.ae_apply_eq_integral⟩

end HasMeasureStandardKernel

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)} {K : V → V → ℂ}
  {C : ℝ≥0} {δ : ℝ}

/-- **The Euclidean class.** A ball-volume Calderón–Zygmund operator is exactly a
classical one with constant divided by the volume of the unit ball and exponent at most one. -/
theorem hasMeasureStandardKernel_volume_iff :
    HasMeasureStandardKernel T K C δ ↔
      HasStandardKernel T K (C / (volume (ball (0 : V) 1)).toNNReal) δ ∧ δ ≤ 1 := by
  constructor
  · intro h
    exact ⟨⟨isMeasureStandardKernel_addHaar_iff.mp h.toIsMeasureStandardKernel,
      fun f s hs ↦ h.ae_apply_eq_integral f s hs.isBounded hs.isClosed⟩, h.exponent_le_one⟩
  · rintro ⟨h, hδ⟩
    exact ⟨isMeasureStandardKernel_addHaar_iff.mpr h.toIsStandardKernel, hδ,
      fun f s hs hc ↦ h.ae_apply_eq_integral f s (isCompact_iff_isClosed_bounded.2 ⟨hc, hs⟩)⟩

/-- Every classical Calderón–Zygmund operator has the ball-volume estimates, with constant
multiplied by the volume of the unit ball and exponent capped at one. -/
theorem HasStandardKernel.hasMeasureStandardKernel (h : HasStandardKernel T K C δ) :
    HasMeasureStandardKernel T K ((volume (ball (0 : V) 1)).toNNReal * C) (min δ 1) := by
  have hvol := ENNReal.toNNReal_pos (measure_ball_pos volume (0 : V) one_pos).ne'
    measure_ball_lt_top.ne
  rw [hasMeasureStandardKernel_volume_iff, mul_div_cancel_left₀ _ hvol.ne']
  exact ⟨h.mono_exponent (lt_min h.exponent_pos one_pos) (min_le_left _ _), min_le_right _ _⟩

end TauCeti
