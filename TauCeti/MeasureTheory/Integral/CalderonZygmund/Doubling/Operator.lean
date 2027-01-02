/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.Haar
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Adjoint

/-!
# Calderón–Zygmund operators on spaces of homogeneous type

`HasMeasureStandardKernel` is the ball-volume version of `HasStandardKernel`. In the
setting of Coifman and Weiss (*Analyse harmonique non-commutative sur certains espaces
homogènes*, Chapter III), bounded closed sets need not be compact. We require the kernel
representation outside bounded closed sets carrying the input. When open sets are
measurable and `μ` is doubling and locally finite, absolute convergence there follows from
`TauCeti.IsMeasureStandardKernel.integrable_smul_of_isBounded`. More generally, it suffices
that balls have finite measure and nonempty open sets have positive measure.

The identity and zero operators have zero kernel. The class is closed under scalar
multiplication and, under the above convergence hypotheses, addition and subtraction.
For Hilbert space coefficients and a locally finite doubling measure with measurable open
sets, `HasMeasureStandardKernel.adjoint` gives the adjoint with conjugate transposed kernel.

On a finite-dimensional real inner product space the two formulations agree after
rescaling the constant by the volume of the unit ball. The ball-volume formulation
uses exponents at most one, so a larger exponent can first be reduced to one.
-/

public section

open MeasureTheory Metric
open scoped NNReal ENNReal

namespace TauCeti

/-- A Calderón–Zygmund operator on functions valued in a complex Banach space `F`, with
scalar kernel `K` in the ball-volume normalization.
The kernel estimates concern only distinct points. The representation is required almost
everywhere outside each bounded closed set carrying the input. Doubling and local finiteness
are separate hypotheses, used to guarantee absolute convergence. -/
structure HasMeasureStandardKernel {X F : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : Lp F 2 μ →L[ℂ] Lp F 2 μ) (K : X → X → ℂ) (C : ℝ≥0) (δ : ℝ) : Prop extends
    IsMeasureStandardKernel K μ C δ where
  /-- The Hölder exponent is at most one. -/
  exponent_le_one : δ ≤ 1
  /-- Off a bounded closed set carrying the input, the operator acts by integration. -/
  ae_apply_eq_integral : ∀ (f : Lp F 2 μ) (s : Set X), Bornology.IsBounded s → IsClosed s →
    (∀ᵐ x ∂μ, x ∉ s → f x = 0) → ∀ᵐ x ∂μ, x ∉ s → T f x = ∫ y, K x y • f y ∂μ

section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The identity has zero kernel for every admissible exponent. -/
theorem hasMeasureStandardKernel_id (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    HasMeasureStandardKernel (ContinuousLinearMap.id ℂ (Lp F 2 μ)) 0 C δ where
  toIsMeasureStandardKernel := .zero μ C hδ
  exponent_le_one := hδ₁
  ae_apply_eq_integral f s _ _ hf := by
    filter_upwards [hf] with x hx hxs
    simp [hx hxs]

/-- The zero operator has zero kernel for every admissible exponent. -/
theorem hasMeasureStandardKernel_zero (C : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    HasMeasureStandardKernel (0 : Lp F 2 μ →L[ℂ] Lp F 2 μ) 0 C δ where
  toIsMeasureStandardKernel := .zero μ C hδ
  exponent_le_one := hδ₁
  ae_apply_eq_integral f s _ _ _ := by
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx _
    simpa using hx

namespace HasMeasureStandardKernel

variable {T : Lp F 2 μ →L[ℂ] Lp F 2 μ} {K : X → X → ℂ} {C : ℝ≥0} {δ : ℝ}

/-- Changing the diagonal of the kernel preserves the operator representation, even when
the measure has atoms. -/
theorem congr (h : HasMeasureStandardKernel T K C δ) {K' : X → X → ℂ}
    (hK : ∀ x y, x ≠ y → K x y = K' x y) : HasMeasureStandardKernel T K' C δ where
  toIsMeasureStandardKernel := h.toIsMeasureStandardKernel.congr hK
  exponent_le_one := h.exponent_le_one
  ae_apply_eq_integral f s hs hc hf := by
    filter_upwards [h.ae_apply_eq_integral f s hs hc hf] with x hx hxs
    refine (hx hxs).trans (integral_congr_ae ?_)
    filter_upwards [hf] with y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp [hy hxs]
    · rw [hK x y hxy]

/-- Increase the kernel constant while retaining the same representation. -/
theorem mono (h : HasMeasureStandardKernel T K C δ) {C' : ℝ≥0} (hC : C ≤ C') :
    HasMeasureStandardKernel T K C' δ :=
  ⟨h.toIsMeasureStandardKernel.mono hC, h.exponent_le_one, h.ae_apply_eq_integral⟩

/-- Lower the exponent to any `0 < δ' ≤ δ` with the same constant and representation. -/
theorem mono_exponent (h : HasMeasureStandardKernel T K C δ) {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ δ) : HasMeasureStandardKernel T K C δ' :=
  ⟨h.toIsMeasureStandardKernel.mono_exponent hδ' hle, hle.trans h.exponent_le_one,
    h.ae_apply_eq_integral⟩

/-- Scaling the operator and kernel by `c` multiplies the kernel constant by `‖c‖`. -/
theorem smul (h : HasMeasureStandardKernel T K C δ) (c : ℂ) :
    HasMeasureStandardKernel (c • T) (c • K) (‖c‖₊ * C) δ where
  toIsMeasureStandardKernel := h.toIsMeasureStandardKernel.smul c
  exponent_le_one := h.exponent_le_one
  ae_apply_eq_integral f s hs hc hf := by
    filter_upwards [h.ae_apply_eq_integral f s hs hc hf, Lp.coeFn_smul c (T f)] with x hx hsmul hxs
    rw [smul_apply, hsmul, Pi.smul_apply, hx hxs, ← integral_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Negating the operator negates its kernel and preserves the constant. -/
theorem neg (h : HasMeasureStandardKernel T K C δ) : HasMeasureStandardKernel (-T) (-K) C δ := by
  have h' := h.smul (-1)
  rwa [neg_one_smul ℂ T, neg_one_smul ℂ K, nnNorm_neg, nnNorm_one, one_mul] at h'

variable [OpensMeasurableSpace X] {T₁ T₂ : Lp F 2 μ →L[ℂ] Lp F 2 μ}
  {K₁ K₂ : X → X → ℂ} {C₁ C₂ : ℝ≥0}

/-- Operators with the same exponent add with the sum of their kernel constants. -/
theorem add (h₁ : HasMeasureStandardKernel T₁ K₁ C₁ δ) (h₂ : HasMeasureStandardKernel T₂ K₂ C₂ δ)
    (hμ : μ ≠ 0 → μ.IsOpenPosMeasure) (hfin : ∀ x r, μ (ball x r) ≠ ∞) :
    HasMeasureStandardKernel (T₁ + T₂) (K₁ + K₂) (C₁ + C₂) δ where
  toIsMeasureStandardKernel := h₁.toIsMeasureStandardKernel.add h₂.toIsMeasureStandardKernel
  exponent_le_one := h₁.exponent_le_one
  ae_apply_eq_integral f s hs hc hf := by
    filter_upwards [h₁.ae_apply_eq_integral f s hs hc hf, h₂.ae_apply_eq_integral f s hs hc hf,
      Lp.coeFn_add (T₁ f) (T₂ f)] with x h₁x h₂x hadd hxs
    rw [add_apply, hadd, Pi.add_apply, h₁x hxs, h₂x hxs,
      ← integral_add (h₁.integrable_smul_of_isBounded hμ hfin one_le_two hs hc hf hxs)
        (h₂.integrable_smul_of_isBounded hμ hfin one_le_two hs hc hf hxs)]
    simp only [Pi.add_apply, add_smul]

/-- The difference of two operators with the same exponent has the difference kernel. -/
theorem sub (h₁ : HasMeasureStandardKernel T₁ K₁ C₁ δ) (h₂ : HasMeasureStandardKernel T₂ K₂ C₂ δ)
    (hμ : μ ≠ 0 → μ.IsOpenPosMeasure) (hfin : ∀ x r, μ (ball x r) ≠ ∞) :
    HasMeasureStandardKernel (T₁ - T₂) (K₁ - K₂) (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg hμ hfin

end HasMeasureStandardKernel

end

open scoped ComplexConjugate in
/-- On a locally finite doubling space the Hilbert space adjoint has the conjugate
transposed kernel. The size estimate costs one doubling, and the exponent is unchanged. -/
theorem HasMeasureStandardKernel.adjoint {X F : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : Lp F 2 μ →L[ℂ] Lp F 2 μ} {K : X → X → ℂ} {C D : ℝ≥0} {δ : ℝ}
    (h : HasMeasureStandardKernel T K C δ) (hD : IsDoubling μ D) :
    HasMeasureStandardKernel (ContinuousLinearMap.adjoint T) (fun x y ↦ conj (K y x))
      (D * C) δ where
  toIsMeasureStandardKernel := h.toIsMeasureStandardKernel.star_swap hD
  exponent_le_one := h.exponent_le_one
  ae_apply_eq_integral g s hb hs hg := by
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    have := hD.isOpenPosMeasure hμ
    have := secondCountableTopology_of_isDoubling hD
    let U := {p : X × X | p.1 ≠ p.2}
    have hU : MeasurableSet U := (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    let K₀ (x y : X) := U.indicator (Function.uncurry K) (x, y)
    have h₀ : HasMeasureStandardKernel T K₀ C δ := h.congr fun x y hxy ↦ by simp [K₀, U, hxy]
    let k (x y : X) := K₀ x y • ContinuousLinearMap.id ℂ F
    have hkm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ) :=
      ((aestronglyMeasurable_indicator_iff hU).2
        ((h.continuousOn_uncurry hD.isOpenPosMeasure).aestronglyMeasurable hU)).smul
          aestronglyMeasurable_const
    have hk (x y : X) (hxy : 0 < dist x y) : ‖k x y‖ₑ * μ (ball x (dist x y)) ≤ C := by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_mul_le_of_le_div_toReal
      refine le_trans ?_ (h₀.norm_le x y (dist_pos.1 hxy))
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
    have hrep (f : Lp F 2 μ) (t : Set X) (hc : IsClosed t) (ht : Bornology.IsBounded t)
        (hf : ∀ᵐ x ∂μ, x ∉ t → f x = 0) :
        ∀ᵐ x ∂μ, x ∉ t → T f x = ∫ y, k x y (f y) ∂μ := by
      simpa only [k, smul_apply, ContinuousLinearMap.id_apply] using
        h₀.ae_apply_eq_integral f t ht hc hf
    filter_upwards [T.ae_adjoint_apply_eq_integral_of_isDoubling hD hkm hk hrep g hs hb hg]
      with x hx hxs
    refine (hx hxs).trans (integral_congr_ae ?_)
    filter_upwards [hg] with y hy
    by_cases hyx : y = x
    · subst y; simp [hy hxs]
    · simp [k, K₀, U, hyx, map_smulₛₗ, ContinuousLinearMap.adjoint_id]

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
