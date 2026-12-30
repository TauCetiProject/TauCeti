/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Basic
import TauCeti.MeasureTheory.VectorMeasure.BoundedVariation.Gaps

/-!
# Integrals against functions of bounded variation

If `k` is interval integrable and `f` has bounded variation on `[a, b]`, then integration by parts
against the Stieltjes measure of `f` bounds `‖∫_a^b k f‖` by `M (‖f b‖ + V)`, where `M` bounds the
primitive `x ↦ ∫_a^x k` on `[a, b]` and `V` is the variation of `f` on `[a, b]`. This is the
bounded-variation form of the second mean value theorem for integrals; unlike the monotone form,
it needs neither monotonicity nor continuity of `f`.

## Main results

* `BoundedVariationOn.norm_intervalIntegral_smul_le`: the second mean value bound.
-/

public section

open MeasureTheory Set

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {k : ℝ → ℝ} {a b M : ℝ}

/-- The Stieltjes measure on `(a, b]` of the primitive `x ↦ ∫_a^x k` of an integrable `k`,
extended constantly outside `[a, b]`, is Lebesgue measure on `(a, b]` with density `k`. -/
private theorem vectorMeasure_restrict_IccExtend_primitive (hab : a ≤ b)
    (hk : IntervalIntegrable k volume a b)
    (hK : BoundedVariationOn (IccExtend hab ((fun x ↦ ∫ t in a..x, k t) ∘ Subtype.val)) univ) :
    hK.vectorMeasure.restrict (Ioc a b) = (volume.restrict (Ioc a b)).withDensityᵥ k := by
  have hKac : AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, k t) a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hKbv : BoundedVariationOn (fun x ↦ ∫ t in a..x, k t) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hKac.boundedVariationOn
  have hKc : ContinuousOn (fun x ↦ ∫ t in a..x, k t) (Icc a b) := by
    simpa only [uIcc_of_le hab] using hKac.continuousOn
  have hka : IntegrableOn k (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hk
  have h1 : hK.vectorMeasure.restrict (Ioc a b) = hKbv.vectorMeasureIcc hab := by
    rw [vectorMeasureIcc_def, stieltjesMeasure_eq_vectorMeasure]
  rw [h1]
  symm
  refine (hKbv.eq_vectorMeasureIcc_iff hab (fun x hx ↦ (hKc x hx).mono
    (Icc_subset_Icc_left hx.1)) _).2 ⟨?_, fun x hx ↦ ?_⟩
  · rw [restrict_withDensityᵥ hka measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_self]
  · rw [withDensityᵥ_apply hka measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hx.2),
      ← intervalIntegral.integral_of_le hx.1]
    simp

/-- Integrating the left limits of a function of bounded variation against Lebesgue measure with
density `k` on `(a, b]` is the Lebesgue integral of `k f`. -/
private theorem integral_leftLim_withDensityᵥ (hab : a ≤ b) (hk : IntervalIntegrable k volume a b)
    (hf : BoundedVariationOn (IccExtend hab (f ∘ Subtype.val)) univ) :
    ∫ᵛ x, (IccExtend hab (f ∘ Subtype.val)).leftLim x ∂<•
      (volume.restrict (Ioc a b)).withDensityᵥ k = ∫ x in a..b, k x • f x := by
  set f' := IccExtend hab (f ∘ Subtype.val)
  have hka : IntegrableOn k (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hk
  -- left limits differ from the values only at the countably many jumps
  have hae : f'.leftLim =ᵐ[volume.restrict (Ioc a b)] f' := by
    refine ae_restrict_of_ae ?_
    have hcont : ∀ᵐ x, ContinuousAt f' x := by
      rw [ae_iff]
      exact hf.countable_not_continuousAt.measure_zero volume
    filter_upwards [hcont] with x hx
    exact hx.continuousWithinAt.leftLim_eq
  have hbd (x : ℝ) : ‖f' x‖ ≤ ‖f' a‖ + (eVariationOn f' univ).toReal :=
    calc ‖f' x‖ ≤ ‖f' a‖ + dist (f' x) (f' a) := by
          simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' (f' x) (f' a)
      _ ≤ _ := by gcongr; exact hf.dist_le (mem_univ _) (mem_univ _)
  rw [VectorMeasure.integral_withDensityᵥ_congr_ae _ hae,
    VectorMeasure.integral_withDensityᵥ _ hka
      (VectorMeasure.integrable_withDensityᵥ_of_bound
        hf.stronglyMeasurable.aestronglyMeasurable _ (ae_of_all _ hbd)),
    intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  simp [f', IccExtend_of_mem hab _ (Ioc_subset_Icc_self hx)]

/-- Integration by parts against a function of bounded variation: `∫_a^b k f` is the boundary
term `K(b) f(b)` minus the Stieltjes integral of the primitive `K(x) = ∫_a^x k` against a vector
measure whose variation on `(a, b]` is at most the variation of `f` on `[a, b]`. -/
private theorem exists_intervalIntegral_smul_eq [CompleteSpace E] (hab : a ≤ b)
    (hf : BoundedVariationOn f (Icc a b)) (hk : IntervalIntegrable k volume a b) :
    ∃ μ : VectorMeasure ℝ E, ∫ x in a..b, k x • f x =
      (∫ t in a..b, k t) • f b - ∫ᵛ x in Ioc a b, (∫ t in a..x, k t) ∂• μ ∧
      μ.variation (Ioc a b) ≤ eVariationOn f (Icc a b) := by
  set K : ℝ → ℝ := fun x ↦ ∫ t in a..x, k t
  have hKac : AbsolutelyContinuousOnInterval K a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  set K' := IccExtend hab (K ∘ Subtype.val)
  set f' := IccExtend hab (f ∘ Subtype.val)
  have hK' : BoundedVariationOn K' univ := (TauCeti.boundedVariationOn_IccExtend_iff hab).2
    (by simpa only [uIcc_of_le hab] using hKac.boundedVariationOn)
  have hf' : BoundedVariationOn f' univ := (TauCeti.boundedVariationOn_IccExtend_iff hab).2 hf
  have hK'c : Continuous K' := (by simpa only [uIcc_of_le hab] using hKac.continuousOn :
    ContinuousOn K (Icc a b)).domRestrict.Icc_extend'
  have hK'f : EqOn K' K (Icc a b) := fun x hx ↦ IccExtend_of_mem hab _ hx
  have hf'bc : ContinuousWithinAt f' (Ici b) b := by
    refine (continuousWithinAt_const (b := f b)).congr (fun x hx ↦ ?_) ?_
    · exact (IccExtend_of_right_le hab _ hx).trans (by simp)
    · exact (IccExtend_of_right_le hab _ le_rfl).trans (by simp)
  -- Mathlib's integration by parts for the two constant extensions
  have h := hK'.setIntegral_Ioc_rightLim_smul_vectorMeasure_eq_sub hf' hab
  have hKr (x : ℝ) : Function.rightLim K' x = K' x :=
    hK'c.continuousAt.continuousWithinAt.rightLim_eq
  have hfb : f' b = f b := (IccExtend_of_mem hab _ (right_mem_Icc.2 hab)).trans (by simp)
  simp only [hKr] at h
  rw [hf'bc.rightLim_eq, hK'f (right_mem_Icc.2 hab), hK'f (left_mem_Icc.2 hab), hfb,
    show K a = 0 from intervalIntegral.integral_same, zero_smul, sub_zero,
    VectorMeasure.setIntegral_congr_fun fun x hx ↦ hK'f (Ioc_subset_Icc_self hx),
    vectorMeasure_restrict_IccExtend_primitive hab hk hK', integral_leftLim_withDensityᵥ hab hk hf']
    at h
  refine ⟨hf'.vectorMeasure, ?_, ?_⟩
  · rw [h]
    simp only [K]
    abel
  · calc hf'.vectorMeasure.variation (Ioc a b) ≤ eVariationOn f' (Ioc a b) :=
          hf'.variation_vectorMeasure_Ioc_le_eVariationOn hf'bc
      _ ≤ eVariationOn f' (Icc a b) := eVariationOn.mono _ Ioc_subset_Icc_self
      _ = eVariationOn f (Icc a b) := eVariationOn.eq_of_eqOn fun x hx ↦ IccExtend_of_mem hab _ hx

/-- **Second mean value bound.** Let `f` have bounded variation on `[a, b]` and let `k` be
integrable on `[a, b]`, with `|∫_a^x k| ≤ M` for every `x ∈ [a, b]`. Then
`‖∫_a^b k(x) f(x) dx‖ ≤ M (‖f(b)‖ + V)`, where `V` is the variation of `f` on `[a, b]`. Only the
partial integrals of `k` enter, not `∫ |k|`, so the bound applies to oscillating kernels such as
`sin (T x) / x`, uniformly in the frequency `T`. -/
theorem norm_intervalIntegral_smul_le (hab : a ≤ b) (hf : BoundedVariationOn f (Icc a b))
    (hk : IntervalIntegrable k volume a b) (hM : ∀ x ∈ Icc a b, |∫ t in a..x, k t| ≤ M) :
    ‖∫ x in a..b, k x • f x‖ ≤ M * (‖f b‖ + (eVariationOn f (Icc a b)).toReal) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  by_cases hE : CompleteSpace E
  swap
  · rw [intervalIntegral.integral_of_le hab, integral_of_not_completeSpace hE, norm_zero]
    positivity
  obtain ⟨μ, hμ, hvar⟩ := exists_intervalIntegral_smul_eq hab hf hk
  have hfin : μ.variation (Ioc a b) ≠ ⊤ := ne_top_of_le_ne_top hf hvar
  have hint : ‖∫ᵛ x in Ioc a b, (∫ t in a..x, k t) ∂• μ‖ ≤
      M * (eVariationOn f (Icc a b)).toReal := by
    have : IsFiniteMeasure (μ.variation.restrict (Ioc a b)) :=
      isFiniteMeasure_restrict.2 hfin
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const fun x hx ↦
      (hM x (Ioc_subset_Icc_self hx))).trans ?_
    calc M * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ * μ.variation.real (Ioc a b)
        ≤ M * 1 * (eVariationOn f (Icc a b)).toReal := by
          gcongr
          · exact ContinuousLinearMap.opNorm_lsmul_le
          · exact ENNReal.toReal_mono hf hvar
      _ = M * (eVariationOn f (Icc a b)).toReal := by rw [mul_one]
  rw [hμ, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hint)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM b (right_mem_Icc.2 hab)) (norm_nonneg _)

end BoundedVariationOn
