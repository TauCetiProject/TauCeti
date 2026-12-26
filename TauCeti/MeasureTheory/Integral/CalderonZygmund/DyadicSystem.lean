/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.WeakType
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# The Calderón–Zygmund decomposition on a doubling space

Given a dyadic system, replace an integrable function `f` on each maximal cube with average
of `‖f‖` above `t` by its average there. The resulting good part `g` has no larger integral
of the norm and, for `t` above the global average of `‖f‖`, is bounded almost everywhere by
a constant times `t`. The constant depends only on doubling and the geometry of the system.

The bad parts are the restrictions `Q.indicator (f - g)` to the stopping cubes. They have
integral zero and sum to `f - g` both pointwise and in `L¹`. Keeping the restrictions explicit
allows the same summation argument in every finite `Lᵖ` containing both functions, in
particular when applying a singular integral on `L²`.

The construction and the proof of the integral bound follow the Euclidean decomposition in
`TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition`. The norm convergence uses
`MeasureTheory.MemLp.hasSum_toLp_indicator`.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Chapter III.
* E. Stein, *Harmonic Analysis*, Chapter I.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TauCeti.DyadicSystem

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
  (𝒟 : DyadicSystem X μ) [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The **good part** of `f` at height `t`: its average on each stopping cube and `f` elsewhere. -/
noncomputable def calderonZygmundGood (ν : Measure X) (f : X → E) (t : ℝ≥0∞) (x : X) : E :=
  if h : ∃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, x ∈ 𝒟.cube q.1 q.2 then
    ⨍ y in 𝒟.cube h.choose.1 h.choose.2, f y ∂ν
  else f x

variable {𝒟} {f : X → E} {t : ℝ≥0∞} {x : X} {q : Σ k, 𝒟.centers k}

/-- On each stopping cube the good part is constant, equal to the average of `f`. -/
theorem calderonZygmundGood_of_mem (hq : q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ)
    (hx : x ∈ 𝒟.cube q.1 q.2) :
    𝒟.calderonZygmundGood ν f t x = ⨍ y in 𝒟.cube q.1 q.2, f y ∂ν := by
  have h : ∃ p ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, x ∈ 𝒟.cube p.1 p.2 :=
    ⟨q, hq, hx⟩
  have he := pairwiseDisjoint_iff.1 pairwiseDisjoint_calderonZygmundCubes
    h.choose_spec.1 hq ⟨x, h.choose_spec.2, hx⟩
  rw [calderonZygmundGood, dite_eq_left h, he]

/-- Off the stopping cubes the good part agrees with `f`. -/
theorem calderonZygmundGood_of_forall_notMem
    (hx : ∀ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, x ∉ 𝒟.cube q.1 q.2) :
    𝒟.calderonZygmundGood ν f t x = f x := by
  rw [calderonZygmundGood, dite_eq_right (fun ⟨p, hp, hy⟩ ↦ hx p hp hy)]

/-- The bad part on a stopping cube is the oscillation of `f` about its mean there,
extended by zero. -/
theorem indicator_sub_calderonZygmundGood
    (hq : q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ) :
    (𝒟.cube q.1 q.2).indicator (f - 𝒟.calderonZygmundGood ν f t) =
      (𝒟.cube q.1 q.2).indicator (fun x ↦ f x - ⨍ y in 𝒟.cube q.1 q.2, f y ∂ν) := by
  ext x
  by_cases hx : x ∈ 𝒟.cube q.1 q.2
  · simp [hx, calderonZygmundGood_of_mem hq hx]
  · simp [hx]

/-- **Cancellation** of each bad part. -/
theorem integral_indicator_sub_calderonZygmundGood
    (hq : q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ) :
    ∫ x, (𝒟.cube q.1 q.2).indicator (f - 𝒟.calderonZygmundGood ν f t) x ∂ν = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  rw [indicator_sub_calderonZygmundGood hq, integral_indicator (𝒟.measurableSet_cube _ _)]
  exact setAverage_sub_setAverage (measure_cube_ne_top_of_mem_calderonZygmundCubes hq) f

variable (𝒟)

/-- **Pointwise Calderón–Zygmund decomposition.** The bad parts sum to `f - g` at every
point, with at most one nonzero term. -/
theorem hasSum_indicator_sub_calderonZygmundGood (ν : Measure X) (f : X → E) (t : ℝ≥0∞)
    (x : X) :
    HasSum (fun q : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
      (𝒟.cube q.val.1 q.val.2).indicator (f - 𝒟.calderonZygmundGood ν f t) x)
      (f x - 𝒟.calderonZygmundGood ν f t x) := by
  by_cases h : ∃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, x ∈ 𝒟.cube q.1 q.2
  · obtain ⟨q, hq, hx⟩ := h
    have he := indicator_of_mem hx (f - 𝒟.calderonZygmundGood ν f t)
    rw [Pi.sub_apply] at he
    rw [← he]
    refine hasSum_single (f := fun p : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
      (𝒟.cube p.val.1 p.val.2).indicator (f - 𝒟.calderonZygmundGood ν f t) x)
      ⟨q, hq⟩ fun p hp ↦ indicator_of_notMem ?_ _
    exact fun hy ↦ hp (Subtype.ext (pairwiseDisjoint_iff.1 pairwiseDisjoint_calderonZygmundCubes
      p.property hq ⟨x, hy, hx⟩))
  push Not at h
  simp [calderonZygmundGood_of_forall_notMem h, indicator_of_notMem (h _ (Subtype.prop _))]

/-- The good part does not increase the `L¹` norm. -/
theorem lintegral_enorm_calderonZygmundGood_le (ν : Measure X) (f : X → E) (t : ℝ≥0∞) :
    ∫⁻ x, ‖𝒟.calderonZygmundGood ν f t x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂ν := by
  set Ω := ⋃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, 𝒟.cube q.1 q.2
  have hΩ : MeasurableSet Ω := measurableSet_biUnion_calderonZygmundCubes
  rw [← lintegral_add_compl _ hΩ, ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) hΩ]
  refine add_le_add ?_ (setLIntegral_congr_fun hΩ.compl fun x hx ↦ ?_).le
  · unfold Ω
    simp only [lintegral_biUnion (to_countable _) (fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2)
      pairwiseDisjoint_calderonZygmundCubes]
    refine tsum_le_tsum fun q ↦ ?_
    rw [setLIntegral_congr_fun (𝒟.measurableSet_cube _ _)
      fun x hx ↦ by rw [calderonZygmundGood_of_mem q.property hx], setLIntegral_const, mul_comm]
    exact measure_mul_enorm_setAverage_le _ _ _
  · rw [calderonZygmundGood_of_forall_notMem fun q hq hxq ↦ hx (mem_biUnion hq hxq)]

/-- The good part of an integrable function is integrable. -/
theorem integrable_calderonZygmundGood (hf : Integrable f ν) (t : ℝ≥0∞) :
    Integrable (𝒟.calderonZygmundGood ν f t) ν := by
  refine ⟨?_, hasFiniteIntegral_iff_eNorm.2
    ((𝒟.lintegral_enorm_calderonZygmundGood_le ν f t).trans_lt hf.hasFiniteIntegral)⟩
  set Ω := ⋃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, 𝒟.cube q.1 q.2
  have hΩ : MeasurableSet Ω := measurableSet_biUnion_calderonZygmundCubes
  conv => rhs; rw [← Measure.restrict_univ (μ := ν), ← union_compl_self Ω]
  rw [aestronglyMeasurable_union_iff]
  refine ⟨?_, ?_⟩
  · simp only [Ω, biUnion_eq_iUnion, aestronglyMeasurable_iUnion_iff]
    intro q
    refine (aestronglyMeasurable_const (b := ⨍ y in 𝒟.cube q.val.1 q.val.2, f y ∂ν)).congr ?_
    filter_upwards [ae_restrict_mem (𝒟.measurableSet_cube _ _)] with x hx
    exact (calderonZygmundGood_of_mem q.property hx).symm
  · refine hf.1.restrict.congr ?_
    filter_upwards [ae_restrict_mem hΩ.compl] with x hx
    exact (calderonZygmundGood_of_forall_notMem fun q hq hxq ↦ hx (mem_biUnion hq hxq)).symm

/-- **Norm convergence** of the bad parts. For `p = 1` and integrable `f`, the hypothesis on
the difference follows from `integrable_calderonZygmundGood`. -/
theorem hasSum_toLp_indicator_sub_calderonZygmundGood {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hf : MemLp (f - 𝒟.calderonZygmundGood ν f t) p ν) :
    HasSum (fun q : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
      (hf.indicator (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet).toLp _)
      (hf.toLp _) := by
  refine hf.hasSum_toLp_indicator (s := fun q : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
    𝒟.cube q.val.1 q.val.2) hp (fun q ↦
    (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet) (fun a b h ↦
    pairwiseDisjoint_calderonZygmundCubes a.property b.property fun he ↦ h (Subtype.ext he))
    (.of_forall fun x hx ↦ ?_)
  by_contra h
  simp only [mem_iUnion, not_exists, Subtype.forall] at h
  exact hx (sub_eq_zero.2 (calderonZygmundGood_of_forall_notMem h).symm)

variable {D : ℝ≥0}

/-- **Size of the bad parts.** Each has integral of its norm bounded by twice the height
times the parent-to-child constant times the measure of its cube. -/
theorem lintegral_enorm_indicator_sub_calderonZygmundGood_le
    (hD : IsDoubling μ D) {q : Σ k, 𝒟.centers k}
    (hq : q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ) :
    ∫⁻ x, ‖(𝒟.cube q.1 q.2).indicator (f - 𝒟.calderonZygmundGood μ f t) x‖ₑ ∂μ ≤
      2 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t *
        μ (𝒟.cube q.1 q.2) := by
  have hfin := measure_cube_ne_top_of_mem_calderonZygmundCubes hq
  simp_rw [indicator_sub_calderonZygmundGood hq, eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator (𝒟.measurableSet_cube _ _)]
  refine le_trans (b := 2 * ∫⁻ x in 𝒟.cube q.1 q.2, ‖f x‖ₑ ∂μ) ?_ ?_
  · by_cases hi : CompleteSpace E ∧ IntegrableOn f (𝒟.cube q.1 q.2) μ
    · obtain ⟨_, hi⟩ := hi
      simpa only [sub_zero] using
        setLIntegral_enorm_sub_setAverage_le_two_mul hfin hi.aestronglyMeasurable 0
    have hz := (not_and_or.1 hi).elim average_of_not_completeSpace average_undef
    simp only [hz, sub_zero]
    exact le_mul_of_one_le_left' one_le_two
  rw [← measure_mul_setLAverage _ hfin, mul_comm (μ _), ← mul_assoc, mul_assoc 2 _ t]
  exact mul_le_mul_left (mul_le_mul_right (𝒟.setLAverage_le_of_mem_calderonZygmundCubes hD hq) _) _

/-- **Size of the good part.** Above the global average, the good part is essentially
bounded by the height times a constant depending only on the doubling and cube parameters. -/
theorem ae_enorm_calderonZygmundGood_le [BorelSpace X] [IsLocallyFiniteMeasure μ]
    (hD : IsDoubling μ D) (hf : Integrable f μ) (ht : (⨍⁻ y, ‖f y‖ₑ ∂μ) < t) :
    ∀ᵐ x ∂μ, ‖𝒟.calderonZygmundGood μ f t x‖ₑ ≤
      max 1 (ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D)) * t := by
  filter_upwards [𝒟.ae_enorm_le_dyadicMaximalFunction hD hf.1.eNorm] with x hx
  by_cases h : ∃ q ∈ 𝒟.calderonZygmundCubes μ (‖f ·‖ₑ) t univ, x ∈ 𝒟.cube q.1 q.2
  · obtain ⟨q, hq, hxq⟩ := h
    rw [calderonZygmundGood_of_mem hq hxq]
    exact (enorm_setAverage_le_setLAverage _ _ _).trans
      ((𝒟.setLAverage_le_of_mem_calderonZygmundCubes hD hq).trans
        (mul_le_mul_left (le_max_right _ _) _))
  have hle : 𝒟.dyadicMaximalFunction μ f x ≤ t := by
    refine le_of_not_gt fun hgt ↦ h ?_
    have hm : x ∈ {y | t < 𝒟.dyadicMaximalFunction μ f y} := hgt
    rw [𝒟.setOf_lt_dyadicMaximalFunction_eq hD hf.hasFiniteIntegral.ne ht] at hm
    simpa only [mem_iUnion₂, exists_prop] using hm
  push Not at h
  rw [calderonZygmundGood_of_forall_notMem h]
  exact (hx.trans hle).trans (le_mul_of_one_le_left' (le_max_left _ _))

end TauCeti.DyadicSystem
