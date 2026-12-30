/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.DyadicSystem.StoppingCubes
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# The Calderón–Zygmund decomposition on a doubling space

Given a dyadic system, replace an integrable function `f` on each maximal cube with average
of `‖f‖` above `t` by its average there. The resulting good part `g` has no larger integral
of the norm and, for `t` above the global average of `‖f‖`, is bounded almost everywhere by
a constant times `t`. The constant depends only on doubling and the geometry of the system.

The bad parts are the restrictions `Q.indicator (f - g)` to the stopping cubes. They have
integral zero and sum to `f - g` both pointwise and in `L¹`. More generally, the sum converges in
`Lᵖ` for every finite `p ≥ 1` for which `f - g` belongs to `Lᵖ`. Being bounded by a constant
times `t` with `L¹` norm at most `‖f‖₁`, the good part lies in `L²`, with
`‖g‖₂² ≤ C t ‖f‖₁`; this is the input of the `L²` half of the weak type `(1, 1)` argument for
singular integrals.

## References

* Euclidean model: `TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition`.
* Norm convergence for disjoint restrictions: `MeasureTheory.MemLp.hasSum_toLp_indicator`.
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
@[simp]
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
@[simp]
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
    have hd := (pairwiseDisjoint_calderonZygmundCubes (𝒟 := 𝒟) (ν := ν)
      (g := (‖f ·‖ₑ)) (t := t) (s := univ)).subtype
    exact hd.hasSum_indicator_apply_of_mem (fun _ ↦ f - 𝒟.calderonZygmundGood ν f t)
      (i := ⟨q, hq⟩) hx
  push Not at h
  simp [calderonZygmundGood_of_forall_notMem h, indicator_of_notMem (h _ (Subtype.prop _))]

/-- The good part does not increase the `L¹` norm. -/
theorem lintegral_enorm_calderonZygmundGood_le (ν : Measure X) (f : X → E) (t : ℝ≥0∞) :
    ∫⁻ x, ‖𝒟.calderonZygmundGood ν f t x‖ₑ ∂ν ≤ ∫⁻ x, ‖f x‖ₑ ∂ν :=
  lintegral_enorm_le_of_eq_setAverage (to_countable (𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ))
    (fun q _ ↦ 𝒟.measurableSet_cube q.1 q.2) pairwiseDisjoint_calderonZygmundCubes
    (fun _ hq _ hx ↦ calderonZygmundGood_of_mem hq hx)
    (fun _ ↦ calderonZygmundGood_of_forall_notMem)

/-- Replacing the values of `f` on stopping cubes by averages preserves almost everywhere
strong measurability. -/
theorem aestronglyMeasurable_calderonZygmundGood (hf : AEStronglyMeasurable f ν) (t : ℝ≥0∞) :
    AEStronglyMeasurable (𝒟.calderonZygmundGood ν f t) ν :=
  hf.of_eq_const_on (to_countable (𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ))
    (s := fun q ↦ 𝒟.cube q.1 q.2) (c := fun q ↦ ⨍ y in 𝒟.cube q.1 q.2, f y ∂ν)
    (fun q _ ↦ (𝒟.measurableSet_cube q.1 q.2).nullMeasurableSet)
    (fun _ hq _ hx ↦ calderonZygmundGood_of_mem hq hx)
    (fun _ ↦ calderonZygmundGood_of_forall_notMem)

/-- The good part of an integrable function is integrable. -/
theorem integrable_calderonZygmundGood (hf : Integrable f ν) (t : ℝ≥0∞) :
    Integrable (𝒟.calderonZygmundGood ν f t) ν :=
  ⟨𝒟.aestronglyMeasurable_calderonZygmundGood hf.1 t, hasFiniteIntegral_iff_eNorm.2
    ((𝒟.lintegral_enorm_calderonZygmundGood_le ν f t).trans_lt hf.hasFiniteIntegral)⟩

/-- **Norm convergence** of the bad parts. For `p = 1` and integrable `f`, the hypothesis on
the difference follows from `integrable_calderonZygmundGood`. -/
theorem hasSum_toLp_indicator_sub_calderonZygmundGood {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hf : MemLp (f - 𝒟.calderonZygmundGood ν f t) p ν) :
    HasSum (fun q : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
      (hf.indicator (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet).toLp _)
      (hf.toLp _) := by
  refine hf.hasSum_toLp_indicator (s := fun q : 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ ↦
    𝒟.cube q.val.1 q.val.2) hp (fun q ↦
    (𝒟.measurableSet_cube q.val.1 q.val.2).nullMeasurableSet)
    pairwiseDisjoint_calderonZygmundCubes.subtype
    (.of_forall fun x hx ↦ ?_)
  by_contra h
  simp only [mem_iUnion, not_exists, Subtype.forall] at h
  exact hx (sub_eq_zero.2 (calderonZygmundGood_of_forall_notMem h).symm)

variable {D : ℝ≥0}

/-- **Size of the bad parts.** Each has integral of its norm bounded by twice the height
times the parent-to-child constant times the measure of its cube. -/
theorem lintegral_enorm_indicator_sub_calderonZygmundGood_le
    (hD : IsDoubling ν D) {q : Σ k, 𝒟.centers k}
    (hq : q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ) :
    ∫⁻ x, ‖(𝒟.cube q.1 q.2).indicator (f - 𝒟.calderonZygmundGood ν f t) x‖ₑ ∂ν ≤
      2 * ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t *
        ν (𝒟.cube q.1 q.2) := by
  have hfin := measure_cube_ne_top_of_mem_calderonZygmundCubes hq
  simp_rw [indicator_sub_calderonZygmundGood hq, eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator (𝒟.measurableSet_cube _ _)]
  refine (setLIntegral_enorm_sub_setAverage_le_two_mul_setLIntegral ν f _).trans ?_
  rw [← measure_mul_setLAverage _ hfin, mul_comm (ν _), ← mul_assoc, mul_assoc 2 _ t]
  exact mul_le_mul_left (mul_le_mul_right
    (𝒟.setLAverage_le_of_mem_calderonZygmundCubes hD hq (mem_univ _)) _) _

/-- **Size of the good part.** Above the global average, the good part is essentially
bounded by the height times a constant depending only on the doubling and cube parameters. -/
theorem ae_enorm_calderonZygmundGood_le [BorelSpace X] [IsLocallyFiniteMeasure ν]
    (hD : IsDoubling ν D) (hf : Integrable f ν) (ht : (⨍⁻ y, ‖f y‖ₑ ∂ν) < t) :
    ∀ᵐ x ∂ν, ‖𝒟.calderonZygmundGood ν f t x‖ₑ ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t := by
  by_cases hν : ν = 0
  · simp [hν]
  filter_upwards [𝒟.ae_enorm_le_dyadicMaximalFunction hD hf.1.eNorm] with x hx
  by_cases h : ∃ q ∈ 𝒟.calderonZygmundCubes ν (‖f ·‖ₑ) t univ, x ∈ 𝒟.cube q.1 q.2
  · obtain ⟨q, hq, hxq⟩ := h
    rw [calderonZygmundGood_of_mem hq hxq]
    exact (enorm_setAverage_le_setLAverage _ _ _).trans
      (𝒟.setLAverage_le_of_mem_calderonZygmundCubes hD hq (mem_univ _))
  have hle : 𝒟.dyadicMaximalFunction ν f x ≤ t := by
    refine le_of_not_gt fun hgt ↦ h ?_
    have hm : x ∈ {y | t < 𝒟.dyadicMaximalFunction ν f y} := hgt
    rw [𝒟.setOf_lt_dyadicMaximalFunction_eq hD hf.hasFiniteIntegral.ne ht] at hm
    simpa only [mem_iUnion₂, exists_prop] using hm
  push Not at h
  rw [calderonZygmundGood_of_forall_notMem h]
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD.one_le hν
  have hr : 1 ≤ 2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ) := by
    rw [one_le_div (mul_pos 𝒟.c₀_pos 𝒟.δ_pos)]
    exact (mul_le_of_le_one_right 𝒟.c₀_pos.le 𝒟.δ_lt_one.le).trans
      (𝒟.c₀_le_C₀.trans (le_mul_of_one_le_left 𝒟.C₀_pos.le one_le_two))
  exact (hx.trans hle).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2
    (one_le_mul_of_one_le_of_one_le hD1 (Real.one_le_rpow hr (Real.logb_nonneg one_lt_two hD1)))))

/-- **The good part in `L²`.** Above the global average, the square of the `L²` norm of the
good part is at most a constant times the height times `‖f‖₁`, the constant being that of
`TauCeti.DyadicSystem.ae_enorm_calderonZygmundGood_le`. -/
theorem sq_eLpNorm_calderonZygmundGood_le [BorelSpace X] [IsLocallyFiniteMeasure ν]
    (hD : IsDoubling ν D) (hf : Integrable f ν) (ht : (⨍⁻ y, ‖f y‖ₑ ∂ν) < t) :
    eLpNorm (𝒟.calderonZygmundGood ν f t) 2 ν ^ 2 ≤
      ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t *
        ∫⁻ x, ‖f x‖ₑ ∂ν := by
  have hg := 𝒟.aestronglyMeasurable_calderonZygmundGood hf.1 t
  rw [eLpNorm_two_sq_eq_lintegral hg]
  calc ∫⁻ x, ‖𝒟.calderonZygmundGood ν f t x‖ₑ ^ 2 ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t *
          ‖𝒟.calderonZygmundGood ν f t x‖ₑ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [𝒟.ae_enorm_calderonZygmundGood_le hD hf ht] with x hx
        rw [sq]
        gcongr
    _ = ENNReal.ofReal (D * (2 * 𝒟.C₀ / (𝒟.c₀ * 𝒟.δ)) ^ Real.logb 2 D) * t *
          ∫⁻ x, ‖𝒟.calderonZygmundGood ν f t x‖ₑ ∂ν :=
        lintegral_const_mul'' _ hg.eNorm
    _ ≤ _ := mul_le_mul_right (𝒟.lintegral_enorm_calderonZygmundGood_le ν f t) _

/-- Above the global average and at a finite height, the good part of an integrable function
is in `L²`. -/
theorem memLp_two_calderonZygmundGood [BorelSpace X] [IsLocallyFiniteMeasure ν]
    (hD : IsDoubling ν D) (hf : Integrable f ν) (ht : (⨍⁻ y, ‖f y‖ₑ ∂ν) < t) (ht' : t ≠ ∞) :
    MemLp (𝒟.calderonZygmundGood ν f t) 2 ν := by
  have h := (𝒟.sq_eLpNorm_calderonZygmundGood_le hD hf ht).trans_lt <|
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht'.lt_top)
      (hasFiniteIntegral_iff_eNorm.1 hf.2)
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((WithTop.pow_lt_top_iff.1 h).resolve_right two_ne_zero)

end TauCeti.DyadicSystem
