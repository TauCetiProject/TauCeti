/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Zigzag.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Conditional Jensen inequalities for simple zigzag increments

Past-measurable simple starting states and scalar phases may vary from atom to atom.
If a simple increment has zero integral on every finite-measure past event, zigzag
concavity bounds the integral after the increment on each such event. In particular,
its conditional expectation is bounded by the value at the starting state.

The conditioning measure may be σ-finite, and no continuity of the zigzag-concave
function is required. The conditional expectation result assumes integrability only
of the observable after the increment; the whole-space integral result assumes it
for both observables. The local result needs neither.
These are the one-step inequalities for simple martingale transforms on general
filtrations, including spaces of infinite measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, pp. 329–336.
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {𝕂 E Ω : Type*} [NormedField 𝕂] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module 𝕂 E] [CompleteSpace E] {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {U : E → E → ℝ}

private theorem integral_state_le [IsFiniteMeasure μ] (hU : ZigzagConcave 𝕂 U)
    (q : SimpleFunc Ω ((E × E) × 𝕂)) (d : @SimpleFunc Ω m₀ E)
    (hd : ∀ a ∈ q.range, ∫ ω in q ⁻¹' {a}, d ω ∂μ = 0)
    (hc : ∀ᵐ ω ∂μ, ‖(q ω).2‖ = 1) :
    ∫ ω, U ((q ω).1.1 + d ω) ((q ω).1.2 + (q ω).2 • d ω) ∂μ ≤
      ∫ ω, U (q ω).1.1 (q ω).1.2 ∂μ := by
  classical
  let f := (q.pair d).map (fun a ↦ U (a.1.1.1 + a.2) (a.1.1.2 + a.1.2 • a.2))
  have hcover : ⋃ a ∈ q.range, q ⁻¹' {a} = univ := by
    simpa only [← SimpleFunc.coe_range, Finset.mem_coe] using
      Set.biUnion_range_preimage_singleton q
  have hsplit := integral_biUnion_finset (f := fun ω ↦ f ω) q.range
    (fun a _ ↦ q.measurableSet_fiber a)
    ((pairwise_disjoint_fiber q).set_pairwise _)
    (fun _ _ ↦ (f.integrable_of_isFiniteMeasure (μ := μ)).integrableOn)
  rw [hcover, setIntegral_univ] at hsplit
  simp only [f, SimpleFunc.coe_map, Function.comp_apply, SimpleFunc.pair_apply] at hsplit
  rw [hsplit, q.integral_comp_eq_sum (fun a ↦ U a.1.1 a.1.2)]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  by_cases hμ : μ (q ⁻¹' {a}) = 0
  · simp [hμ, measureReal_def]
  obtain ⟨ω, hω, hphase⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ (ae_restrict_of_ae hc)
  have hca : ‖a.2‖ = 1 := (mem_singleton_iff.mp hω) ▸ hphase
  have h := hU.integral_simpleFunc_le (μ := μ.restrict (q ⁻¹' {a})) d (hd a ha)
    a.1.1 a.1.2 hca
  have heq : ∫ ω in q ⁻¹' {a},
      U ((q ω).1.1 + d ω) ((q ω).1.2 + (q ω).2 • d ω) ∂μ =
      ∫ ω in q ⁻¹' {a}, U (a.1.1 + d ω) (a.1.2 + a.2 • d ω) ∂μ := by
    apply setIntegral_congr_fun (q.measurableSet_fiber a)
    intro ω hω
    simp only [mem_preimage, mem_singleton_iff] at hω
    simp [hω]
  simpa only [heq, Measure.real, Measure.restrict_apply_univ, smul_eq_mul] using h

/-- Conditional Jensen on a finite-measure past event, for simple starting states, a simple
past-measurable phase and a simple increment with zero integral on finite past events.
No global finiteness or integrability assumption is needed. -/
theorem ZigzagConcave.setIntegral_simpleFunc_le (hU : ZigzagConcave 𝕂 U)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (x y : @SimpleFunc Ω m E) (c : @SimpleFunc Ω m 𝕂) (d : @SimpleFunc Ω m₀ E)
    (hd : ∀ A, MeasurableSet[m] A → μ A < ∞ → ∫ ω in A, d ω ∂μ = 0)
    (hc : ∀ᵐ ω ∂μ, ‖c ω‖ = 1) {A : Set Ω} (hA : MeasurableSet[m] A) (hμA : μ A < ∞) :
    ∫ ω in A, U (x ω + d ω) (y ω + c ω • d ω) ∂μ ≤
      ∫ ω in A, U (x ω) (y ω) ∂μ := by
  let q := (x.pair y).pair c
  let q₀ := @SimpleFunc.comp Ω Ω ((E × E) × 𝕂) m₀ m q id (measurable_id'' hm)
  have : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hμA⟩
  have hzero (a : (E × E) × 𝕂) : ∫ ω in q₀ ⁻¹' {a}, d ω ∂μ.restrict A = 0 := by
    rw [Measure.restrict_restrict (@SimpleFunc.measurableSet_fiber _ _ m₀ q₀ a)]
    exact hd _ ((q.measurableSet_fiber a).inter hA)
      ((measure_mono inter_subset_right).trans_lt hμA)
  have hphase : ∀ᵐ ω ∂μ.restrict A, ‖(q₀ ω).2‖ = 1 := by
    simpa only [q₀, q, SimpleFunc.coe_comp, Function.comp_apply, id_eq,
      SimpleFunc.pair_apply] using (ae_restrict_of_ae hc)
  simpa only [q₀, q, SimpleFunc.coe_comp, Function.comp_apply, id_eq,
    SimpleFunc.pair_apply] using
    integral_state_le (μ := μ.restrict A) hU q₀ d (fun a _ ↦ hzero a) hphase

/-- A simple mean-zero increment decreases a zigzag-concave observable in conditional
expectation. The past σ-algebra is only required to have σ-finite measure, and only
the observable after the increment needs to be globally integrable. -/
theorem ZigzagConcave.condExp_simpleFunc_le (hU : ZigzagConcave 𝕂 U)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (x y : @SimpleFunc Ω m E) (c : @SimpleFunc Ω m 𝕂) (d : @SimpleFunc Ω m₀ E)
    (hd : ∀ A, MeasurableSet[m] A → μ A < ∞ → ∫ ω in A, d ω ∂μ = 0)
    (hc : ∀ᵐ ω ∂μ, ‖c ω‖ = 1)
    (hafter : Integrable (fun ω ↦ U (x ω + d ω) (y ω + c ω • d ω)) μ) :
    μ[(fun ω ↦ U (x ω + d ω) (y ω + c ω • d ω)) | m] ≤ᵐ[μ]
      (fun ω ↦ U (x ω) (y ω)) := by
  have hmeas : StronglyMeasurable[m] (fun ω ↦ U (x ω) (y ω)) := by
    convert ((x.pair y).map (fun a ↦ U a.1 a.2)).stronglyMeasurable using 1
    ext ω
    simp [SimpleFunc.pair_apply]
  apply ae_le_of_ae_le_trim (hm := hm)
  rw [← Filter.eventually_sub_nonneg]
  have hbefore (A : Set Ω) (hμA : μ.trim hm A < ∞) :
      IntegrableOn (fun ω ↦ U (x ω) (y ω)) A (μ.trim hm) := by
    have : IsFiniteMeasure ((μ.trim hm).restrict A) := ⟨by simpa using hμA⟩
    simpa only [SimpleFunc.coe_map, Function.comp_def, SimpleFunc.pair_apply, IntegrableOn] using
      ((x.pair y).map (fun a ↦ U a.1 a.2)).integrable_of_isFiniteMeasure
        (μ := (μ.trim hm).restrict A)
  have hcond : Integrable
      (μ[(fun ω ↦ U (x ω + d ω) (y ω + c ω • d ω)) | m]) (μ.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun A _ hμA ↦ (hbefore A hμA).sub hcond.integrableOn) ?_
  intro A hA hμA
  rw [integral_sub' (hbefore A hμA) hcond.integrableOn, sub_nonneg]
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA, ← setIntegral_trim hm hmeas hA,
    setIntegral_condExp hm hafter hA]
  exact hU.setIntegral_simpleFunc_le hm x y c d hd hc hA
    (by simpa only [trim_measurableSet_eq hm hA] using hμA)

/-- Integrating the conditional Jensen estimate gives the one-step decrease on the whole
space, also when the ambient measure is infinite. -/
theorem ZigzagConcave.integral_simpleFunc_cond_le (hU : ZigzagConcave 𝕂 U)
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (x y : @SimpleFunc Ω m E) (c : @SimpleFunc Ω m 𝕂) (d : @SimpleFunc Ω m₀ E)
    (hd : ∀ A, MeasurableSet[m] A → μ A < ∞ → ∫ ω in A, d ω ∂μ = 0)
    (hc : ∀ᵐ ω ∂μ, ‖c ω‖ = 1)
    (hbefore : Integrable (fun ω ↦ U (x ω) (y ω)) μ)
    (hafter : Integrable (fun ω ↦ U (x ω + d ω) (y ω + c ω • d ω)) μ) :
    ∫ ω, U (x ω + d ω) (y ω + c ω • d ω) ∂μ ≤ ∫ ω, U (x ω) (y ω) ∂μ := by
  rw [← integral_condExp hm (f := fun ω ↦ U (x ω + d ω) (y ω + c ω • d ω))]
  exact integral_mono_ae integrable_condExp hbefore
    (hU.condExp_simpleFunc_le hm x y c d hd hc hafter)

end TauCeti
