/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.RandomMeasure.Exhaustion
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Joint count laws determine the law of a point process

Two almost everywhere measurable point processes have the same law if their joint count laws
agree on finite families of disjoint measurable windows contained in a common member of an
increasing measurable exhaustion. The sample spaces may differ, and only the first sample measure
needs to be finite.

On a σ-compact R₁ space whose open sets are measurable, it suffices to test windows with compact
closure, or, for a given σ-finite measure, only those that also have finite measure. The results
follow from the corresponding random-measure evaluation-law theorems in
`TauCeti.Probability.RandomMeasure.Exhaustion`, by casting counts to masses and pulling back the
law along `PointMeasure.toMeasure`. The compact exhaustion is constructed only in the general
random-measure theorem.

## Main results

* `TauCeti.PointMeasure.map_eq_of_forall_map_count_eq_of_exhaustion`: determination by count laws
  on disjoint windows in a measurable exhaustion.
* `TauCeti.PointMeasure.map_eq_of_forall_map_count_eq`: determination by count laws on disjoint
  relatively compact measurable windows.
* `TauCeti.PointMeasure.map_eq_of_forall_map_toNat_count_eq`: determination by the laws of the
  natural-valued counts on disjoint relatively compact measurable windows of finite measure, for a
  given σ-finite measure.
* `TauCeti.PointMeasure.hasLaw_eval_of_hasLaw_toNat_count`: the joint mass law on relatively compact
  windows is the image of the joint law of the natural-valued counts.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Proposition 9.2.III, p. 26.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Corollary 1.3.4, p. 10.
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

variable {S Ω Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']

namespace TauCeti.PointMeasure

variable [TopologicalSpace S]

/-- Equality of underlying-measure laws gives equality of point-measure laws. -/
private theorem map_eq_of_map_toMeasure_eq {P : Measure Ω} {P' : Measure Ω'}
    {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : P.map (fun ω ↦ (N ω : Measure S)) = P'.map (fun ω ↦ (N' ω : Measure S))) :
    P.map N = P'.map N' := by
  -- The measurable space of point measures is induced by `toMeasure`.
  apply Measure.map_injective_of_comap (f := toMeasure) rfl
  simpa only [AEMeasurable.map_map_of_aemeasurable measurable_toMeasure.aemeasurable hN,
    AEMeasurable.map_map_of_aemeasurable measurable_toMeasure.aemeasurable hN',
    Function.comp_def] using h

/-- Equality of joint count laws gives equality of the corresponding joint mass laws. -/
private theorem map_eval_eq_of_map_count_eq {P : Measure Ω} {P' : Measure Ω'}
    {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    {n : ℕ} {A : Fin n → Set S} (hA : ∀ i, MeasurableSet (A i))
    (h : P.map (fun ω i ↦ (N ω).count (A i)) = P'.map (fun ω i ↦ (N' ω).count (A i))) :
    P.map (fun ω i ↦ (N ω : Measure S) (A i)) =
      P'.map (fun ω i ↦ (N' ω : Measure S) (A i)) := by
  have hc : Measurable fun (v : Fin n → ℕ∞) i ↦ (v i : ℝ≥0∞) := measurable_of_countable _
  have hA' : Measurable fun (ξ : PointMeasure S) i ↦ ξ.count (A i) :=
    Measurable.of_eval fun i ↦ measurable_count (hA i)
  have hAN : AEMeasurable (fun ω i ↦ (N ω).count (A i)) P := hA'.comp_aemeasurable hN
  have hAN' : AEMeasurable (fun ω i ↦ (N' ω).count (A i)) P' := hA'.comp_aemeasurable hN'
  have e := congrArg (Measure.map fun (v : Fin n → ℕ∞) i ↦ (v i : ℝ≥0∞)) h
  rw [AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hAN,
    AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hAN'] at e
  simpa only [Function.comp_def, coe_count] using e

/-- On windows with compact closure, where a point measure has finitely many points, the joint
law of the masses of a point process is the image of the joint law of its counts, read as natural
numbers. -/
theorem hasLaw_eval_of_hasLaw_toNat_count {P : Measure Ω} {N : Ω → PointMeasure S} {ι : Type*}
    {A : ι → Set S} (hAc : ∀ i, IsCompact (closure (A i))) {Q : Measure (ι → ℕ)}
    (h : HasLaw (fun ω i ↦ ((N ω).count (A i)).toNat) Q P) :
    HasLaw (fun ω i ↦ (N ω : Measure S) (A i)) (Q.map fun a i ↦ (a i : ℝ≥0∞)) P := by
  have hcast : Measurable fun (a : ι → ℕ) i ↦ (a i : ℝ≥0∞) := by fun_prop
  simpa only [Function.comp_def, natCast_toNat_count _ (hAc _), coe_count] using
    (hasLaw_map hcast.aemeasurable).comp h

/-- Almost everywhere measurable point processes have the same law if their joint count laws
agree on disjoint finite families of measurable windows contained in a common member of an
increasing measurable exhaustion. Only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_count_eq_of_exhaustion {K : ℕ → Set S}
    (hK : ∀ m, MeasurableSet (K m)) (hmono : Monotone K) (hKU : ⋃ m, K m = univ)
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      (∃ m, ∀ i, A i ⊆ K m) → Pairwise (Disjoint on A) →
        P.map (fun ω i ↦ (N ω).count (A i)) = P'.map (fun ω i ↦ (N' ω).count (A i))) :
    P.map N = P'.map N' := by
  have hT : AEMeasurable (fun ω ↦ (N ω : Measure S)) P := measurable_toMeasure.comp_aemeasurable hN
  have hT' : AEMeasurable (fun ω ↦ (N' ω : Measure S)) P' :=
    measurable_toMeasure.comp_aemeasurable hN'
  have hlaw := Measure.map_eq_of_forall_map_eval_eq_of_exhaustion hK hmono hKU hT hT'
    fun n A hA hsub hd ↦ map_eval_eq_of_map_count_eq hN hN' hA (h n A hA hsub hd)
  exact map_eq_of_map_toMeasure_eq hN hN' hlaw

variable [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]

/-- **The joint count laws determine the law of a point process.** Two almost everywhere measurable
point processes on a σ-compact R₁ space whose open sets are measurable have the same law if their
joint count laws agree on all finite families of pairwise disjoint measurable windows with compact
closure. Only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_count_eq {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
      Pairwise (Disjoint on A) →
        P.map (fun ω i => (N ω).count (A i)) = P'.map (fun ω i => (N' ω).count (A i))) :
    P.map N = P'.map N' := by
  have hT : AEMeasurable (fun ω ↦ (N ω : Measure S)) P := measurable_toMeasure.comp_aemeasurable hN
  have hT' : AEMeasurable (fun ω ↦ (N' ω : Measure S)) P' :=
    measurable_toMeasure.comp_aemeasurable hN'
  have hlaw := Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure hT hT'
    fun n A hA hd ↦ map_eval_eq_of_map_count_eq hN hN' (fun i ↦ (hA i).1) (h n A hA hd)
  exact map_eq_of_map_toMeasure_eq hN hN' hlaw

/-- **The joint count laws on windows of finite mass determine the law of a point process.** Let `ν`
be a σ-finite reference measure. Two almost everywhere measurable point processes on a σ-compact R₁
space whose open sets are measurable have the same law if the joint laws of their counts, read as
natural numbers, agree on all finite families of pairwise disjoint measurable windows with compact
closure and finite `ν`-measure. Only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_toNat_count_eq (ν : Measure S) [SigmaFinite ν]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P]
    {N : Ω → PointMeasure S} {N' : Ω' → PointMeasure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      (∀ i, IsCompact (closure (A i))) → (∀ i, ν (A i) < ∞) → Pairwise (Disjoint on A) →
        P.map (fun ω i ↦ ((N ω).count (A i)).toNat) =
          P'.map (fun ω i ↦ ((N' ω).count (A i)).toNat)) :
    P.map N = P'.map N' :=
  map_eq_of_map_toMeasure_eq hN hN' <| Measure.map_eq_of_forall_map_eval_eq_of_measure_lt_top ν
    (measurable_toMeasure.comp_aemeasurable hN) (measurable_toMeasure.comp_aemeasurable hN')
    fun n A hA hAc hν hd ↦ by
      have hm : Measurable fun (ξ : PointMeasure S) i ↦ (ξ.count (A i)).toNat :=
        .of_eval fun i ↦ measurable_comp_toNat_count (hA i) id
      rw [(hasLaw_eval_of_hasLaw_toNat_count hAc ⟨hm.comp_aemeasurable hN, rfl⟩).map_eq,
        (hasLaw_eval_of_hasLaw_toNat_count hAc ⟨hm.comp_aemeasurable hN', rfl⟩).map_eq]
      exact congrArg _ (h n A hA hAc hν hd)

end TauCeti.PointMeasure
