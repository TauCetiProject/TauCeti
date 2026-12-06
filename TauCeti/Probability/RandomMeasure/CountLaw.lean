/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Probability.RandomMeasure.Law

/-!
# Relatively compact windows determine the law of a random measure

Two random measures on a σ-compact R₁ space `S`, for instance a locally compact Polish space,
have the same law as soon as they have the same joint mass laws on all finite families of
pairwise disjoint measurable windows with compact closure
(`MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure`). For point processes
the masses are the counts (`TauCeti.PointMeasure.map_eq_of_forall_map_count_eq`). The two random
measures may live on different sample spaces; only the first sample measure needs to be finite,
since the empty family of windows forces the total masses to agree, and both are then normalized
to probability measures.

The result `MeasureTheory.Measure.map_eq_iff_forall_map_eval_eq_of_pairwise_disjoint` (in
`TauCeti.Probability.RandomMeasure.Law`) reduces the law to the joint laws of the masses of finite
families of pairwise disjoint measurable windows, which need not have compact closure. Cut each
window by the closures of the members of a compact exhaustion of `S`: the truncated mass vectors
have equal laws by hypothesis, and they converge to the full mass vector for every realization,
by continuity from below. Almost sure convergence implies convergence in distribution, and limits
in distribution are unique.

## Main results

* `MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure`: the joint mass laws
  on disjoint relatively compact windows determine the law of a random measure.
* `TauCeti.PointMeasure.map_eq_of_forall_map_count_eq`: the joint count laws on disjoint
  relatively compact windows determine the law of a point process.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Proposition 9.2.III, p. 26.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Corollary 1.3.4, p. 10.
-/

public section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

variable {S Ω Ω' : Type*} [TopologicalSpace S] [R1Space S] [SigmaCompactSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']

namespace MeasureTheory.Measure

/-- For two random measures on probability spaces with the same joint mass laws on disjoint
relatively compact windows, the joint mass laws of disjoint measurable windows agree. -/
private theorem map_eval_eq_of_isCompact_closure_aux {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {N : Ω → Measure S}
    {N' : Ω' → Measure S} (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
      Pairwise (Disjoint on A) → P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i)))
    {n : ℕ} {A : Fin n → Set S} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i)) := by
  -- The windows cut by the compact closed sets `closure (compactCovering S m)`, which exhaust `S`.
  have hKU : ⋃ m, closure (compactCovering S m) = univ :=
    eq_univ_of_univ_subset <| iUnion_compactCovering S ▸ iUnion_mono fun m ↦ subset_closure
  set B : ℕ → Fin n → Set S := fun m i ↦ A i ∩ closure (compactCovering S m)
  have hB (m : ℕ) (i : Fin n) : MeasurableSet (B m i) :=
    (hA i).inter isClosed_closure.measurableSet
  have hm (m : ℕ) : Measurable fun (μ : Measure S) (i : Fin n) ↦ μ (B m i) :=
    Measurable.of_eval fun i ↦ measurable_coe (hB m i)
  have hlim (μ : Measure S) :
      Tendsto (fun m (i : Fin n) ↦ μ (B m i)) atTop (𝓝 fun i ↦ μ (A i)) :=
    tendsto_pi_nhds.2 fun i ↦ by
      simpa only [B, ← inter_iUnion, hKU, inter_univ, Function.comp_def] using
        tendsto_measure_iUnion_atTop fun a b hab ↦
          inter_subset_inter_right _ (closure_mono (compactCovering_subset S hab))
  -- The truncated windows have compact closure, so their mass vectors have equal laws.
  have heq (m : ℕ) : P.map (fun ω i ↦ N ω (B m i)) = P'.map (fun ω i ↦ N' ω (B m i)) :=
    h n (B m) (fun i ↦ ⟨hB m i, (isCompact_compactCovering S m).closure.of_isClosed_subset
      isClosed_closure
      (closure_minimal inter_subset_right isClosed_closure)⟩)
      fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left
  -- Almost sure convergence of the truncations, and uniqueness of limits in distribution.
  have h₁ := tendstoInDistribution_of_ae_tendsto (fun m ↦ (hm m).comp_aemeasurable hN)
    ((Measurable.of_eval fun i ↦ measurable_coe (hA i)).comp_aemeasurable hN)
    (ae_of_all P fun ω ↦ hlim (N ω))
  have h₂ := tendstoInDistribution_of_ae_tendsto (fun m ↦ (hm m).comp_aemeasurable hN')
    ((Measurable.of_eval fun i ↦ measurable_coe (hA i)).comp_aemeasurable hN')
    (ae_of_all P' fun ω ↦ hlim (N' ω))
  exact tendstoInDistribution_unique _ h₁
    { forall_aemeasurable := h₁.forall_aemeasurable
      aemeasurable_limit := h₂.aemeasurable_limit
      tendsto := by
        convert h₂.tendsto using 2 with m
        · -- `ProbabilityMeasure` is a subtype of `Measure`.
          exact Subtype.ext (heq m)
        · simp only [Function.comp_def] }

/-- **Relatively compact windows determine the law of a random measure.** Two random measures on
a σ-compact R₁ space with the same joint mass laws on all finite families of pairwise disjoint
measurable windows with compact closure have the same law. Only the first sample measure needs to
be finite. -/
theorem map_eq_of_forall_map_eval_eq_of_isCompact_closure {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
      Pairwise (Disjoint on A) → P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i))) :
    P.map N = P'.map N' := by
  -- The empty family of windows gives `P' univ = P univ`.
  have huniv : P' univ = P univ := by
    have h0 := congrArg (fun Q ↦ Q univ) (h 0 Fin.elim0 (fun i ↦ i.elim0) fun i ↦ i.elim0)
    simpa only [map_apply_of_aemeasurable
      (measurable_of_subsingleton_codomain _).aemeasurable MeasurableSet.univ, preimage_univ]
      using h0.symm
  rcases eq_zero_or_neZero P with rfl | _
  · have hP' : P' = 0 := measure_univ_eq_zero.1 (huniv.trans (by simp))
    rw [hP', Measure.map_zero, Measure.map_zero]
  -- Normalize both sample measures by `c = (P univ)⁻¹`.
  set c := (P univ)⁻¹
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P univ)
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 (measure_univ_ne_zero.2 (NeZero.ne P))
  have : IsProbabilityMeasure (c • P') := ⟨by
    rw [smul_apply, huniv, smul_eq_mul, ENNReal.inv_mul_cancel
      (measure_univ_ne_zero.2 (NeZero.ne P)) (measure_ne_top P univ)]⟩
  have hev {n : ℕ} {A : Fin n → Set S} (hA : ∀ i, MeasurableSet (A i)) :
      Measurable fun (μ : Measure S) i ↦ μ (A i) :=
    Measurable.of_eval fun i ↦ measurable_coe (hA i)
  have hlaw := (map_eq_iff_forall_map_eval_eq_of_pairwise_disjoint (hN.smul_measure c)
    (hN'.smul_measure c)).2 fun n A hA hd ↦ map_eval_eq_of_isCompact_closure_aux
      (hN.smul_measure c) (hN'.smul_measure c) (fun n A hA hd ↦ by
        have hm := hev fun i ↦ (hA i).1
        rw [Measure.map_smul c (f := fun ω i ↦ N ω (A i)) (hm.comp_aemeasurable hN),
          Measure.map_smul c (f := fun ω i ↦ N' ω (A i)) (hm.comp_aemeasurable hN'),
          h n A hA hd]) hA hd
  -- Cancel the normalization.
  ext s _
  have := congrArg (fun Q ↦ Q s) hlaw
  rwa [Measure.map_smul c hN, Measure.map_smul c hN', smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.mul_right_inj hc0 hct] at this

end MeasureTheory.Measure

namespace TauCeti.PointMeasure

/-- **The joint count laws determine the law of a point process.** Two point processes on a
σ-compact R₁ space with the same joint count laws on all finite families of pairwise disjoint
measurable windows with compact closure have the same law. Only the first sample measure needs to
be finite. -/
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
  -- The masses are the counts, cast to `ℝ≥0∞`.
  have hlaw := Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure hT hT' fun n A hA hd ↦ by
    have hc : Measurable fun (v : Fin n → ℕ∞) i ↦ (v i : ℝ≥0∞) := measurable_of_countable _
    have hA' : Measurable fun (ξ : PointMeasure S) i ↦ ξ.count (A i) :=
      Measurable.of_eval fun i ↦ measurable_count (hA i).1
    have hAN : AEMeasurable (fun ω i ↦ (N ω).count (A i)) P := hA'.comp_aemeasurable hN
    have hAN' : AEMeasurable (fun ω i ↦ (N' ω).count (A i)) P' := hA'.comp_aemeasurable hN'
    have e := congrArg (Measure.map fun v i ↦ (v i : ℝ≥0∞)) (h n A hA hd)
    rw [AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hAN,
      AEMeasurable.map_map_of_aemeasurable hc.aemeasurable hAN'] at e
    simpa only [Function.comp_def, coe_count] using e
  -- Pull the equality back along `toMeasure`.
  ext s hs
  obtain ⟨C, hC, rfl⟩ := measurableSet_iff.1 hs
  have := congrArg (fun Q ↦ Q C) hlaw
  rw [Measure.map_apply_of_aemeasurable hT hC, Measure.map_apply_of_aemeasurable hT' hC] at this
  rw [Measure.map_apply_of_aemeasurable hN (measurable_toMeasure hC),
    Measure.map_apply_of_aemeasurable hN' (measurable_toMeasure hC), preimage_preimage,
    preimage_preimage]
  exact this

end TauCeti.PointMeasure
