/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMeasure.Law
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Relatively compact windows determine the law of a random measure

Two almost everywhere measurable random measures on a σ-compact R₁ space `S` whose open sets
are measurable, for instance a locally compact Polish space with its Borel σ-algebra, have the same
law as soon as they have the same joint mass laws on all finite families of
pairwise disjoint measurable windows with compact closure
(`MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure`). The two random
measures may live on different sample spaces; only the first sample measure needs to be finite,
since the empty family of windows forces their finite total masses to agree. When that common
mass is nonzero, both sample measures are normalized to probability measures.

The result `MeasureTheory.Measure.map_eq_iff_forall_map_eval_eq_of_pairwise_disjoint` (in
`TauCeti.Probability.RandomMeasure.Law`) reduces the law to the joint laws of the masses of finite
families of pairwise disjoint measurable windows, which need not have compact closure. More
generally, `MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_exhaustion` tests windows
contained in members of any increasing measurable exhaustion. For the relatively compact case,
cut each window by the closures of the members of a compact exhaustion of `S`: the truncated mass
vectors have equal laws by hypothesis, and they converge to the full mass vector for every
realization, by continuity from below. Almost sure convergence implies convergence in distribution,
and limits in distribution are unique.

## Main results

* `MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_exhaustion`: the joint mass laws on
  disjoint windows in a measurable exhaustion determine the law of a random measure.
* `MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_isCompact_closure`: the joint mass laws
  on disjoint relatively compact windows determine the law of a random measure.
* `MeasureTheory.Measure.map_eq_of_forall_map_eval_eq_of_measure_lt_top`: it suffices to test
  relatively compact windows of finite measure for a given σ-finite measure.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. II,
  2nd ed., Springer, 2008, Proposition 9.2.III, p. 26.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Corollary 1.3.4, p. 10.
-/

public section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

variable {S Ω Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']

namespace MeasureTheory.Measure

/-- For two random measures on probability spaces with the same joint mass laws on disjoint
windows in a measurable exhaustion, the joint mass laws of disjoint measurable windows agree. -/
private theorem map_eval_eq_of_exhaustion_aux {K : ℕ → Set S}
    (hK : ∀ m, MeasurableSet (K m)) (hmono : Monotone K) (hKU : ⋃ m, K m = univ)
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {N : Ω → Measure S} {N' : Ω' → Measure S} (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      (∃ m, ∀ i, A i ⊆ K m) → Pairwise (Disjoint on A) →
        P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i)))
    {n : ℕ} {A : Fin n → Set S} (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i)) := by
  -- Truncate all windows by the same member of the measurable exhaustion.
  set B : ℕ → Fin n → Set S := fun m i ↦ A i ∩ K m
  have hB (m : ℕ) (i : Fin n) : MeasurableSet (B m i) :=
    (hA i).inter (hK m)
  have hm (m : ℕ) : Measurable fun (μ : Measure S) (i : Fin n) ↦ μ (B m i) :=
    Measurable.of_eval fun i ↦ measurable_coe (hB m i)
  have hlim (μ : Measure S) :
      Tendsto (fun m (i : Fin n) ↦ μ (B m i)) atTop (𝓝 fun i ↦ μ (A i)) :=
    tendsto_pi_nhds.2 fun i ↦ by
      simpa only [B, ← inter_iUnion, hKU, inter_univ, Function.comp_def] using
        tendsto_measure_iUnion_atTop fun a b hab ↦
          inter_subset_inter_right _ (hmono hab)
  -- All truncated windows lie in one exhaustion set, so their mass vectors have equal laws.
  have heq (m : ℕ) : P.map (fun ω i ↦ N ω (B m i)) = P'.map (fun ω i ↦ N' ω (B m i)) :=
    h n (B m) (hB m) ⟨m, fun _ ↦ inter_subset_right⟩
      fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left
  -- Almost sure convergence of the truncations, and uniqueness of limits in distribution.
  have h₁ := tendstoInDistribution_of_ae_tendsto (fun m ↦ (hm m).comp_aemeasurable hN)
    ((Measurable.of_eval fun i ↦ measurable_coe (hA i)).comp_aemeasurable hN)
    (ae_of_all P fun ω ↦ hlim (N ω))
  have h₂ := tendstoInDistribution_of_ae_tendsto (fun m ↦ (hm m).comp_aemeasurable hN')
    ((Measurable.of_eval fun i ↦ measurable_coe (hA i)).comp_aemeasurable hN')
    (ae_of_all P' fun ω ↦ hlim (N' ω))
  have heq' (m : ℕ) := (Measure.toProbabilityMeasure_inj _ _).2 (heq m)
  exact (Measure.toProbabilityMeasure_inj _ _).1
    (tendsto_nhds_unique h₁.tendsto (h₂.tendsto.congr fun m ↦ (heq' m).symm))

/-- Almost everywhere measurable random measures have the same law if their joint mass laws
agree on disjoint finite families of measurable windows contained in a common member of an
increasing measurable exhaustion of the underlying space. Only the first sample measure needs
to be finite. No topology on the underlying space is required. -/
theorem map_eq_of_forall_map_eval_eq_of_exhaustion {K : ℕ → Set S}
    (hK : ∀ m, MeasurableSet (K m)) (hmono : Monotone K) (hKU : ⋃ m, K m = univ)
    {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      (∃ m, ∀ i, A i ⊆ K m) → Pairwise (Disjoint on A) →
        P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i))) :
    P.map N = P'.map N' := by
  -- The empty family of windows gives `P' univ = P univ`.
  have huniv : P' univ = P univ := by
    have h0 := congrArg (fun Q ↦ Q univ)
      (h 0 Fin.elim0 (fun i ↦ i.elim0) ⟨0, fun i ↦ i.elim0⟩ fun i ↦ i.elim0)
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
    (hN'.smul_measure c)).2 fun n A hA hd ↦ map_eval_eq_of_exhaustion_aux
      hK hmono hKU (hN.smul_measure c) (hN'.smul_measure c) (fun n A hA hsub hd ↦ by
        have hm := hev hA
        rw [Measure.map_smul c (f := fun ω i ↦ N ω (A i)) (hm.comp_aemeasurable hN),
          Measure.map_smul c (f := fun ω i ↦ N' ω (A i)) (hm.comp_aemeasurable hN'),
          h n A hA hsub hd]) hA hd
  -- Cancel the normalization at the measure level.
  rw [Measure.map_smul c hN, Measure.map_smul c hN'] at hlaw
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] using
    congrArg (fun Q ↦ c⁻¹ • Q) hlaw

variable [TopologicalSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]

/-- **Relatively compact windows of finite mass determine the law of a random measure.** Let `ν`
be a σ-finite reference measure. Two almost everywhere measurable random measures on a σ-compact R₁
space whose open sets are measurable have the same law if their joint mass laws agree on all finite
families of pairwise disjoint measurable windows with compact closure and finite `ν`-measure. Only
the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_eval_eq_of_measure_lt_top (ν : Measure S) [SigmaFinite ν]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i)) →
      (∀ i, IsCompact (closure (A i))) → (∀ i, ν (A i) < ∞) → Pairwise (Disjoint on A) →
        P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i))) :
    P.map N = P'.map N' := by
  have hmono : Monotone fun m ↦ closure (compactCovering S m) :=
    fun _ _ hab ↦ closure_mono (compactCovering_subset S hab)
  refine map_eq_of_forall_map_eval_eq_of_exhaustion
    (K := fun m ↦ closure (compactCovering S m) ∩ spanningSets ν m)
    (fun m ↦ isClosed_closure.measurableSet.inter (measurableSet_spanningSets ν m))
    (hmono.inter (monotone_spanningSets ν)) ?_ hN hN' fun n A hA ⟨m, hm⟩ hd ↦ ?_
  · rw [iUnion_inter_of_monotone hmono (monotone_spanningSets ν), iUnion_closure_compactCovering,
      iUnion_spanningSets, inter_univ]
  · exact h n A hA
      (fun i ↦ (isCompact_compactCovering S m).closure.closure_of_subset
        ((hm i).trans inter_subset_left))
      (fun i ↦ (measure_mono ((hm i).trans inter_subset_right)).trans_lt
        (measure_spanningSets_lt_top ν m)) hd

/-- **Relatively compact windows determine the law of a random measure.** Two almost everywhere
measurable random measures on a σ-compact R₁ space whose open sets are measurable have the same
law if their joint mass laws agree on all finite families of pairwise disjoint measurable
windows with compact closure. Only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_eval_eq_of_isCompact_closure {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
      Pairwise (Disjoint on A) → P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i))) :
    P.map N = P'.map N' :=
  map_eq_of_forall_map_eval_eq_of_measure_lt_top 0 hN hN' fun n A hA hAc _ hd ↦
    h n A (fun i ↦ ⟨hA i, hAc i⟩) hd

end MeasureTheory.Measure
