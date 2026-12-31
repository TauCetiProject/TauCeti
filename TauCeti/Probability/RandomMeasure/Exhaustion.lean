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
* `MeasureTheory.Measure.map_eq_of_forall_measure_eval_eq_natCast`: for a random measure with
  natural masses on relatively compact windows, the probabilities of the finite mass vectors on
  disjoint such windows determine the law.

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

/-- **Relatively compact windows determine the law of a random measure.** Two almost everywhere
measurable random measures on a σ-compact R₁ space whose open sets are measurable have the same
law if their joint mass laws agree on all finite families of pairwise disjoint measurable
windows with compact closure. Only the first sample measure needs to be finite. -/
theorem map_eq_of_forall_map_eval_eq_of_isCompact_closure {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (h : ∀ (n : ℕ) (A : Fin n → Set S), (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) →
      Pairwise (Disjoint on A) → P.map (fun ω i ↦ N ω (A i)) = P'.map (fun ω i ↦ N' ω (A i))) :
    P.map N = P'.map N' := by
  apply map_eq_of_forall_map_eval_eq_of_exhaustion
    (K := fun m ↦ closure (compactCovering S m))
    (fun _ ↦ isClosed_closure.measurableSet)
    (fun _ _ hab ↦ closure_mono (compactCovering_subset S hab))
    (iUnion_closure_compactCovering S) hN hN'
  intro n A hA hsub hd
  obtain ⟨m, hm⟩ := hsub
  exact h n A (fun i ↦ ⟨hA i, (isCompact_compactCovering S m).closure.of_isClosed_subset
    isClosed_closure (closure_minimal (hm i) isClosed_closure)⟩) hd

/-- **Probabilities of finite counts determine the law of a random measure.** Let two almost
everywhere measurable random measures on a σ-compact R₁ space whose open sets are measurable assign
the same probability to every event prescribing natural numbers as the masses of finitely many
pairwise disjoint measurable windows with compact closure. If the first one almost surely gives
such windows natural masses, then the two have the same law. Only the first sample measure is
assumed finite, and the second random measure then also has natural masses almost surely. -/
theorem map_eq_of_forall_measure_eval_eq_natCast {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P] {N : Ω → Measure S} {N' : Ω' → Measure S}
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P')
    (hint : ∀ A : Set S, MeasurableSet A → IsCompact (closure A) → ∀ᵐ ω ∂P, ∃ k : ℕ, N ω A = k)
    (h : ∀ (n : ℕ) (A : Fin n → Set S) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ IsCompact (closure (A i))) → Pairwise (Disjoint on A) →
        P {ω | ∀ i, N ω (A i) = k i} = P' {ω | ∀ i, N' ω (A i) = k i}) :
    P.map N = P'.map N' := by
  -- The empty family of windows gives `P' univ = P univ`.
  have huniv : P univ = P' univ := by
    simpa [ofPred_true] using h 0 Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) fun i ↦ i.elim0
  refine map_eq_of_forall_map_eval_eq_of_isCompact_closure hN hN' fun n A hA hd ↦ ?_
  have hev : Measurable fun (μ : Measure S) i ↦ μ (A i) :=
    Measurable.of_eval fun i ↦ measurable_coe (hA i).1
  have hNA : AEMeasurable (fun ω i ↦ N ω (A i)) P := hev.comp_aemeasurable hN
  have hNA' : AEMeasurable (fun ω i ↦ N' ω (A i)) P' := hev.comp_aemeasurable hN'
  -- Both joint laws give the same masses to the points of the countable set `R` of natural
  -- vectors, and the first one is carried by `R`; hence so is the second.
  let c : (Fin n → ℕ) → Fin n → ℝ≥0∞ := fun k i ↦ k i
  have hR : MeasurableSet (⋃ k, {c k}) := .iUnion fun k ↦ measurableSet_singleton _
  have hres : (P.map fun ω i ↦ N ω (A i)).restrict (⋃ k, {c k}) =
      (P'.map fun ω i ↦ N' ω (A i)).restrict (⋃ k, {c k}) := by
    refine restrict_iUnion_congr.2 fun k ↦ ?_
    have hk := h n A k hA hd
    rw [restrict_singleton, restrict_singleton,
      map_apply_of_aemeasurable hNA (measurableSet_singleton _),
      map_apply_of_aemeasurable hNA' (measurableSet_singleton _)]
    simpa only [preimage, mem_singleton_iff, funext_iff, c] using
      congrArg (fun a ↦ a • dirac (c k)) hk
  have hmem : ∀ᵐ v ∂P.map fun ω i ↦ N ω (A i), v ∈ ⋃ k, {c k} := by
    refine (ae_map_iff hNA hR).2 ?_
    filter_upwards [ae_all_iff.2 fun i ↦ hint (A i) (hA i).1 (hA i).2] with ω hω
    choose k hk using hω
    exact mem_iUnion.2 ⟨k, funext hk⟩
  have : IsFiniteMeasure P' := ⟨huniv ▸ measure_lt_top P univ⟩
  have hmem' : ∀ᵐ v ∂P'.map fun ω i ↦ N' ω (A i), v ∈ ⋃ k, {c k} := by
    refine (ae_iff_measure_eq (p := (· ∈ ⋃ k, {c k})) hR.nullMeasurableSet).2 ?_
    have hRR := congrArg (fun Q ↦ Q univ) hres
    simp only [restrict_apply_univ] at hRR
    rw [ofPred_mem_eq, ← hRR, ← restrict_apply_univ, restrict_eq_self_of_ae_mem hmem,
      map_apply_of_aemeasurable hNA .univ, map_apply_of_aemeasurable hNA' .univ]
    exact huniv
  rw [← restrict_eq_self_of_ae_mem hmem, hres, restrict_eq_self_of_ae_mem hmem']

end MeasureTheory.Measure
