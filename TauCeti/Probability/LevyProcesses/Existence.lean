/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.Process.HasIndepIncrements
import TauCeti.Probability.Independence.Process.PartialSums
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Representation

/-!
# Existence in law of Lévy processes

For every Lévy–Khintchine triplet `T`, with exponent `ψ`, this file builds a probability measure
on the path space `ℝ≥0 → ℝ`, with the product σ-algebra, under which the coordinate process
`(ω ↦ ω t)_t` is a Lévy process in law whose law at time `1` has triplet `T`. It is the converse
of the uniqueness in law `TauCeti.IsLevyProcessInLaw.map_path_eq`: every triplet arises from a
Lévy process in law, and its path law is determined by the triplet. The statement is about laws
only; the set of càdlàg paths is not measurable for the product σ-algebra.

## Construction

On each finite time grid, take independent variables with triplets scaled by the successive
time gaps and sum them up to each observation time. The increment laws on the grid determine
its joint law by `ProbabilityTheory.HasIndepIncrements.identDistrib`. This gives consistency
under restriction, so Mathlib's Kolmogorov extension theorem applies directly to all real
times. Lévy's continuity theorem gives continuity in probability.

## Main results

* `TauCeti.exists_isLevyProcessInLaw`: for every triplet `T` there is a probability measure on
  `ℝ≥0 → ℝ` under which the coordinate process is a Lévy process in law whose law at time `1`
  has triplet `T`.
* `TauCeti.IsInfinitelyDivisible.exists_isLevyProcessInLaw_map_one_eq`: the same for an infinitely
  divisible law in place of a triplet: every such law on `ℝ` is the law at time `1` of a Lévy
  process in law.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 7.10.
* J. L. Bretagnolle, *Processus à accroissements indépendants*, École d'Été de Probabilités de
  Saint-Flour, Lecture Notes in Mathematics 307, Springer, 1973, pp. 1–26. Translated with notes
  by P. Ouwehand as *The Lévy–Itô decomposition theorem*, arXiv:1506.06624, §1.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology

namespace TauCeti

/-- Realize all the required increments on a finite grid, also allowing zero as a left
endpoint. -/
private theorem exists_grid_process (T : LevyTriplet) (I : Finset ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧ HasIndepIncrements X P ∧
      ∀ s ∈ insert 0 I, ∀ t ∈ insert 0 I, s ≤ t →
        HasLevyTriplet (P.map fun ω ↦ X t ω - X s ω) ((t - s) • T) := by
  -- Put one independent variable at each positive grid point, indexed by its right endpoint.
  let J := I.filter (0 < ·)
  let S (t : ℝ≥0) := J.attach.filter (fun i ↦ i.val ≤ t)
  let d (i : ℝ≥0) := i - (J.filter (· < i)).sup id
  have hS : Monotone S := fun _ _ h ↦ monotone_filter_right J.attach (fun _ _ hx ↦ le_trans hx h)
  have hS0 : S 0 = ∅ :=
    eq_empty_of_forall_notMem fun i hi ↦
      (mem_filter.mp i.property).2.not_ge (mem_filter.mp hi).2
  -- Truncating the grid at t leaves all earlier predecessor sets unchanged.
  have hd (t : ℝ≥0) (ht : t ∈ insert 0 I) : ∑ i ∈ S t, d i.val = t := by
    rcases mem_insert.mp ht with rfl | ht
    · simp [hS0]
    have he : (J.filter (· ≤ t)).sup id = t := by
      refine le_antisymm (Finset.sup_le fun _ h ↦ (mem_filter.mp h).2) ?_
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with h | h
      · exact h.symm.le.trans zero_le
      exact le_sup (f := id) (b := t) (mem_filter.mpr ⟨mem_filter.mpr ⟨ht, h⟩, le_rfl⟩)
    unfold S
    rw [sum_filter, sum_attach J (fun i ↦ if i ≤ t then d i else 0), ← sum_filter]
    refine Eq.trans (sum_congr rfl ?_) ((J.filter (· ≤ t)).sum_tsub_sup_filter_lt.trans he)
    intro i hi
    have hle := (mem_filter.mp hi).2
    have hf : (J.filter (· ≤ t)).filter (· < i) = J.filter (· < i) := by
      ext x
      simp only [mem_filter]
      grind
    rw [hf]
  choose μ _ hμ using fun i : J ↦ (d i.val • T).exists_hasLevyTriplet
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (hμ i).isProbabilityMeasure
  obtain ⟨Ω, m, P, Y, hm, hY, hind, _⟩ := exists_hasLaw_indepFun (fun _ ↦ ℝ) μ
  refine ⟨Ω, m, P, fun t ω ↦ ∑ i ∈ S t, Y i ω, fun t ↦ Finset.measurable_sum _ fun i _ ↦ hm i,
    fun ω ↦ by simp [hS0], hind.hasIndepIncrements_finsetSum (fun i ↦ (hm i).aemeasurable) hS, ?_⟩
  intro s hs t ht hst
  have hlen : ∑ i ∈ S t \ S s, d i.val = t - s := by
    refine Eq.symm (tsub_eq_of_eq_add ?_)
    simpa only [hd s hs, hd t ht] using (sum_sdiff (hS hst) (f := fun i ↦ d i.val)).symm
  refine hasLevyTriplet_iff.mpr fun u ↦ ?_
  simp_rw [← sum_sdiff_eq_sub (hS hst)]
  rw [(hind.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ ↦ (hm i).aemeasurable),
    Finset.prod_apply, LevyTriplet.exponent_smul, ← hlen]
  simp_rw [(hY _).map_eq, (hμ _).charFun_eq, LevyTriplet.exponent_smul]
  rw [← Complex.exp_sum, ← sum_mul, NNReal.coe_sum, Complex.ofReal_sum]

/-- A path measure whose restriction to each finite grid agrees in law with a process
having the prescribed increment triplets on that grid. -/
private theorem exists_grid_limit (T : LevyTriplet) :
    ∃ Q : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure Q ∧
      ∀ I : Finset ℝ≥0, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IdentDistrib (fun ω (i : I) ↦ X i ω) (fun ω (i : I) ↦ ω i.val) P Q ∧
        (∀ ω, X 0 ω = 0) ∧ HasIndepIncrements X P ∧
        ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
          HasLevyTriplet (P.map fun ω ↦ X t ω - X s ω) ((t - s) • T) := by
  choose Ω m P X hm h0 hind hlaw using exists_grid_process T
  let : ∀ I, MeasurableSpace (Ω I) := m
  have : ∀ I, IsProbabilityMeasure (P I) := fun I ↦ (hind I).isProbabilityMeasure
  let F (I : Finset ℝ≥0) := (P I).map (fun ω (i : I) ↦ X I i ω)
  have hmeas (I : Finset ℝ≥0) : Measurable (fun ω (i : I) ↦ X I i ω) :=
    Measurable.of_eval fun i ↦ hm I i
  have : ∀ I, IsProbabilityMeasure (F I) := fun I ↦ by unfold F; infer_instance
  have hF : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) F := by
    intro I J hJI
    -- Adjoin time zero to the smaller grid to apply uniqueness, even when J is empty.
    let τ : WithBot J → ℝ≥0 := WithBot.recBotCoe 0 fun i ↦ i.val
    have hτ : Monotone τ := by
      intro i j hij
      induction i using WithBot.recBotCoe with
      | bot => exact zero_le
      | coe i =>
        obtain ⟨j, rfl, h⟩ := WithBot.coe_le_iff.mp hij
        exact h
    have hmem (i : WithBot J) : τ i ∈ insert 0 J := by
      induction i using WithBot.recBotCoe with
      | bot => exact mem_insert_self _ _
      | coe i => exact mem_insert_of_mem i.property
    have hi (K) : HasIndepIncrements (fun i ↦ X K (τ i)) (P K) :=
      fun n t ht ↦ hind K n (τ ∘ t) (hτ.comp ht)
    have h := (hi J).identDistrib (hi I) (fun _ ↦ hm J _) (fun _ ↦ hm I _)
      (ae_of_all _ (h0 J)) (ae_of_all _ (h0 I)) fun s t hst ↦
        ⟨((hm J _).sub (hm J _)).aemeasurable, ((hm I _).sub (hm I _)).aemeasurable,
          (hlaw J _ (hmem s) _ (hmem t) (hτ hst)).measure_eq
            (hlaw I _ (insert_subset_insert 0 hJI (hmem s)) _
              (insert_subset_insert 0 hJI (hmem t)) (hτ hst))⟩
    unfold F
    rw [Measure.map_map (measurable_restrict₂ (X := fun _ ↦ ℝ) hJI) (hmeas I)]
    exact (h.comp (u := fun f (i : J) ↦ f ↑i) (by fun_prop)).map_eq
  refine ⟨projectiveLimit F hF, inferInstance, fun I ↦ ⟨Ω I, m I, P I, X I,
    ⟨(hmeas I).aemeasurable, I.measurable_restrict.aemeasurable,
      (isProjectiveLimit_projectiveLimit hF I).symm⟩, h0 I, hind I, ?_⟩⟩
  exact fun _ hs _ ht ↦ hlaw I _ (mem_insert_of_mem hs) _ (mem_insert_of_mem ht)

/-- Shrinking intervals have increments converging weakly to zero, hence in probability.
Using the ordered endpoints handles approach from either side. -/
private theorem tendstoInMeasure_of_hasLevyTriplet_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : LevyTriplet}
    (hm : ∀ t, AEMeasurable (X t) P)
    (h : ∀ s t, s ≤ t → HasLevyTriplet (P.map fun ω ↦ X t ω - X s ω) ((t - s) • T))
    (t : ℝ≥0) : TendstoInMeasure P X (𝓝 t) (X t) := by
  let D (s : ℝ≥0) (ω : Ω) := X (max s t) ω - X (min s t) ω
  have hD (s) : AEMeasurable (D s) P := (hm _).sub (hm _)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (hD t)).mp
    (h _ _ min_le_max).isProbabilityMeasure
  have hweak : TendstoInDistribution D (𝓝 t) (D t) (fun _ ↦ P) P := by
    refine (tendstoInDistribution_iff_forall_seq_tendsto hD (hD t)).mpr fun u hu ↦
      .of_tendsto_charFun (fun n ↦ hD (u n)) (hD t) fun v ↦ ?_
    have hcf (s) := (h (min s t) (max s t) min_le_max).charFun_eq v
    simp only [D, hcf, LevyTriplet.exponent_smul]
    exact ((by fun_prop : Continuous fun s : ℝ≥0 ↦
      Complex.exp (((max s t - min s t : ℝ≥0) : ℂ) * T.exponent v)).tendsto t).comp hu
  refine tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_
  let A := {x : ℝ | ε ≤ ‖x‖}
  have hA : IsClosed A := isClosed_le continuous_const continuous_norm
  have hzero : P (D t ⁻¹' A) = 0 := by simp [D, A, Set.preimage, hε.not_ge]
  have hlim := hweak.tendsto_measure_preimage_of_null_frontier (s := A)
    (measure_mono_null (Set.preimage_mono hA.frontier_subset) hzero)
  rw [hzero] at hlim
  refine hlim.congr fun s ↦ congrArg P ?_
  ext ω
  rcases le_total s t with hst | hts
  · simp [D, A, max_eq_right hst, min_eq_left hst, norm_sub_rev]
  · simp [D, A, max_eq_left hts, min_eq_right hts]

/-- **Existence in law of Lévy processes.** For every Lévy–Khintchine triplet `T` there is a
probability measure `Q` on the path space `ℝ≥0 → ℝ`, with the product σ-algebra, under which the
coordinate process `(ω ↦ ω t)_t` is a Lévy process in law whose law at time `1` has triplet
`T`. -/
public theorem exists_isLevyProcessInLaw (T : LevyTriplet) :
    ∃ Q : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure Q ∧
      IsLevyProcessInLaw (fun t ω ↦ ω t) Q ∧ HasLevyTriplet (Q.map fun ω ↦ ω 1) T := by
  obtain ⟨Q, hQ, hgrid⟩ := exists_grid_limit T
  have h0 : ∀ᵐ ω ∂Q, ω 0 = 0 := by
    obtain ⟨Ω, m, P, X, h, hz, -⟩ := hgrid {0}
    let i : ↥({0} : Finset ℝ≥0) := ⟨0, by simp⟩
    exact (h.comp (measurable_pi_apply i)).ae_snd
      (p := fun x ↦ x = 0) (measurableSet_singleton _) (ae_of_all _ hz)
  have hsub (s t : ℝ≥0) (hst : s ≤ t) :
      HasLevyTriplet (Q.map fun ω ↦ ω t - ω s) ((t - s) • T) := by
    obtain ⟨Ω, m, P, X, h, _, _, hT⟩ := hgrid {s, t}
    let i : ↥({s, t} : Finset ℝ≥0) := ⟨s, by simp⟩
    let j : ↥({s, t} : Finset ℝ≥0) := ⟨t, by simp⟩
    have heq : P.map (fun ω ↦ X t ω - X s ω) = Q.map (fun ω ↦ ω t - ω s) :=
      (h.comp ((measurable_pi_apply j).sub (measurable_pi_apply i))).map_eq
    rw [← heq]
    exact hT s (by simp) t (by simp) hst
  have heval (t : ℝ≥0) : HasLevyTriplet (Q.map fun ω ↦ ω t) (t • T) := by
    have heq : (fun ω ↦ ω t - ω 0) =ᵐ[Q] fun ω ↦ ω t := by
      filter_upwards [h0] with ω hω using by simp [hω]
    simpa only [Measure.map_congr heq, tsub_zero] using hsub 0 t zero_le
  refine ⟨Q, hQ, ⟨measurable_pi_apply, h0, ?_, ?_,
    tendstoInMeasure_of_hasLevyTriplet_sub (fun i ↦ (measurable_pi_apply i).aemeasurable) hsub⟩,
    by simpa using heval 1⟩
  · -- Read all increments from the same finite vector, including repeated times.
    intro n t ht
    let I := univ.image t
    obtain ⟨Ω, m, P, X, h, _, hind, _⟩ := hgrid I
    exact (hind.comp_monotone (Subtype.val_monotone (· ∈ I))).of_identDistrib h n
      (fun i ↦ ⟨t i, mem_image_of_mem t (mem_univ _)⟩) ht
  · intro s t
    have h := hsub s (s + t) le_self_add
    rw [add_tsub_cancel_left] at h
    exact ⟨((measurable_pi_apply (s + t)).sub (measurable_pi_apply s)).aemeasurable,
      (measurable_pi_apply t).aemeasurable, h.measure_eq (heval t)⟩

/-- **Every infinitely divisible law is the law at time `1` of a Lévy process in law.** For an
infinitely divisible law `ν` on `ℝ` there is a probability measure `Q` on the path space
`ℝ≥0 → ℝ`, with the product σ-algebra, under which the coordinate process is a Lévy process in law
and has law `ν` at time `1`. -/
public theorem IsInfinitelyDivisible.exists_isLevyProcessInLaw_map_one_eq {ν : Measure ℝ}
    (hν : IsInfinitelyDivisible ν) :
    ∃ Q : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure Q ∧ IsLevyProcessInLaw (fun t ω ↦ ω t) Q ∧
      Q.map (fun ω ↦ ω 1) = ν := by
  obtain ⟨T, hT⟩ := hν.exists_hasLevyTriplet
  obtain ⟨Q, hQ, hX, hQT⟩ := exists_isLevyProcessInLaw T
  exact ⟨Q, hQ, hX, hQT.measure_eq hT⟩

end TauCeti
