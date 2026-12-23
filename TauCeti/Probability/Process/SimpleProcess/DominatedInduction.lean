/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SimpleProcess.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation
import TauCeti.Probability.Process.SimpleProcess.Density

/-!
# Dominated induction for predictable processes

Let `D` be a set of processes such that every simple process is dominated in norm by a member of
`D`. A property of processes which holds for the simple processes, is stable under sums, and is
stable under the pointwise limits of sequences dominated by a member of `D`, holds for every
predictable process dominated by a member of `D`
(`MeasureTheory.IsStronglyPredictable.induction_of_dominated`).

The limits in the last stability property are those of the dominated convergence theorem of
stochastic integration, where `D` is a set of integrable processes. The predictable process need not
be bounded, and `D` need not contain any nonzero constant process. When `D` is the set of the
constant processes, this is the monotone class principle for bounded predictable processes.

The time index is a linear order with a least element and a countable cofinal sequence. The last
condition cannot be omitted: a simple process vanishes after some time, and if every sequence of
times is bounded, then so does every pointwise limit of a sequence of simple processes. It is not
needed for the predictable processes which vanish after some time
(`MeasureTheory.IsStronglyPredictable.induction_of_dominated_of_forall_lt_eq_zero`).

## References

* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Integral/Induction.lean` by Rémy Degenne, declarations
`IsControlIntegrable.induction_of_norm_le` and `IsControlIntegrable.induction`. There, the
dominating processes are the constants and the processes integrable with respect to a given
increasing process.
-/

public section

open Function Set TauCeti
open Filter hiding curry
open scoped Topology

namespace MeasureTheory.IsStronglyPredictable

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [Norm E']

/-- Dominated induction for the indicators, times a constant, of the part up to time `T` of
predictable sets. -/
private theorem induction_indicator_inter_Iic {D : Set (ι → Ω → E')} {motive : (ι → Ω → E) → Prop}
    (dominated_simple : ∀ W : SimpleProcess E 𝓕, ∃ Φ ∈ D, ∀ t ω, ‖W t ω‖ ≤ ‖Φ t ω‖)
    (simple : ∀ W : SimpleProcess E 𝓕, motive W)
    (add : ∀ ⦃V W : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V → IsStronglyPredictable 𝓕 W →
      motive V → motive W → motive (V + W))
    (lim : ∀ ⦃W : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃Φ : ι → Ω → E'⦄,
      (∀ n, IsStronglyPredictable 𝓕 (W n)) → Φ ∈ D → (∀ n t ω, ‖W n t ω‖ ≤ ‖Φ t ω‖) →
      (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) → (∀ n, motive (W n)) → motive V)
    (T : ι) {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) (c : E) :
    motive (curry ((S ∩ Iic T ×ˢ univ).indicator fun _ ↦ c)) := by
  have h_simple {S : Set (ι × Ω)} {c : E} : (∃ W : SimpleProcess E 𝓕,
      uncurry ⇑W = S.indicator fun _ ↦ c) → motive (curry (S.indicator fun _ ↦ c)) := by
    rintro ⟨W, hW⟩
    rw [← hW, curry_uncurry]
    exact simple W
  have hT : MeasurableSet[𝓕.predictable] (Iic T ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Iic_prod T .univ
  have hpred {S : Set (ι × Ω)} (hS : MeasurableSet[𝓕.predictable] S) (c : E) :
      IsStronglyPredictable 𝓕 (curry ((S ∩ Iic T ×ˢ univ).indicator fun _ ↦ c)) :=
    (isStronglyPredictable_const 𝓕 c).indicator (hS.inter hT)
  induction S, hS using MeasurableSpace.induction_on_inter
    rfl 𝓕.isPiSystem_predictable_generators generalizing c with
  | empty => exact h_simple ⟨0, by simp [uncurry_def]⟩
  | basic R hR =>
    exact h_simple (SimpleProcess.exists_eq_indicator_of_mem_elementarySets
      (𝓕.inter_Iic_prod_univ_mem_elementarySets hR T) c)
  | compl R hR ih =>
    have h_eq : curry ((Rᶜ ∩ Iic T ×ˢ univ).indicator fun _ ↦ c) =
        curry ((Iic T ×ˢ (univ : Set Ω)).indicator fun _ ↦ c) +
          curry ((R ∩ Iic T ×ˢ univ).indicator fun _ ↦ -c) := by
      ext t ω
      by_cases hR : (t, ω) ∈ R <;> by_cases ht : t ≤ T <;> simp [curry, hR, ht]
    rw [h_eq]
    exact add ((isStronglyPredictable_const 𝓕 c).indicator hT) (hpred hR _)
      (h_simple (𝓕.exists_simpleProcess_eq_indicator_Iic_prod_univ T c)) (ih _)
  | iUnion f hf_disj hf ih =>
    -- the indicator of the union is the limit of the indicators of the finite unions, which are
    -- dominated by the simple process equal to `c` up to time `T`
    have h_meas (n : ℕ) : MeasurableSet[𝓕.predictable] (accumulate f n) :=
      .biUnion (to_countable _) fun i _ ↦ hf i
    have h_fin (n : ℕ) : motive (curry ((accumulate f n ∩ Iic T ×ˢ univ).indicator fun _ ↦ c)) := by
      induction n with
      | zero => simpa only [accumulate_zero_nat] using ih 0 c
      | succ n ihn =>
        rw [accumulate_succ, union_inter_distrib_right, indicator_union_of_disjoint
          ((disjoint_accumulate hf_disj n.lt_succ_self).mono inter_subset_left inter_subset_left)]
        exact add (hpred (h_meas n) c) (hpred (hf _) c) ihn (ih _ c)
    obtain ⟨W, hW⟩ := 𝓕.exists_simpleProcess_eq_indicator_Iic_prod_univ T c
    obtain ⟨Φ, hΦ, hWΦ⟩ := dominated_simple W
    refine lim (fun n ↦ hpred (h_meas n) c) hΦ (fun n t ω ↦ ?_) (fun t ω ↦ ?_) h_fin
    · refine le_trans ?_ (hWΦ t ω)
      rw [← uncurry_apply_pair ⇑W, hW]
      exact norm_indicator_le_of_subset inter_subset_right _ _
    · have h := (monotone_accumulate (s := f)).inter (monotone_const (c := Iic T ×ˢ univ))
      simpa only [iUnion_accumulate, ← iUnion_inter] using!
        (h.tendsto_indicator _ (fun _ ↦ c) (t, ω)).mono_right (pure_le_nhds _)

/-- **Dominated induction for predictable processes with a bounded horizon**: let `D` be a set of
processes such that every simple process is dominated in norm by a member of `D`. A property of
processes which holds for the simple processes, is stable under sums, and is stable under the
pointwise limits of sequences dominated by a member of `D`, holds for every predictable process
which is dominated by a member of `D` and vanishes after some time. The time index need not have a
countable cofinal sequence. -/
theorem induction_of_dominated_of_forall_lt_eq_zero
    {D : Set (ι → Ω → E')} {motive : (ι → Ω → E) → Prop}
    (dominated_simple : ∀ W : SimpleProcess E 𝓕, ∃ Φ ∈ D, ∀ t ω, ‖W t ω‖ ≤ ‖Φ t ω‖)
    (simple : ∀ W : SimpleProcess E 𝓕, motive W)
    (add : ∀ ⦃V W : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V → IsStronglyPredictable 𝓕 W →
      motive V → motive W → motive (V + W))
    (lim : ∀ ⦃W : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃Φ : ι → Ω → E'⦄,
      (∀ n, IsStronglyPredictable 𝓕 (W n)) → Φ ∈ D → (∀ n t ω, ‖W n t ω‖ ≤ ‖Φ t ω‖) →
      (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) → (∀ n, motive (W n)) → motive V)
    {V : ι → Ω → E} {Φ : ι → Ω → E'} (hV : IsStronglyPredictable 𝓕 V) (hΦ : Φ ∈ D)
    (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) {T : ι} (hT : ∀ t ω, T < t → V t ω = 0) : motive V := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  -- approximate `V` by simple functions dominated by `V`, stopped after the time `T`
  obtain ⟨s, hs_le, hs_lim⟩ := hV.stronglyMeasurable_uncurry.exists_simpleFunc_norm_le
  have hpred (f : SimpleFunc (ι × Ω) E) :
      IsStronglyPredictable 𝓕 (curry ((Iic T ×ˢ (univ : Set Ω)).indicator f)) :=
    .of_stronglyMeasurable_uncurry <| by
      rw [uncurry_curry]
      exact f.stronglyMeasurable.indicator (measurableSet_predictable_Iic_prod T .univ)
  refine lim (W := fun n ↦ curry ((Iic T ×ˢ univ).indicator (s n))) (fun n ↦ hpred _) hΦ
    (fun n t ω ↦ (norm_indicator_le_norm_self _ _).trans ((hs_le n (t, ω)).trans (hVΦ t ω)))
    (fun t ω ↦ ?_) fun n ↦ ?_
  · rcases le_or_gt t T with ht | ht
    · simpa [curry, ht] using hs_lim (t, ω)
    · simp [curry, ht, hT t ω ht]
  · induction s n using SimpleFunc.induction with
    | const c hS =>
      simpa only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.const_zero,
        FunLike.coe_zero, piecewise_eq_indicator, indicator_indicator, inter_comm] using!
        induction_indicator_inter_Iic dominated_simple simple add lim T hS c
    | add _ hf hg =>
      rw [FunLike.coe_add, indicator_add']
      exact add (hpred _) (hpred _) hf hg

/-- **Dominated induction for predictable processes**: let `D` be a set of processes such that every
simple process is dominated in norm by a member of `D`. A property of processes which holds for the
simple processes, is stable under sums, and is stable under the pointwise limits of sequences
dominated by a member of `D`, holds for every predictable process dominated by a member of `D`. -/
theorem induction_of_dominated [(atTop : Filter ι).IsCountablyGenerated]
    {D : Set (ι → Ω → E')} {motive : (ι → Ω → E) → Prop}
    (dominated_simple : ∀ W : SimpleProcess E 𝓕, ∃ Φ ∈ D, ∀ t ω, ‖W t ω‖ ≤ ‖Φ t ω‖)
    (simple : ∀ W : SimpleProcess E 𝓕, motive W)
    (add : ∀ ⦃V W : ι → Ω → E⦄, IsStronglyPredictable 𝓕 V → IsStronglyPredictable 𝓕 W →
      motive V → motive W → motive (V + W))
    (lim : ∀ ⦃W : ℕ → ι → Ω → E⦄ ⦃V : ι → Ω → E⦄ ⦃Φ : ι → Ω → E'⦄,
      (∀ n, IsStronglyPredictable 𝓕 (W n)) → Φ ∈ D → (∀ n t ω, ‖W n t ω‖ ≤ ‖Φ t ω‖) →
      (∀ t ω, Tendsto (W · t ω) atTop (𝓝 (V t ω))) → (∀ n, motive (W n)) → motive V)
    {V : ι → Ω → E} {Φ : ι → Ω → E'} (hV : IsStronglyPredictable 𝓕 V) (hΦ : Φ ∈ D)
    (hVΦ : ∀ t ω, ‖V t ω‖ ≤ ‖Φ t ω‖) : motive V := by
  -- `V` is the limit of the processes equal to `V` up to a time `u n` and to `0` after it
  obtain ⟨u, -, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hpred (n : ℕ) :
      IsStronglyPredictable 𝓕 (curry ((Iic (u n) ×ˢ (univ : Set Ω)).indicator (uncurry V))) :=
    hV.indicator (measurableSet_predictable_Iic_prod (u n) .univ)
  have h_le (n : ℕ) (t : ι) (ω : Ω) :
      ‖curry ((Iic (u n) ×ˢ (univ : Set Ω)).indicator (uncurry V)) t ω‖ ≤ ‖Φ t ω‖ :=
    (norm_indicator_le_norm_self _ _).trans (hVΦ t ω)
  refine lim hpred hΦ h_le (fun t ω ↦ tendsto_const_nhds.congr' ?_) fun n ↦
    (hpred n).induction_of_dominated_of_forall_lt_eq_zero dominated_simple simple add lim hΦ
      (h_le n) (T := u n) fun t ω ht ↦ by simp [curry, ht]
  filter_upwards [hu.eventually_ge_atTop t] with n hn
  simp [curry, hn]

end MeasureTheory.IsStronglyPredictable
