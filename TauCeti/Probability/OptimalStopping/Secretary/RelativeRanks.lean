/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.UniformOn
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import TauCeti.Algebra.BigOperators.Field
public import TauCeti.Probability.OptimalStopping.LastSuccessReward
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Martingale.OptionalSampling

/-!
# Relative ranks and the reward of the secretary problem

In the secretary problem, `n` candidates arrive one at a time, numbered `0, …, n - 1` in order of
arrival. The *relative rank* `R i` of candidate `i` is the number of earlier candidates better
than it, a value in `{0, …, i}`; candidate `i` is *relatively best* when `R i = 0`. When the
candidates arrive in a uniformly random order, the relative ranks are independent and `R i` is
uniform on `{0, …, i}`; this file takes that as its hypothesis `TauCeti.IsRelativeRanks`.

Decisions may use only the relative ranks seen so far, that is the natural filtration
`TauCeti.rankFiltration` of `R`. Candidate `i` is the best of all exactly when it is relatively
best and no later candidate is, so the reward for stopping at `i` is
`TauCeti.secretaryReward n R i`, the indicator of that event: the reward
`TauCeti.lastSuccessReward` for stopping on the last success, a success being a relatively best
candidate. It is not adapted to the filtration.

Under this rank law, if the ranks are measurable, the first candidate of a nonempty pool is
almost surely relatively best, and each rank before the horizon is independent of the
information available strictly earlier.
The main result replaces the reward by an adapted one. Given the ranks up to `i`, the
conditional probability that candidate `i` is the best of all is `(i + 1) / n` on the event
`R i = 0`, and `0` off it. This is `TauCeti.secretaryAdaptedReward n R i`, and the two rewards have
the same expected value at every bounded stopping time. The secretary problem therefore becomes a
finite-horizon optimal stopping problem for an adapted reward, to which the Snell envelope applies.

## Main definitions

* `TauCeti.IsRelativeRanks μ n R`: `R 0, …, R (n - 1)` are independent under `μ` and `R i` is
  uniform on `{0, …, i}`.
* `TauCeti.rankFiltration R hR`: the natural filtration of the relative ranks.
* `TauCeti.secretaryReward n R`: the indicator that candidate `i < n` is relatively best and no
  later candidate is.
* `TauCeti.secretaryAdaptedReward n R`: `(i + 1) / n` when `i < n` and `R i = 0`, and `0`
  otherwise.

## Main results

* `TauCeti.IsRelativeRanks.ae_rank_zero_eq_zero` gives the first record almost surely for
  `n ≥ 1` when the event is null-measurable.
* `TauCeti.IsRelativeRanks.indep_comap_rankFiltration` gives independence of rank `j < n`
  from the rank filtration at `i < j` for measurable ranks.
* `TauCeti.IsRelativeRanks.hasLaw_rank`: for `i < n`, if `R i` is almost everywhere measurable,
  the law of `R i` is the uniform measure on `{0, …, i}`.
* `TauCeti.IsRelativeRanks.ae_rank_le`, `TauCeti.IsRelativeRanks.integral_comp_rank`: under the same
  hypotheses, `R i` is almost surely at most `i`, and the expectation of a function of `R i` is its
  average over `{0, …, i}`.
* `TauCeti.IsRelativeRanks.measureReal_rank_ne_zero`: candidate `i < n` fails to be relatively
  best with probability `i / (i + 1)`.
* `TauCeti.IsRelativeRanks.measureReal_forall_ne_zero`: the probability that no candidate after
  `i < n` is relatively best is `(i + 1) / n`.
* `TauCeti.condExp_secretaryReward`: the conditional expectation of the reward at `i` given the
  ranks up to `i` is the adapted reward at `i`.
* `TauCeti.integral_stoppedValue_secretaryReward`: the two rewards have the same expected value
  at every bounded stopping time of the rank filtration.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 2, §2.1, p. 2.2: the independence
  and uniformity of the relative ranks, and equation (2) for the reduced reward.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n i : ℕ} {R : ℕ → Ω → ℕ}

/-- `R` is a sequence of relative ranks of `n` candidates in uniformly random order: the ranks
`R 0, …, R (n - 1)` are independent under `μ`, and for `i < n` the rank `R i` is uniform on
`{0, …, i}`. The values of `R i` for `i ≥ n` play no role. -/
structure IsRelativeRanks (μ : Measure Ω) (n : ℕ) (R : ℕ → Ω → ℕ) : Prop where
  /-- The ranks of the `n` candidates are independent. -/
  iIndepFun_rank : iIndepFun (fun i : Fin n ↦ R i) μ
  /-- The rank of candidate `i < n` takes each value `k ≤ i` with probability `1 / (i + 1)`. -/
  measure_rank_eq : ∀ i < n, ∀ k ≤ i, μ {ω | R i ω = k} = ((i : ENNReal) + 1)⁻¹

/-- The natural filtration of the relative ranks: the information carried by `R 0, …, R i` at
time `i`. -/
noncomputable def rankFiltration (R : ℕ → Ω → ℕ) (hR : ∀ i, Measurable (R i)) : Filtration ℕ m0 :=
  Filtration.natural R fun i ↦ (hR i).stronglyMeasurable

/-- The reward of the secretary problem: the indicator that candidate `i < n` is relatively best
and no later candidate is, that is, that candidate `i` is the best of all. It is the reward
`TauCeti.lastSuccessReward` for stopping on the last relatively best candidate, and is `0` for
`i ≥ n`. -/
noncomputable def secretaryReward (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) : Ω → ℝ :=
  lastSuccessReward n (fun j ↦ {ω | R j ω = 0}) i

/-- The adapted reward of the secretary problem: `(i + 1) / n` when `i < n` and candidate `i` is
relatively best, and `0` otherwise. It is the conditional probability that candidate `i` is the
best of all given the relative ranks up to `i` (`TauCeti.condExp_secretaryReward`). -/
noncomputable def secretaryAdaptedReward (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) : Ω → ℝ :=
  {ω | i < n ∧ R i ω = 0}.indicator fun _ ↦ ((i : ℝ) + 1) / n

/-- The rank filtration at time `i` is generated by the ranks `R j` with `j ≤ i`. -/
theorem rankFiltration_apply (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    rankFiltration R hR i = ⨆ j ≤ i, MeasurableSpace.comap (R j) inferInstance :=
  (rfl)

/-- The rank `R j` is measurable for the rank filtration at every time `i ≥ j`. -/
theorem measurable_rankFiltration (hR : ∀ i, Measurable (R i)) {i j : ℕ} (hji : j ≤ i) :
    Measurable[rankFiltration R hR i] (R j) := by
  rw [rankFiltration_apply]
  exact Measurable.of_comap_le (le_iSup₂_of_le j hji le_rfl)

/-- The reward of the secretary problem is the reward `TauCeti.lastSuccessReward` for stopping
on the last relatively best candidate. -/
theorem secretaryReward_def (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) :
    secretaryReward n R i = lastSuccessReward n (fun j ↦ {ω | R j ω = 0}) i :=
  (rfl)

/-- The adapted reward of the secretary problem as an indicator. -/
theorem secretaryAdaptedReward_def (n : ℕ) (R : ℕ → Ω → ℕ) (i : ℕ) :
    secretaryAdaptedReward n R i = {ω | i < n ∧ R i ω = 0}.indicator fun _ ↦ ((i : ℝ) + 1) / n :=
  (rfl)

/-- There is no adapted reward for stopping after the last candidate. -/
theorem secretaryAdaptedReward_of_le (h : n ≤ i) : secretaryAdaptedReward n R i = 0 := by
  ext ω
  simp [secretaryAdaptedReward_def, Nat.not_lt.2 h]

/-- The adapted reward of the secretary problem is adapted to the rank filtration. -/
theorem stronglyAdapted_secretaryAdaptedReward (hR : ∀ i, Measurable (R i)) :
    StronglyAdapted (rankFiltration R hR) (secretaryAdaptedReward n R) := fun i ↦ by
  rw [secretaryAdaptedReward_def, Set.ofPred_and]
  exact stronglyMeasurable_const.indicator ((MeasurableSet.const _).inter
    (measurable_rankFiltration hR le_rfl (measurableSet_singleton 0)))

/-- The adapted reward of the secretary problem is integrable for a finite measure. -/
theorem integrable_secretaryAdaptedReward [IsFiniteMeasure μ] (hR : ∀ i, Measurable (R i))
    (i : ℕ) : Integrable (secretaryAdaptedReward n R i) μ := by
  rw [secretaryAdaptedReward_def, Set.ofPred_and]
  exact (integrable_const _).indicator
    ((MeasurableSet.const _).inter (hR i (measurableSet_singleton 0)))

namespace IsRelativeRanks

/-- Relative ranks live on a probability space. -/
theorem isProbabilityMeasure (h : IsRelativeRanks μ n R) : IsProbabilityMeasure μ :=
  h.iIndepFun_rank.isProbabilityMeasure

/-- The rank of candidate `i < n` takes each value `k ≤ i` with probability `1 / (i + 1)`. -/
theorem measureReal_rank_eq (h : IsRelativeRanks μ n R) (hi : i < n) {k : ℕ} (hk : k ≤ i) :
    μ.real {ω | R i ω = k} = ((i : ℝ) + 1)⁻¹ := by
  rw [measureReal_def, h.measure_rank_eq i hi k hk, ENNReal.toReal_inv]
  norm_cast

/-- The first candidate in a nonempty pool is almost surely a record, provided the event
is null-measurable. The rank law alone gives its outer measure. -/
theorem ae_rank_zero_eq_zero (h : IsRelativeRanks μ n R) (hn : n ≠ 0)
    (hm : NullMeasurableSet {ω | R 0 ω = 0} μ) : ∀ᵐ ω ∂μ, R 0 ω = 0 := by
  have := h.isProbabilityMeasure
  apply (mem_ae_iff_prob_eq_one₀ hm).mpr
  simp [h.measure_rank_eq 0 (Nat.pos_of_ne_zero hn) 0 le_rfl]

/-- For `i < n`, if the rank `R i` is almost everywhere measurable, its law is the uniform measure
on `{0, …, i}`. -/
theorem hasLaw_rank (h : IsRelativeRanks μ n R) (hR : AEMeasurable (R i) μ) (hi : i < n) :
    HasLaw (R i) (uniformOn (Finset.range (i + 1) : Set ℕ)) μ := by
  have := h.isProbabilityMeasure
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hR).2 ‹_›
  refine ⟨hR, ?_⟩
  have hmass {k : ℕ} (hk : k ∈ Finset.range (i + 1)) :
      μ.map (R i) {k} = ((i : ENNReal) + 1)⁻¹ := by
    rw [Measure.map_apply_of_aemeasurable hR (measurableSet_singleton k)]
    exact h.measure_rank_eq i hi k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  -- The values `0, …, i` already carry the whole mass.
  have hone : μ.map (R i) (Finset.range (i + 1) : Set ℕ) = 1 := by
    rw [← sum_measure_singleton, Finset.sum_congr rfl fun k hk ↦ hmass hk, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
    exact ENNReal.mul_inv_cancel (by simp) (by finiteness)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Finset.uniformOn_coe_finset_apply_singleton]
  split_ifs with hk
  · simpa using hmass hk
  · exact measure_mono_null (by simpa using hk) ((prob_compl_eq_zero_iff (by measurability)).2 hone)

/-- For `i < n`, if the rank `R i` is almost everywhere measurable, it is almost surely at most
`i`. -/
theorem ae_rank_le (h : IsRelativeRanks μ n R) (hR : AEMeasurable (R i) μ) (hi : i < n) :
    ∀ᵐ ω ∂μ, R i ω ≤ i := by
  have hU : ∀ᵐ k ∂uniformOn (Finset.range (i + 1) : Set ℕ), k ≤ i := by
    filter_upwards [ae_cond_mem (Finset.range (i + 1)).measurableSet] with k hk
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [← (h.hasLaw_rank hR hi).map_eq] at hU
  exact ae_of_ae_map hR hU

/-- For `i < n`, if the rank `R i` is almost everywhere measurable, the expectation of a function
of `R i` is its average over `{0, …, i}`. -/
theorem integral_comp_rank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsRelativeRanks μ n R) (hR : AEMeasurable (R i) μ) (hi : i < n) (f : ℕ → E) :
    ∫ ω, f (R i ω) ∂μ = ((i : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (i + 1), f k := by
  simpa using (h.hasLaw_rank hR hi).integral_comp_uniformOn_finset f

/-- Events determined by the ranks of distinct candidates below `n` are independent: the
probability that `R j ∈ t j` for every `j` in a finite set of candidates below `n` is the product of
the probabilities. -/
theorem measure_inter_preimage_eq_mul (h : IsRelativeRanks μ n R) {S : Finset ℕ}
    (hS : ∀ j ∈ S, j < n) (t : ℕ → Set ℕ) :
    μ (⋂ j ∈ S, R j ⁻¹' t j) = ∏ j ∈ S, μ (R j ⁻¹' t j) := by
  -- Transport `S` to a finite set of indices in `Fin n`.
  set T : Finset (Fin n) := Finset.univ.filter fun k ↦ (k : ℕ) ∈ S
  have hT : T.map Fin.valEmbedding = S := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      T]
    exact ⟨fun ⟨_, hk, hkj⟩ ↦ hkj ▸ hk, fun hj ↦ ⟨⟨j, hS j hj⟩, hj, rfl⟩⟩
  have hinter : ⋂ j ∈ T.map Fin.valEmbedding, R j ⁻¹' t j = ⋂ k ∈ T, R k ⁻¹' t k := by
    ext ω
    simp
  rw [← hT, Finset.prod_map, hinter]
  exact h.iIndepFun_rank.measure_inter_preimage_eq_mul T (sets := fun k ↦ t k)
    fun _ _ ↦ MeasurableSet.of_discrete

/-- Candidate `i < n` fails to be relatively best with probability `i / (i + 1)`. -/
theorem measureReal_rank_ne_zero (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (hi : i < n) : μ.real {ω | R i ω ≠ 0} = (i : ℝ) / (i + 1) := by
  have := h.isProbabilityMeasure
  have hm : MeasurableSet {ω | R i ω = 0} := hR i (measurableSet_singleton 0)
  have hset : {ω | R i ω ≠ 0} = {ω | R i ω = 0}ᶜ := (Set.compl_ofPred _).symm
  rw [hset, probReal_compl_eq_one_sub hm,
    h.measureReal_rank_eq hi (Nat.zero_le i)]
  field_simp
  ring

/-- The probability that no candidate after `i < n` is relatively best is `(i + 1) / n`. -/
theorem measureReal_forall_ne_zero (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (hi : i < n) : μ.real {ω | ∀ j ∈ Finset.Ioo i n, R j ω ≠ 0} = ((i : ℝ) + 1) / n := by
  have hset : {ω | ∀ j ∈ Finset.Ioo i n, R j ω ≠ 0} = ⋂ j ∈ Finset.Ioo i n, R j ⁻¹' {0}ᶜ := by
    ext ω
    simp
  rw [hset, measureReal_def,
    h.measure_inter_preimage_eq_mul (fun j hj ↦ (Finset.mem_Ioo.1 hj).2), ENNReal.toReal_prod]
  have hfactor : ∀ j ∈ Finset.Ioo i n, (μ (R j ⁻¹' {0}ᶜ)).toReal = (j : ℝ) / (j + 1) := by
    intro j hj
    simp only [← measureReal_def, Set.preimage, Set.mem_compl_singleton_iff]
    exact h.measureReal_rank_ne_zero hR (Finset.mem_Ioo.1 hj).2
  -- The product telescopes.
  rw [Finset.prod_congr rfl hfactor, ← Finset.Ico_add_one_left_eq_Ioo,
    Finset.prod_Ico_div_add_one (by omega) (by omega), Nat.cast_add_one]

end IsRelativeRanks

/-- The ranks of the candidates after `i < n` are independent of the ranks up to `i`. -/
private theorem IsRelativeRanks.indep_rankFiltration (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) (hi : i < n) :
    Indep (⨆ k ∈ {k : Fin n | i < k}, MeasurableSpace.comap (R k) inferInstance)
      (rankFiltration R hR i) μ := by
  have hindep := indep_iSup_of_disjoint (fun k : Fin n ↦ (hR k).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 h.iIndepFun_rank)
    (S := {k : Fin n | i < k}) (T := {k : Fin n | (k : ℕ) ≤ i})
    (Set.disjoint_left.2 fun k hlt hle ↦ Nat.not_le.2 hlt hle)
  refine indep_of_indep_of_le_right hindep ?_
  rw [rankFiltration_apply]
  exact iSup₂_le fun j hj ↦ le_iSup₂_of_le (⟨j, hj.trans_lt hi⟩ : Fin n) hj le_rfl

/-- Each measurable relative rank at a time `j < n` is independent of all the information in
the rank filtration at any earlier time `i`. -/
theorem IsRelativeRanks.indep_comap_rankFiltration (h : IsRelativeRanks μ n R)
    (hR : ∀ k, Measurable (R k)) {j : ℕ} (hij : i < j) (hj : j < n) :
    Indep (MeasurableSpace.comap (R j) inferInstance) (rankFiltration R hR i) μ := by
  refine indep_of_indep_of_le_left (h.indep_rankFiltration hR (hij.trans hj)) ?_
  exact le_iSup₂_of_le (⟨j, hj⟩ : Fin n) hij le_rfl

/-- **The adapted reward of the secretary problem.** Given the relative ranks up to `i`, the
conditional probability that candidate `i` is the best of all is `(i + 1) / n` if candidate `i`
is relatively best and `i < n`, and `0` otherwise.

See Ferguson, *Optimal Stopping and Applications*, §2.1, equation (2). -/
theorem condExp_secretaryReward (hR : ∀ j, Measurable (R j)) (h : IsRelativeRanks μ n R)
    (i : ℕ) :
    μ[secretaryReward n R i | rankFiltration R hR i] =ᵐ[μ] secretaryAdaptedReward n R i := by
  have := h.isProbabilityMeasure
  rcases le_or_gt n i with hni | hin
  · rw [secretaryReward_def, lastSuccessReward_of_le hni, secretaryAdaptedReward_of_le hni,
      condExp_zero]
  -- Candidate `i` is the best of all when it is relatively best (the event `A`, determined by the
  -- ranks up to `i`) and no later candidate is (the event `B`, independent of them).
  set A := {ω | R i ω = 0}
  set B := {ω | ∀ j ∈ Finset.Ioo i n, R j ω ≠ 0}
  set m₁ := ⨆ k ∈ {k : Fin n | i < k}, MeasurableSpace.comap (R k) inferInstance
  have hreward : secretaryReward n R i = A.indicator (B.indicator 1) := by
    rw [secretaryReward_def, lastSuccessReward_of_lt hin, Set.indicator_indicator]
    congr 1
    ext ω
    simp [A, B]
  have hadapted : secretaryAdaptedReward n R i = A.indicator fun _ ↦ ((i : ℝ) + 1) / n := by
    ext ω
    simp [A, secretaryAdaptedReward_def, Set.indicator_apply, hin]
  have hA : MeasurableSet[rankFiltration R hR i] A :=
    measurable_rankFiltration hR le_rfl (measurableSet_singleton 0)
  have hB : MeasurableSet[m₁] B := by
    simp only [B, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ ?_
    have hjn := (Finset.mem_Ioo.1 hj).2
    refine (le_iSup₂_of_le (⟨j, hjn⟩ : Fin n) (Finset.mem_Ioo.1 hj).1 le_rfl : _ ≤ m₁) _ ?_
    exact (comap_measurable (R j) (measurableSet_singleton 0)).compl
  have hm₁ : m₁ ≤ m0 := iSup₂_le fun k _ ↦ (hR k).comap_le
  have hBint : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator (hm₁ _ hB)
  have hconst : μ[B.indicator (1 : Ω → ℝ) | rankFiltration R hR i] =ᵐ[μ]
      fun _ ↦ ((i : ℝ) + 1) / n := by
    refine (condExp_indep_eq hm₁ ((rankFiltration R hR).le i)
      (stronglyMeasurable_one.indicator hB) (h.indep_rankFiltration hR hin)).trans ?_
    rw [integral_indicator_one (hm₁ _ hB), h.measureReal_forall_ne_zero hR hin]
  rw [hreward, hadapted]
  filter_upwards [condExp_indicator hBint hA, hconst] with ω hω hcω
  rw [hω]
  by_cases hωA : ω ∈ A
  · simp [Set.indicator_of_mem hωA, hcω]
  · simp [Set.indicator_of_notMem hωA]

/-- **Reduction of the secretary problem to an adapted reward.** At every bounded stopping time
of the rank filtration, the probability of selecting the best candidate is the expected value of
the adapted reward `TauCeti.secretaryAdaptedReward`.

See Ferguson, *Optimal Stopping and Applications*, §2.1, equation (2). -/
theorem integral_stoppedValue_secretaryReward (hR : ∀ j, Measurable (R j))
    (h : IsRelativeRanks μ n R) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (rankFiltration R hR) τ)
    {N : ℕ} (hτN : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue (secretaryReward n R) τ ω ∂μ =
      ∫ ω, stoppedValue (secretaryAdaptedReward n R) τ ω ∂μ := by
  have := h.isProbabilityMeasure
  refine hτ.integral_stoppedValue_eq_of_condExp_ae_eq hτN (fun i _ ↦ ?_)
    fun i _ ↦ condExp_secretaryReward hR h i
  rw [secretaryReward_def]
  exact integrable_lastSuccessReward fun j _ ↦ (hR j (measurableSet_singleton 0)).nullMeasurableSet

end TauCeti
