/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.OptimalStopping.Odds.LastSuccess
public import TauCeti.Probability.OptimalStopping.Odds.Threshold
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Process.StoppedValue

/-!
# Bruss's odds theorem

A gambler watches trials `0, …, n - 1` one at a time, trial `j` being a success when the
observation `X j` lies in a set `S`, with probability `p j`, and wins by stopping on the last
success. The information available at trial `i` is a filtration `𝓕 i` to which `X` is adapted; it
may carry more than the successes (the observations themselves, extra randomness, or other
variables observed alongside), as long as each trial `X (i + 1)` is independent of `𝓕 i`.

The odds theorem says that among all stopping times of `𝓕` that stop before `n`, the largest
probability of stopping on the last success is `oneSuccessProb p s n`, the probability of exactly
one success among trials `s, …, n - 1`, where `s = TauCeti.oddsThreshold p n` is the odds
threshold; and that the rule which stops on the first success from trial `s` on (at trial `n - 1` if
there is none) attains it.

The proof is a backward induction phrased with measures of events, without conditional
expectations. Write `V i = oneSuccessProb p (max i s) n`. For an event `E` of `𝓕 i` on which a
stopping time `τ` has not stopped by trial `i`, the probability of `E` and a win is at most
`μ E * V (i + 1)`. The step from `i + 1` to `i` splits `E` into the part where `τ` stops at trial
`i + 1`, on which a win needs a success at trial `i + 1` and no later success, and the part where it
goes on; the independence of future trials and the backward-induction equation
`TauCeti.oneSuccessProb_max_oddsThreshold` bound the two together.

## Main results

* `TauCeti.stoppedValue_lastSuccessReward_eq_indicator`: the reward collected at a random time is
  the indicator of stopping on the last success.
* `TauCeti.integral_stoppedValue_lastSuccessReward_le`: no stopping time of `𝓕` stopping before `n`
  stops on the last success with probability above `oneSuccessProb p (oddsThreshold p n) n`.
* `TauCeti.integral_stoppedValue_lastSuccessReward_hittingBtwn_oddsThreshold`: the rule that
  stops on the first success from the odds threshold on attains this probability.
* `TauCeti.isGreatest_integral_stoppedValue_lastSuccessReward`: **Bruss's odds theorem**, the
  value of the stopping problem.

## References

* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391, Theorem 1.
* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 2.1.
* R. Dendievel, *New developments of the odds theorem*, arXiv:1212.1391 (2012), Theorem 1, which
  allows success probabilities equal to `1`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω β : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace β] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → β} {S : Set β} {n : ℕ}
  {p : ℕ → ℝ}

omit [MeasurableSpace β] in
/-- Success probabilities are probabilities. -/
private theorem prob_mem_Icc (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) :
    ∀ j < n, 0 ≤ p j ∧ p j ≤ 1 :=
  fun j hj ↦ hp j hj ▸ ⟨measureReal_nonneg, measureReal_le_one⟩

omit [IsProbabilityMeasure μ] in
/-- A success at trial `j`, `i < j < n`, is independent of an event of `𝓕 i`. -/
private theorem measureReal_inter_success (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {i j : ℕ} (hij : i < j) (hj : j < n)
    {E : Set Ω} (hE : MeasurableSet[𝓕 i] E) :
    μ.real (E ∩ {ω | X j ω ∈ S}) = μ.real E * p j := by
  -- `X j ⁻¹' S` is `{ω | X j ω ∈ S}` by definition of the preimage.
  have h : μ (E ∩ {ω | X j ω ∈ S}) = μ E * μ {ω | X j ω ∈ S} := by
    simpa [Set.preimage] using hX.measure_inter_biInter_preimage_eq_mul_prod hfut hE (t := {j})
      (by simpa using And.intro hij hj) (B := fun _ ↦ S) fun _ _ ↦ hS
  simp only [measureReal_def, h, ENNReal.toReal_mul, hp j hj]

/-- An event of `𝓕 i` and the event that no trial after `i` succeeds are independent. -/
private theorem measureReal_inter_forall_notMem (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {i : ℕ} {E : Set Ω}
    (hE : MeasurableSet[𝓕 i] E) :
    μ.real (E ∩ {ω | ∀ j ∈ Finset.Ioo i n, X j ω ∉ S}) =
      μ.real E * ∏ j ∈ Finset.Ico (i + 1) n, (1 - p j) := by
  have hset : {ω | ∀ j ∈ Finset.Ioo i n, X j ω ∉ S} = ⋂ j ∈ Finset.Ioo i n, X j ⁻¹' Sᶜ := by
    ext ω
    simp
  rw [hset, measureReal_def, hX.measure_inter_biInter_preimage_eq_mul_prod hfut hE
    (fun j hj ↦ Finset.mem_Ioo.1 hj) fun _ _ ↦ hS.compl, ENNReal.toReal_mul,
    ENNReal.toReal_prod, ← measureReal_def, Finset.Ico_add_one_left_eq_Ioo]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [← measureReal_def, Set.preimage_compl,
    probReal_compl_eq_one_sub ((hX j).mono (𝓕.le j) le_rfl hS), hp j (Finset.mem_Ioo.1 hj).2]
  -- `X j ⁻¹' S` is `{ω | X j ω ∈ S}` by definition of the preimage.
  rfl

omit [MeasurableSpace β] [IsProbabilityMeasure μ] in
/-- On the event that a stopping time stops at trial `j`, it stops on the last success exactly
when `j < n`, trial `j` succeeds and no later trial before `n` does. -/
private theorem stoppedValue_lastSuccessReward_eq_one_iff {τ : Ω → WithTop ℕ} {j : ℕ} {ω : Ω}
    (h : τ ω = j) :
    stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1 ↔
      j < n ∧ X j ω ∈ S ∧ ∀ l ∈ Finset.Ioo j n, X l ω ∉ S := by
  rw [stoppedValue_of_eq (h.trans (Nat.cast_withTop j)), lastSuccessReward_apply_eq_one_iff]
  simp only [Set.mem_ofPred_eq]

/-- On an event `F` of `𝓕 j`, `j < n`, on which `τ` stops at trial `j`, the probability of a win is
the probability of `F` and a success at trial `j` times the probability that no later trial
succeeds. -/
private theorem measureReal_inter_win_eq (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {τ : Ω → WithTop ℕ} {j : ℕ} (hj : j < n)
    {F : Set Ω} (hF : MeasurableSet[𝓕 j] F) (hFτ : ∀ ω ∈ F, τ ω = j) :
    μ.real (F ∩ {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}) =
      μ.real (F ∩ {ω | X j ω ∈ S}) * ∏ l ∈ Finset.Ico (j + 1) n, (1 - p l) := by
  have hFW : F ∩ {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1} =
      (F ∩ {ω | X j ω ∈ S}) ∩ {ω | ∀ l ∈ Finset.Ioo j n, X l ω ∉ S} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hωF, hωW⟩
      obtain ⟨-, hjS, hlater⟩ := (stoppedValue_lastSuccessReward_eq_one_iff (hFτ ω hωF)).1 hωW
      exact ⟨⟨hωF, hjS⟩, hlater⟩
    · rintro ⟨⟨hωF, hjS⟩, hlater⟩
      exact ⟨hωF, (stoppedValue_lastSuccessReward_eq_one_iff (hFτ ω hωF)).2 ⟨hj, hjS, hlater⟩⟩
  rw [hFW]
  exact measureReal_inter_forall_notMem hX hS hfut hp (hF.inter (hX j hS))

/-- **One step of the backward induction.** Let `G` be an event of `𝓕 j`, `j < n`, on which `τ`
has not stopped before trial `j` and which meets the success of trial `j` with probability
`μ G * p j`. If, on the part of `G` where `τ` goes beyond trial `j`, the probability of a win is at
most its probability times `V (j + 1)`, then the probability of `G` and a win is at most
`μ G * V j`, where `V i = oneSuccessProb p (max i (oddsThreshold p n)) n`. -/
private theorem measureReal_inter_win_le_of_succ (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    {j : ℕ} (hj : j < n) {G : Set Ω} (hG : MeasurableSet[𝓕 j] G)
    (hGτ : ∀ ω ∈ G, (j : WithTop ℕ) ≤ τ ω)
    (hGS : μ.real (G ∩ {ω | X j ω ∈ S}) = μ.real G * p j)
    (ih : μ.real ((G ∩ {ω | (j : WithTop ℕ) < τ ω}) ∩
        {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}) ≤
      μ.real (G ∩ {ω | (j : WithTop ℕ) < τ ω}) *
        oneSuccessProb p (max (j + 1) (oddsThreshold p n)) n) :
    μ.real (G ∩ {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}) ≤
      μ.real G * oneSuccessProb p (max j (oddsThreshold p n)) n := by
  set W := {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}
  set F := G ∩ {ω | τ ω = j}
  set H := G ∩ {ω | (j : WithTop ℕ) < τ ω}
  set P := ∏ l ∈ Finset.Ico (j + 1) n, (1 - p l)
  set V := oneSuccessProb p (max (j + 1) (oddsThreshold p n)) n
  have hXm (l : ℕ) : MeasurableSet {ω | X l ω ∈ S} := (hX l).mono (𝓕.le l) le_rfl hS
  have hW : MeasurableSet W :=
    measurable_stoppedValue_of_countable (fun i ↦ measurable_lastSuccessReward fun l _ ↦ hXm l)
      hτ.measurable' (measurableSet_singleton 1)
  have hF : MeasurableSet[𝓕 j] F := hG.inter (hτ.measurableSet_eq j)
  have hH : MeasurableSet H := 𝓕.le j _ (hG.inter (hτ.measurableSet_gt j))
  -- `G` is the disjoint union of `F`, where `τ` stops at `j`, and `H`, where it goes on.
  have hGFH : G = F ∪ H := by
    ext ω
    simp only [F, H, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      rcases (hGτ ω hω).eq_or_lt with h | h
      · exact Or.inl ⟨hω, h.symm⟩
      · exact Or.inr ⟨hω, h⟩
    · rintro (⟨hω, -⟩ | ⟨hω, -⟩) <;> exact hω
  have hFH : Disjoint F H := Set.disjoint_left.2 fun ω hωF hωH ↦ hωH.2.ne hωF.2.symm
  -- On `F` the rule wins exactly when trial `j` succeeds and no later trial does.
  have hwinF : μ.real (F ∩ W) = μ.real (F ∩ {ω | X j ω ∈ S}) * P :=
    measureReal_inter_win_eq hX hS hfut hp hj hF fun ω hω ↦ hω.2
  have hsplit : μ.real (G ∩ W) = μ.real (F ∩ W) + μ.real (H ∩ W) := by
    rw [hGFH, Set.union_inter_distrib_right,
      measureReal_union (hFH.mono Set.inter_subset_left Set.inter_subset_left) (hH.inter hW)]
  have hGsplit : μ.real G = μ.real F + μ.real H := by
    rw [hGFH, measureReal_union hFH hH]
  -- With `a = μ (F ∩ {X j ∈ S})`, the probability that `τ` stops at `j` on a success, and
  -- `M = max P V`: `a P + μ H V ≤ a M + (μ G - a) V ≤ μ G (p j M + (1 - p j) V)`.
  have ha₀ : 0 ≤ μ.real (F ∩ {ω | X j ω ∈ S}) := measureReal_nonneg
  have haF : μ.real (F ∩ {ω | X j ω ∈ S}) ≤ μ.real F := measureReal_mono Set.inter_subset_left
  have haG : μ.real (F ∩ {ω | X j ω ∈ S}) ≤ μ.real G * p j :=
    hGS ▸ measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)
  have hV₀ : 0 ≤ V :=
    oneSuccessProb_nonneg (fun l hl ↦ (prob_mem_Icc hp l (Finset.mem_Ico.1 hl).2).1)
      fun l hl ↦ (prob_mem_Icc hp l (Finset.mem_Ico.1 hl).2).2
  have h₁ : μ.real (F ∩ {ω | X j ω ∈ S}) * P ≤ μ.real (F ∩ {ω | X j ω ∈ S}) * max P V :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ha₀
  have h₂ : μ.real (F ∩ {ω | X j ω ∈ S}) * (max P V - V) ≤ μ.real G * p j * (max P V - V) :=
    mul_le_mul_of_nonneg_right haG (sub_nonneg.2 (le_max_right _ _))
  have h₃ : μ.real H * V ≤ (μ.real G - μ.real (F ∩ {ω | X j ω ∈ S})) * V :=
    mul_le_mul_of_nonneg_right (by linarith) hV₀
  rw [oneSuccessProb_max_oddsThreshold (prob_mem_Icc hp) hj, hsplit, hwinF]
  linarith

/-- **The backward induction.** For a stopping time `τ` of `𝓕` stopping before `n` and an event
`E` of `𝓕 i` on which `τ` has not stopped by trial `i`, the probability of `E` and a win is at most
`μ E * oneSuccessProb p (max (i + 1) (oddsThreshold p n)) n`. -/
private theorem measureReal_inter_win_le (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (hτn : ∀ ω, τ ω < n) (i : ℕ) {E : Set Ω} (hE : MeasurableSet[𝓕 i] E)
    (hEτ : ∀ ω ∈ E, (i : WithTop ℕ) < τ ω) :
    μ.real (E ∩ {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}) ≤
      μ.real E * oneSuccessProb p (max (i + 1) (oddsThreshold p n)) n := by
  induction hd : n - (i + 1) generalizing i E with
  | zero =>
    -- `τ` cannot go beyond trial `i ≥ n - 1`, so `E` is empty.
    have hEe : E = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      have h₁ := hEτ ω hω
      have h₂ := hτn ω
      cases hτω : τ ω with
      | top => exact not_top_lt (hτω ▸ h₂)
      | coe k =>
        rw [hτω, ← Nat.cast_withTop] at h₁ h₂
        have := Nat.cast_lt.1 h₁
        have := Nat.cast_lt.1 h₂
        omega
    simp [hEe]
  | succ d ih =>
    have hi : i + 1 < n := by omega
    have hEm : MeasurableSet[𝓕 (i + 1)] E := 𝓕.mono i.le_succ _ hE
    refine measureReal_inter_win_le_of_succ hX hS hfut hp hτ hi hEm (fun ω hω ↦ ?_) ?_
      (ih (i + 1) (hEm.inter (hτ.measurableSet_gt _)) (fun ω hω ↦ hω.2) (by omega))
    · have h := hEτ ω hω
      cases hτω : τ ω with
      | top => exact le_top
      | coe k =>
        rw [hτω, ← Nat.cast_withTop] at h
        rw [← Nat.cast_withTop]
        exact Nat.cast_le.2 (Nat.cast_lt.1 h)
    · -- Trial `i + 1` is independent of `𝓕 i`.
      exact measureReal_inter_success hX hS hfut hp i.lt_succ_self hi hE

/-- The reward collected at a random time `τ` for stopping on the last success is the indicator of
the event that it is `1`, the event of stopping on the last success. -/
theorem stoppedValue_lastSuccessReward_eq_indicator {A : ℕ → Set Ω} {τ : Ω → WithTop ℕ} :
    stoppedValue (lastSuccessReward n A) τ =
      {ω | stoppedValue (lastSuccessReward n A) τ ω = 1}.indicator 1 := by
  ext ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with h
  · exact h
  · exact (lastSuccessReward_apply_eq_zero_or_eq_one ω).resolve_right h

/-- **The odds theorem: the upper bound.** Let the trials `X` be adapted to a filtration `𝓕`, with
each trial `X (i + 1)`, `i + 1 < n`, independent of `𝓕 i`, and let trial `j` succeed (`X j ∈ S`)
with probability `p j`. Then every stopping time of `𝓕` that stops before `n` stops on the last
success with probability at most `oneSuccessProb p (oddsThreshold p n) n`.

See Bruss, *Sum the odds to one and stop*, Theorem 1. -/
theorem integral_stoppedValue_lastSuccessReward_le (hX : Adapted 𝓕 X) (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝓕 τ)
    (hτn : ∀ ω, τ ω < n) :
    μ[stoppedValue (lastSuccessReward n fun j ↦ {ω | X j ω ∈ S}) τ] ≤
      oneSuccessProb p (oddsThreshold p n) n := by
  set W := {ω | stoppedValue (lastSuccessReward n fun l ↦ {ω | X l ω ∈ S}) τ ω = 1}
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hn : 0 < n := by
    have h := hτn ω₀
    contrapose! h
    simp [Nat.le_zero.1 h]
  have hXm (l : ℕ) : MeasurableSet {ω | X l ω ∈ S} := (hX l).mono (𝓕.le l) le_rfl hS
  have hW : MeasurableSet W :=
    measurable_stoppedValue_of_countable (fun i ↦ measurable_lastSuccessReward fun l _ ↦ hXm l)
      hτ.measurable' (measurableSet_singleton 1)
  -- The reward is the indicator of the win event `W`.
  rw [stoppedValue_lastSuccessReward_eq_indicator, integral_indicator_one hW]
  -- Run the backward induction from trial `0`, with the whole space as the event.
  have h := measureReal_inter_win_le_of_succ hX hS hfut hp hτ hn MeasurableSet.univ
    (fun ω _ ↦ bot_le) (by rw [Set.univ_inter, probReal_univ, one_mul, hp 0 hn])
    (measureReal_inter_win_le hX hS hfut hp hτ hτn 0 (MeasurableSet.univ.inter
      (hτ.measurableSet_gt 0)) fun ω hω ↦ hω.2)
  rwa [Set.univ_inter, probReal_univ, one_mul, Nat.zero_max] at h

/-- **The odds theorem: attainment.** Under the hypotheses of
`TauCeti.integral_stoppedValue_lastSuccessReward_le`, the rule that stops
on the first success from the odds threshold on (at trial `n - 1` if there is none) stops on the
last success with probability `oneSuccessProb p (oddsThreshold p n) n`.

See Bruss, *Sum the odds to one and stop*, Theorem 1. -/
theorem integral_stoppedValue_lastSuccessReward_hittingBtwn_oddsThreshold (hX : Adapted 𝓕 X)
    (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) :
    μ[stoppedValue (lastSuccessReward n fun j ↦ {ω | X j ω ∈ S})
        fun ω ↦ ((Function.hittingBtwn (X · ω) S (oddsThreshold p n) (n - 1) : ℕ) : WithTop ℕ)] =
      oneSuccessProb p (oddsThreshold p n) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- With no trials there is no reward.
    simp [stoppedValue]
  have hXm (l : ℕ) : MeasurableSet {ω | X l ω ∈ S} := (hX l).mono (𝓕.le l) le_rfl hS
  -- The success events of trials `oddsThreshold p n, …, n - 1` are independent.
  have hindep : iIndepSet (fun j : Finset.Ico (oddsThreshold p n) n ↦ {ω | X j ω ∈ S}) μ := by
    refine (iIndepSet_iff_meas_biInter fun j : Finset.Ico (oddsThreshold p n) n ↦ hXm j).2
      fun T ↦ ?_
    have h := hX.measure_biInter_preimage_eq_prod hfut
      (t := T.map (Function.Embedding.subtype _)) (fun j hj ↦ ?_) (B := fun _ ↦ S)
      fun _ _ ↦ hS
    · have hT : ⋂ j ∈ T, {ω | X j ω ∈ S} =
          ⋂ j ∈ T.map (Function.Embedding.subtype _), X j ⁻¹' S := by
        ext ω
        simp
      rw [hT, h, Finset.prod_map]
      -- `X j ⁻¹' S` is `{ω | X j ω ∈ S}` by definition of the preimage.
      rfl
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj
      exact (Finset.mem_Ico.1 k.property).2
  exact integral_stoppedValue_lastSuccessReward_hittingBtwn hindep
    (fun j _ ↦ (hXm j).nullMeasurableSet) (fun j hj ↦ hp j (Finset.mem_Ico.1 hj).2)
    (oddsThreshold_lt hn.ne')

/-- **Bruss's odds theorem.** Let the trials `X` be adapted to a filtration `𝓕`, with each trial
`X (i + 1)`, `i + 1 < n`, independent of `𝓕 i`, let trial `j` succeed (`X j ∈ S`) with probability
`p j`, and let `n ≥ 1`. Among all stopping times of `𝓕` that stop before `n`, the largest
probability of stopping on the last success is `oneSuccessProb p (oddsThreshold p n) n`, the
probability of exactly one success from the odds threshold on. It is attained by the rule that
stops on the first success from the threshold on
(`TauCeti.integral_stoppedValue_lastSuccessReward_hittingBtwn_oddsThreshold`).

See Bruss, *Sum the odds to one and stop*, Theorem 1, and Allaart and Islas, Theorem 2.1. -/
theorem isGreatest_integral_stoppedValue_lastSuccessReward (hX : Adapted 𝓕 X)
    (hS : MeasurableSet S)
    (hfut : ∀ i, i + 1 < n → Indep (MeasurableSpace.comap (X (i + 1)) inferInstance) (𝓕 i) μ)
    (hp : ∀ j < n, p j = μ.real {ω | X j ω ∈ S}) (hn : n ≠ 0) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime 𝓕 τ ∧ (∀ ω, τ ω < n) ∧
        μ[stoppedValue (lastSuccessReward n fun j ↦ {ω | X j ω ∈ S}) τ] = x}
      (oneSuccessProb p (oddsThreshold p n) n) := by
  refine ⟨⟨_, hX.isStoppingTime_hittingBtwn hS, fun ω ↦ ?_,
    integral_stoppedValue_lastSuccessReward_hittingBtwn_oddsThreshold hX hS hfut hp⟩, ?_⟩
  · exact Nat.cast_lt.2 ((Function.hittingBtwn_le _ _ _ _).trans_lt (by omega))
  · rintro _ ⟨τ, hτ, hτn, rfl⟩
    exact integral_stoppedValue_lastSuccessReward_le hX hS hfut hp hτ hτn

end TauCeti
