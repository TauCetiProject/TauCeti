/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Bandit.SequentialHalving
public import TauCeti.Probability.Bandit.Stochastic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.Bandit.WeightedNoise

/-!
# Error bounds for sequential halving

In a stochastic bandit on `Fin k` whose arms are ordered by decreasing mean (`Antitone (mean ν)`),
the difficulty of best-arm identification by sequential halving is governed by the complexity
parameter `complexityH2 ν = max_i (i + 1) / gap ν i ^ 2` (with optimal arms contributing `0`).

We establish two misidentification bounds for any policy and recommendation following a halving
schedule (`IsSequentialHalving`) on a `c`-sub-Gaussian bandit, allowing multiple optimal arms and
arbitrary tie-breaking:

* `TauCeti.Bandit.measureReal_gap_pos_le_of_isSequentialHalving`: for any `k ≤ 2 ^ L` and any
  phase-play schedule `T`, the probability of recommending a suboptimal arm is at most
  `3 * ∑ ℓ ∈ range L, exp (-(T ℓ * ((halvingSize k ℓ + 3) / 4 + 1)) / (4 * c * complexityH2 ν))`.
* `TauCeti.Bandit.measureReal_gap_pos_le_sequentialHalving`: for `k = 2 ^ L` arms and a budget `n`
  divisible by `2 ^ L * L` split evenly across phases (`T ℓ = n / (L * 2 ^ (L - ℓ))`), the
  probability of error is at most `3 * L * exp (-n / (16 * c * L * complexityH2 ν))`.

## Main definitions

* `TauCeti.Bandit.complexityH2`: the complexity parameter `max_i (i + 1) / gap ν i ^ 2`.

## Main results

* `TauCeti.Bandit.IsSequentialHalving.hasSubgaussianMGF_phaseSum_sub`: the centered difference of
  the phase sums of any two predictable surviving arms in phase `ℓ` is `c * (2 * T ℓ)`-sub-Gaussian.
* `TauCeti.Bandit.IsSequentialHalving.measureReal_phaseElim_le`: the probability that phase `ℓ`
  eliminates all remaining optimal arms is at most `3 * exp (-(T ℓ * j_ℓ) / (4 * c * H₂))`.
* `TauCeti.Bandit.measureReal_gap_pos_le_of_isSequentialHalving`: the general phase-by-phase error
  bound for any `k ≤ 2 ^ L` and any play schedule `T`.
* `TauCeti.Bandit.phaseStart_evenSplit`: with `2 ^ L * L ∣ n`, the even-split schedule uses
  exactly `n` rounds.
* `TauCeti.Bandit.measureReal_gap_pos_le_sequentialHalving`: the even-split error bound on `2 ^ L`
  arms.

## References

* Z. Karnin, T. Koren and O. Somekh, *Almost optimal exploration in multi-armed bandits*,
  Proc. ICML 2013, PMLR **28**(3), Lemmas 4.2, 4.3 and Theorem 4.1.
* T. Lattimore and Cs. Szepesvári, *Bandit algorithms*, Cambridge University Press, 2020,
  Theorem 33.10 and Exercise 33.8.
-/

public section

noncomputable section

open Finset Function MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Bandit

/-! ### Complexity parameter -/

section Complexity

variable {k : ℕ} [NeZero k] (ν : Fin k → ProbabilityMeasure ℝ)

/-- The complexity `H₂ = max_i (i + 1) / Δ_i²` of a bandit on `Fin k` whose arms are listed in
decreasing order of mean; an arm of gap `0` contributes `0`. -/
def complexityH2 : ℝ :=
  univ.sup' univ_nonempty fun i : Fin k ↦ ((i : ℕ) + 1 : ℝ) / gap ν i ^ 2

/-- Unfolding `TauCeti.Bandit.complexityH2`. -/
theorem complexityH2_def :
    complexityH2 ν = univ.sup' univ_nonempty fun i : Fin k ↦ ((i : ℕ) + 1 : ℝ) / gap ν i ^ 2 :=
  (rfl)

/-- Every arm's rank-to-squared-gap ratio is at most `complexityH2 ν`. -/
theorem le_complexityH2 (i : Fin k) :
    ((i : ℕ) + 1 : ℝ) / gap ν i ^ 2 ≤ complexityH2 ν :=
  le_sup' (fun j : Fin k ↦ ((j : ℕ) + 1 : ℝ) / gap ν j ^ 2) (mem_univ i)

/-- The complexity parameter `complexityH2 ν` is nonnegative. -/
theorem complexityH2_nonneg : 0 ≤ complexityH2 ν :=
  le_trans (by positivity) (le_complexityH2 ν 0)

/-- The complexity parameter is `0` exactly when every arm is optimal. -/
theorem complexityH2_eq_zero_iff : complexityH2 ν = 0 ↔ ∀ i : Fin k, gap ν i = 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ le_antisymm (sup'_le _ _ fun i _ ↦ by simp [h i])
    (complexityH2_nonneg ν)⟩
  have hdiv : ((i : ℕ) + 1 : ℝ) / gap ν i ^ 2 = 0 :=
    le_antisymm ((le_complexityH2 ν i).trans_eq h) (by positivity)
  rcases div_eq_zero_iff.mp hdiv with hnum | hden
  · exact absurd hnum (by positivity)
  · exact sq_eq_zero_iff.mp hden

/-- The complexity parameter is positive exactly when some arm is suboptimal. -/
theorem complexityH2_pos_iff : 0 < complexityH2 ν ↔ ∃ i : Fin k, 0 < gap ν i := by
  rw [lt_iff_le_and_ne, and_iff_right (complexityH2_nonneg ν), ne_comm,
    ne_eq, complexityH2_eq_zero_iff]
  push Not
  exact exists_congr fun i ↦
    ⟨fun h ↦ lt_of_le_of_ne (gap_nonneg ν i) (Ne.symm h), fun h ↦ h.ne'⟩

/-- A suboptimal arm of rank at least `j` has squared gap at least `j / complexityH2 ν`. -/
theorem div_complexityH2_le_gap_sq {i : Fin k} (hi : 0 < gap ν i) {j : ℕ}
    (hj : j ≤ (i : ℕ) + 1) : (j : ℝ) / complexityH2 ν ≤ gap ν i ^ 2 := by
  have hH : 0 < complexityH2 ν := (complexityH2_pos_iff ν).mpr ⟨i, hi⟩
  have hle : ((i : ℕ) + 1 : ℝ) / gap ν i ^ 2 ≤ complexityH2 ν := le_complexityH2 ν i
  have hstep : ((i : ℕ) + 1 : ℝ) / complexityH2 ν ≤ gap ν i ^ 2 := by
    rw [div_le_iff₀ hH]; rw [div_le_iff₀ (sq_pos_of_pos hi)] at hle; linarith
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hj) hH.le).trans hstep

/-- A suboptimal arm of rank at least `j` has gap at least `√(j / complexityH2 ν)`. -/
theorem sqrt_div_complexityH2_le_gap {i : Fin k} (hi : 0 < gap ν i) {j : ℕ}
    (hj : j ≤ (i : ℕ) + 1) : √((j : ℝ) / complexityH2 ν) ≤ gap ν i :=
  (Real.sqrt_le_left (gap_nonneg ν i)).mpr (div_complexityH2_le_gap_sq ν hi hj)

/-- When arms on `Fin k` are listed in decreasing order of mean, arm `0` is optimal. -/
theorem gap_zero_of_antitone_mean (hmono : Antitone (mean ν)) : gap ν 0 = 0 :=
  (gap_eq_zero_iff ν 0).mpr fun b ↦ hmono (Fin.zero_le b)

end Complexity

/-- When means decrease with the arm order, gaps increase with the arm order. -/
theorem monotone_gap_of_antitone_mean {ι : Type*} [Fintype ι] [Nonempty ι] [Preorder ι]
    (ν : ι → ProbabilityMeasure ℝ) (hmono : Antitone (mean ν)) : Monotone (gap ν) :=
  fun _ _ hab ↦ by rw [gap_def, gap_def]; exact sub_le_sub_left (hmono hab) _

/-! ### Phase-sum concentration for predictable surviving arms -/

section PhaseConcentration

variable {ι : Type*} [DecidableEq ι]

private lemma card_filter_phaseCount_lt (a : ι) (m u v : ℕ) (ω : ℕ → ι × ℝ) :
    #{s ∈ Ico u v | (ω s).1 = a ∧ phaseCount a u s ω < m} = min m (phaseCount a u v ω) := by
  rw [card_filter]
  induction v with
  | zero => simp [phaseCount_def]
  | succ v ih =>
    rcases lt_or_ge v u with hvu | huv
    · simp [Ico_eq_empty (by omega : ¬u < v + 1), phaseCount_def]
    · rw [sum_Ico_succ_top huv, ih, phaseCount_succ huv]
      grind

private def phaseDiffWeight (s m : ℕ) (a₀ b : (ℕ → ι × ℝ) → ι)
    (t : ℕ) (ω : ℕ → ι × ℝ) (a : ι) : ℝ :=
  if s ≤ t ∧ phaseCount a s t ω < m then
    (if b ω = a then 1 else 0) - (if a₀ ω = a then 1 else 0)
  else 0

private lemma measurable_phaseDiffWeight [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {s m : ℕ} {a₀ b : (ℕ → ι × ℝ) → ι} (ha₀ : Measurable a₀) (hb : Measurable b)
    (t : ℕ) (a : ι) :
    Measurable fun ω ↦ phaseDiffWeight s m a₀ b t ω a := by
  unfold phaseDiffWeight
  have hlt := measurableSet_lt (measurable_phaseCount a s t) (measurable_const (a := m))
  exact Measurable.ite ((MeasurableSet.const _).inter hlt)
    ((Measurable.ite (hb (measurableSet_singleton a)) measurable_const measurable_const).sub
      (Measurable.ite (ha₀ (measurableSet_singleton a)) measurable_const measurable_const))
    measurable_const

private lemma dependsOn_phaseDiffWeight {s m : ℕ} {a₀ b : (ℕ → ι × ℝ) → ι}
    (ha₀ : DependsOn a₀ (Set.Iio s)) (hb : DependsOn b (Set.Iio s)) (t : ℕ) (a : ι) :
    DependsOn (fun ω ↦ phaseDiffWeight s m a₀ b t ω a) (Set.Iio t) := by
  intro ω ω' h
  dsimp only [phaseDiffWeight]
  by_cases hst : s ≤ t
  · have hs : ∀ i ∈ Set.Iio s, ω i = ω' i := fun i hi ↦ h i (lt_of_lt_of_le hi hst)
    rw [dependsOn_phaseCount a s t (fun i hi ↦ h i hi.2), ha₀ hs, hb hs]
  · simp [hst]

private lemma sum_indicator_phaseCount_lt_le (x : ι) (s s' m : ℕ) (ω : ℕ → ι × ℝ) :
    (∑ t ∈ range s', if s ≤ t ∧ (ω t).1 = x ∧ phaseCount x s t ω < m then (1 : ℝ) else 0) ≤
      (m : ℝ) := by
  have hsplit : (∑ t ∈ range s',
        if s ≤ t ∧ (ω t).1 = x ∧ phaseCount x s t ω < m then (1 : ℝ) else 0) =
      ∑ t ∈ Ico s s', if (ω t).1 = x ∧ phaseCount x s t ω < m then (1 : ℝ) else 0 := by
    rcases lt_or_ge s' s with hlt | hle
    · rw [Ico_eq_empty (by omega), sum_empty]
      exact sum_eq_zero fun t ht ↦ by simp [show ¬s ≤ t by have := mem_range.mp ht; omega]
    · rw [← sum_range_add_sum_Ico _ hle,
        sum_eq_zero fun t ht ↦ by simp [show ¬s ≤ t by have := mem_range.mp ht; omega], zero_add]
      exact sum_congr rfl fun t ht ↦ by simp [(mem_Ico.mp ht).1]
  rw [hsplit, Finset.sum_boole, card_filter_phaseCount_lt]
  exact_mod_cast min_le_left _ _

private lemma sum_sq_phaseDiffWeight_le (s s' m : ℕ) (a₀ b : (ℕ → ι × ℝ) → ι)
    (ω : ℕ → ι × ℝ) :
    ∑ t ∈ range s', phaseDiffWeight s m a₀ b t ω (ω t).1 ^ 2 ≤ ((2 * m : ℕ) : ℝ) := by
  have hterm (t : ℕ) : phaseDiffWeight s m a₀ b t ω (ω t).1 ^ 2 ≤
      (if s ≤ t ∧ (ω t).1 = b ω ∧ phaseCount (b ω) s t ω < m then (1 : ℝ) else 0) +
        (if s ≤ t ∧ (ω t).1 = a₀ ω ∧ phaseCount (a₀ ω) s t ω < m then 1 else 0) := by
    unfold phaseDiffWeight
    by_cases hst : s ≤ t
    · by_cases h1 : (ω t).1 = b ω <;> by_cases h2 : (ω t).1 = a₀ ω
      · have hba : b ω = a₀ ω := h1.symm.trans h2
        simp [hst, h1, hba]
        split_ifs <;> norm_num
      · have hba : b ω ≠ a₀ ω := h1 ▸ h2
        simp [hst, h1, hba, hba.symm]
      · have hab : a₀ ω ≠ b ω := h2 ▸ h1
        simp [hst, h2, hab, hab.symm]
      · simp [hst, h1, Ne.symm h1, h2, Ne.symm h2]
    · simp [hst]
  calc ∑ t ∈ range s', phaseDiffWeight s m a₀ b t ω (ω t).1 ^ 2
      ≤ ∑ t ∈ range s',
          ((if s ≤ t ∧ (ω t).1 = b ω ∧ phaseCount (b ω) s t ω < m then (1 : ℝ) else 0) +
            (if s ≤ t ∧ (ω t).1 = a₀ ω ∧ phaseCount (a₀ ω) s t ω < m then 1 else 0)) :=
        sum_le_sum fun t _ ↦ hterm t
    _ ≤ (m : ℝ) + (m : ℝ) := by
        rw [sum_add_distrib]
        exact add_le_add (sum_indicator_phaseCount_lt_le (b ω) s s' m ω)
          (sum_indicator_phaseCount_lt_le (a₀ ω) s s' m ω)
    _ = ((2 * m : ℕ) : ℝ) := by push_cast; ring

private lemma sum_phaseDiffWeight_mul_eq {s s' m : ℕ} (hss' : s ≤ s')
    (ν : ι → ProbabilityMeasure ℝ) (a₀ b : (ℕ → ι × ℝ) → ι) {ω : ℕ → ι × ℝ}
    (hlt : ∀ t, s ≤ t → t < s' → phaseCount (ω t).1 s t ω < m)
    (ha₀ : phaseCount (a₀ ω) s s' ω = m) (hb : phaseCount (b ω) s s' ω = m) :
    ∑ t ∈ range s', phaseDiffWeight s m a₀ b t ω (ω t).1 * ((ω t).2 - mean ν (ω t).1) =
      phaseSum (b ω) s s' ω - phaseSum (a₀ ω) s s' ω +
        m * (mean ν (a₀ ω) - mean ν (b ω)) := by
  have hzero : ∑ t ∈ range s,
      phaseDiffWeight s m a₀ b t ω (ω t).1 * ((ω t).2 - mean ν (ω t).1) = 0 :=
    sum_eq_zero fun t ht ↦ by simp [phaseDiffWeight, not_le.mpr (mem_range.mp ht)]
  have hsingle (x : ι) :
      (∑ t ∈ Ico s s', if (ω t).1 = x then (ω t).2 - mean ν x else 0) =
        phaseSum x s s' ω - phaseCount x s s' ω * mean ν x := by
    simp only [phaseSum_def, phaseCount_def, ← sum_filter, sum_sub_distrib, sum_const,
      nsmul_eq_mul]
  rw [← sum_range_add_sum_Ico _ hss', hzero, zero_add]
  have hico : (∑ t ∈ Ico s s',
        phaseDiffWeight s m a₀ b t ω (ω t).1 * ((ω t).2 - mean ν (ω t).1)) =
      (∑ t ∈ Ico s s', if (ω t).1 = b ω then (ω t).2 - mean ν (b ω) else 0) -
        ∑ t ∈ Ico s s', if (ω t).1 = a₀ ω then (ω t).2 - mean ν (a₀ ω) else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hst, hts'⟩ := mem_Ico.mp ht
    simp only [phaseDiffWeight, hst, hlt t hst hts', and_self, ite_true]
    by_cases h1 : (ω t).1 = b ω <;> by_cases h2 : (ω t).1 = a₀ ω
    · have hba : b ω = a₀ ω := h1.symm.trans h2
      simp [h1, hba]
    · have hba : b ω ≠ a₀ ω := h1 ▸ h2
      simp [h1, hba, hba.symm]
    · have hab : a₀ ω ≠ b ω := h2 ▸ h1
      simp [h2, hab, hab.symm]
    · simp [h1, Ne.symm h1, h2, Ne.symm h2]
  rw [hico, hsingle (b ω), hsingle (a₀ ω), hb, ha₀]
  ring

/-- Under a sequential-halving schedule on a `c`-sub-Gaussian bandit, the centered difference of
the phase-`ℓ` reward sums of any two predictable surviving arms is `c * (2 * T ℓ)`-sub-Gaussian. -/
theorem IsSequentialHalving.hasSubgaussianMGF_phaseSum_sub
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {L : ℕ} {T : ℕ → ℕ} {A : ℕ → (ℕ → ι × ℝ) → Finset ι}
    {π : Policy ι} {ψ : (ℕ → ι × ℝ) → ι} (h : IsSequentialHalving L T A π ψ)
    {ν : ι → ProbabilityMeasure ℝ} {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    {ℓ : ℕ} (hℓ : ℓ < L) {a₀ b : (ℕ → ι × ℝ) → ι}
    (ha₀_mem : ∀ ω, a₀ ω ∈ A ℓ ω) (hb_mem : ∀ ω, b ω ∈ A ℓ ω)
    (ha₀_meas : Measurable a₀) (hb_meas : Measurable b)
    (ha₀_dep : DependsOn a₀ (Set.Iio (phaseStart (Fintype.card ι) T ℓ)))
    (hb_dep : DependsOn b (Set.Iio (phaseStart (Fintype.card ι) T ℓ))) :
    HasSubgaussianMGF
      (fun ω ↦ phaseSum (b ω) (phaseStart (Fintype.card ι) T ℓ)
          (phaseStart (Fintype.card ι) T (ℓ + 1)) ω -
        phaseSum (a₀ ω) (phaseStart (Fintype.card ι) T ℓ)
          (phaseStart (Fintype.card ι) T (ℓ + 1)) ω +
        T ℓ * (mean ν (a₀ ω) - mean ν (b ω)))
      (c * (2 * T ℓ)) (banditLaw ν π) := by
  let s := phaseStart (Fintype.card ι) T ℓ
  let s' := phaseStart (Fintype.card ι) T (ℓ + 1)
  have hss' : s ≤ s' := monotone_phaseStart (Fintype.card ι) T (Nat.le_succ ℓ)
  rw [banditLaw_def]
  have hsg := hasSubgaussianMGF_weightedNoise (rewardKernel ν) π (m := mean ν) (s := Set.univ)
    (g := phaseDiffWeight s (T ℓ) a₀ b) (c := c) (V := 2 * T ℓ)
    (fun a _ ↦ by simpa only [rewardKernel_apply] using hν a) s'
    (fun t _ a ↦ measurable_phaseDiffWeight ha₀_meas hb_meas t a)
    (fun t _ a ↦ dependsOn_phaseDiffWeight ha₀_dep hb_dep t a)
    (fun _ _ _ _ ha ↦ absurd (Set.mem_univ _) ha)
    (.of_forall fun ω ↦ by
      simpa only [NNReal.coe_mul, NNReal.coe_two, NNReal.coe_natCast, Nat.cast_mul,
        Nat.cast_ofNat] using sum_sq_phaseDiffWeight_le s s' (T ℓ) a₀ b ω)
  refine hsg.congr ?_
  filter_upwards [h.ae_mem_and_phaseCount_lt (fun _ ↦ rewardKernel ν),
    h.ae_phaseCount_eq (fun _ ↦ rewardKernel ν)] with ω hlt heq
  exact sum_phaseDiffWeight_mul_eq hss' ν a₀ b
    (fun t hlo hhi ↦ (hlt ℓ hℓ t hlo hhi).2)
    (heq ℓ hℓ (a₀ ω) (ha₀_mem ω)) (heq ℓ hℓ (b ω) (hb_mem ω))

end PhaseConcentration

/-! ### Measurability and order statistics of finite arm sets -/

section OrderStats

private lemma measurableSet_eq_finset {Ω ι : Type*} [Finite ι] [MeasurableSpace Ω]
    {F : Ω → Finset ι} (hF : ∀ a, MeasurableSet {ω | a ∈ F ω}) (S : Finset ι) :
    MeasurableSet {ω | F ω = S} := by
  classical
  have := Fintype.ofFinite ι
  have heq : {ω | F ω = S} = (⋂ a ∈ S, {ω | a ∈ F ω}) ∩ (⋂ a ∈ Sᶜ, {ω | a ∈ F ω}ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      mem_compl, Finset.ext_iff]
    exact ⟨fun h ↦ ⟨fun a ha ↦ (h a).mpr ha, fun a ha ↦ mt (h a).mp ha⟩,
      fun ⟨h1, h2⟩ a ↦ ⟨fun ha ↦ by_contra fun hna ↦ h2 a hna ha, h1 a⟩⟩
  rw [heq]
  exact (S.measurableSet_biInter fun a _ ↦ hF a).inter
    (Sᶜ.measurableSet_biInter fun a _ ↦ (hF a).compl)

private lemma measurableSet_comp_finset {Ω ι : Type*} [Finite ι] [MeasurableSpace Ω]
    {F : Ω → Finset ι} (hF : ∀ a, MeasurableSet {ω | a ∈ F ω}) (P : Finset ι → Prop) :
    MeasurableSet {ω | P (F ω)} := by
  have heq : {ω | P (F ω)} = ⋃ (S : Finset ι) (_ : P S), {ω | F ω = S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun h ↦ ⟨F ω, h, rfl⟩, fun ⟨_, hS, hEq⟩ ↦ hEq ▸ hS⟩
  rw [heq]
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_eq_finset hF S

private lemma measurable_comp_finset {Ω ι α : Type*} [Finite ι] [MeasurableSpace Ω]
    [MeasurableSpace α] {F : Ω → Finset ι} (hF : ∀ a, MeasurableSet {ω | a ∈ F ω})
    (f : Finset ι → α) : Measurable fun ω ↦ f (F ω) :=
  fun s _ ↦ measurableSet_comp_finset hF fun S ↦ f S ∈ s

private lemma dependsOn_finset {Ω ι : Type*} {F : (ℕ → Ω) → Finset ι} {s : Set ℕ}
    (hF : ∀ a, DependsOn (fun ω ↦ a ∈ F ω) s) : DependsOn F s := fun _ _ h ↦
  Finset.ext fun a ↦ eq_iff_iff.mp (hF a h)

private lemma measurable_phaseSum_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {X : (ℕ → ι × ℝ) → ι}
    (hX : Measurable X) (u v : ℕ) : Measurable fun ω ↦ phaseSum (X ω) u v ω := by
  have := Fintype.ofFinite ι
  have heq : (fun ω ↦ phaseSum (X ω) u v ω) =
      fun ω ↦ ∑ a : ι, if X ω = a then phaseSum a u v ω else 0 := by ext ω; simp
  rw [heq]
  refine univ.measurable_sum fun a _ ↦
    Measurable.ite (hX (measurableSet_singleton a)) (measurable_phaseSum a u v) measurable_const

section NthArm

variable {k : ℕ} [NeZero k]

private def nthArm (S : Finset (Fin k)) (idx : ℕ) : Fin k :=
  if h : idx < S.card then S.orderEmbOfFin rfl ⟨idx, h⟩ else 0

private lemma nthArm_mem {S : Finset (Fin k)} {idx : ℕ} (h : idx < S.card) : nthArm S idx ∈ S := by
  simp only [nthArm, h, dite_true]; exact S.orderEmbOfFin_mem rfl ⟨idx, h⟩

private lemma nthArm_strictMono {S : Finset (Fin k)} {i j : ℕ}
    (hij : i < j) (hj : j < S.card) : nthArm S i < nthArm S j := by
  simp only [nthArm, hij.trans hj, hj, dite_true]
  exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

private lemma le_val_nthArm {S : Finset (Fin k)} {idx : ℕ} (h : idx < S.card) :
    idx ≤ (nthArm S idx : ℕ) := by
  induction idx with
  | zero => exact Nat.zero_le _
  | succ idx ih =>
    have hlt : (nthArm S idx : ℕ) < (nthArm S (idx + 1) : ℕ) :=
      nthArm_strictMono (Nat.lt_succ_self idx) h
    have := ih (Nat.lt_of_succ_lt h); omega

private lemma image_nthArm_range (S : Finset (Fin k)) : (range S.card).image (nthArm S) = S := by
  refine eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact nthArm_mem (mem_range.mp hi)
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (nthArm_strictMono hlt (mem_range.mp hj)).ne hij
    · exact (nthArm_strictMono hgt (mem_range.mp hi)).ne hij.symm

private lemma nthArm_zero_le {S : Finset (Fin k)} {a : Fin k} (ha : a ∈ S) : nthArm S 0 ≤ a := by
  rw [← image_nthArm_range S, mem_image] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact le_rfl
  · exact (nthArm_strictMono hpos (mem_range.mp hi)).le

private lemma card_le_three_mul_card_tail_survivors {m : ℕ} {S S' : Finset (Fin k)}
    (hS : S.card = m) (hm : 2 ≤ m) (hsub : S' ⊆ S) (hS' : S'.card = (m + 1) / 2)
    (h0 : nthArm S 0 ∉ S') :
    m - (m + 3) / 4 ≤
      3 * #{r ∈ range (m - (m + 3) / 4) | nthArm S ((m + 3) / 4 + r) ∈ S'} := by
  set q := (m + 3) / 4
  let I := (Ico 1 m).filter fun i ↦ nthArm S i ∈ S'
  have hinj : Set.InjOn (nthArm S) (Ico 1 m : Set ℕ) := fun i hi j hj hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (nthArm_strictMono hlt (hS.symm ▸ (mem_Ico.mp hj).2)).ne hij
    · exact (nthArm_strictMono hgt (hS.symm ▸ (mem_Ico.mp hi).2)).ne hij.symm
  have hIm : I.image (nthArm S) = S' := by
    ext a
    simp only [mem_image, mem_filter, mem_Ico, I]
    refine ⟨fun ⟨_, ⟨_, ha⟩, heq⟩ ↦ heq ▸ ha, fun ha ↦ ?_⟩
    have haS := hsub ha
    rw [← image_nthArm_range S, hS, mem_image] at haS
    obtain ⟨i, hi, rfl⟩ := haS
    refine ⟨i, ⟨⟨?_, mem_range.mp hi⟩, ha⟩, rfl⟩
    by_contra hlt
    exact h0 ((by omega : i = 0) ▸ ha)
  have hIcard : I.card = (m + 1) / 2 := by
    rw [← hS', ← hIm, card_image_of_injOn (hinj.mono (filter_subset _ _))]
  have hlow : (I.filter (· < q)).card ≤ q - 1 := by
    calc (I.filter (· < q)).card ≤ (Ico 1 q).card :=
          card_le_card fun i hi ↦ by
            simp only [mem_filter, mem_Ico, I] at hi ⊢; exact ⟨hi.1.1.1, hi.2⟩
      _ = q - 1 := Nat.card_Ico 1 q
  have hhigh : #{r ∈ range (m - q) | nthArm S (q + r) ∈ S'} = (I.filter (¬· < q)).card := by
    refine card_bij (fun r _ ↦ q + r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ?_)
    · simp only [mem_filter, mem_range, mem_Ico, not_lt, I] at hr ⊢
      exact ⟨⟨⟨by omega, by omega⟩, hr.2⟩, by omega⟩
    · simp only [mem_filter, mem_Ico, not_lt, mem_range, I] at hi ⊢
      exact ⟨i - q, ⟨by omega, by rw [Nat.add_sub_of_le hi.2]; exact hi.1.2⟩,
        Nat.add_sub_of_le hi.2⟩
  have hsplit := card_filter_add_card_filter_not (s := I) (p := (· < q))
  omega

end NthArm

end OrderStats

/-! ### Phase-by-phase and general sequential-halving error bounds -/

section PhaseBound

private lemma neg_sq_sqrt_div_eq (T j : ℕ) (c : ℝ≥0) {H : ℝ} (hH : 0 ≤ H) :
    -((T : ℝ) * √((j : ℝ) / H)) ^ 2 / (2 * ((c * (2 * T) : ℝ≥0) : ℝ)) =
      -((T * j : ℕ) : ℝ) / (4 * c * H) := by
  rcases eq_or_ne T 0 with rfl | hT; · simp
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rcases eq_or_ne H 0 with rfl | hH0; · simp
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg j) hH), NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_two, NNReal.coe_natCast, Nat.cast_mul]
  field_simp [hT', hc', hH0]
  ring

section PhaseHelpers

variable {k L : ℕ} [NeZero k] {ν : Fin k → ProbabilityMeasure ℝ} {c : ℝ≥0} {T : ℕ → ℕ}
  {A : ℕ → (ℕ → Fin k × ℝ) → Finset (Fin k)} {π : Policy (Fin k)} {ψ : (ℕ → Fin k × ℝ) → Fin k}

private def phaseElimEvent (ν : Fin k → ProbabilityMeasure ℝ)
    (A : ℕ → (ℕ → Fin k × ℝ) → Finset (Fin k)) (ℓ : ℕ) : Set (ℕ → Fin k × ℝ) :=
  {ω | (∃ a ∈ A ℓ ω, gap ν a = 0) ∧ ∀ a ∈ A (ℓ + 1) ω, 0 < gap ν a}

private def phasePairEvent (ν : Fin k → ProbabilityMeasure ℝ) (T : ℕ → ℕ)
    (A : ℕ → (ℕ → Fin k × ℝ) → Finset (Fin k)) (ℓ r : ℕ) : Set (ℕ → Fin k × ℝ) :=
  let q := (halvingSize k ℓ + 3) / 4
  let s := phaseStart k T ℓ
  let s' := phaseStart k T (ℓ + 1)
  {ω | gap ν (nthArm (A ℓ ω) 0) = 0 ∧ 0 < gap ν (nthArm (A ℓ ω) (q + r)) ∧
    phaseSum (nthArm (A ℓ ω) 0) s s' ω ≤ phaseSum (nthArm (A ℓ ω) (q + r)) s s' ω}

private lemma measurableSet_phaseElimEvent (h : IsSequentialHalving L T A π ψ)
    {ℓ : ℕ} (hℓ : ℓ < L) : MeasurableSet (phaseElimEvent ν A ℓ) := by
  simp only [phaseElimEvent, Set.ofPred_and]
  exact (measurableSet_comp_finset (h.measurableSet_mem ℓ hℓ.le)
      (fun S ↦ ∃ a ∈ S, gap ν a = 0)).inter
    (measurableSet_comp_finset (h.measurableSet_mem (ℓ + 1) hℓ) (fun S ↦ ∀ a ∈ S, 0 < gap ν a))

private lemma measurableSet_phasePairEvent (h : IsSequentialHalving L T A π ψ)
    {ℓ : ℕ} (hℓ : ℓ < L) (r : ℕ) : MeasurableSet (phasePairEvent ν T A ℓ r) := by
  simp only [phasePairEvent, Set.ofPred_and]
  have hmeas (idx : ℕ) : Measurable fun ω ↦ nthArm (A ℓ ω) idx :=
    measurable_comp_finset (h.measurableSet_mem ℓ hℓ.le) (fun S ↦ nthArm S idx)
  exact (measurableSet_comp_finset (h.measurableSet_mem ℓ hℓ.le)
      (fun S ↦ gap ν (nthArm S 0) = 0)).inter
    ((measurableSet_comp_finset (h.measurableSet_mem ℓ hℓ.le)
        (fun S ↦ 0 < gap ν (nthArm S ((halvingSize k ℓ + 3) / 4 + r)))).inter
      (measurableSet_le (measurable_phaseSum_apply (hmeas 0) _ _)
        (measurable_phaseSum_apply (hmeas _) _ _)))

private lemma hasSubgaussianMGF_nthArm_phaseSum_sub
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (h : IsSequentialHalving L T A π ψ) {ℓ i : ℕ} (hℓ : ℓ < L) (hi : i < halvingSize k ℓ) :
    HasSubgaussianMGF
      (fun ω ↦ phaseSum (nthArm (A ℓ ω) i) (phaseStart k T ℓ) (phaseStart k T (ℓ + 1)) ω -
        phaseSum (nthArm (A ℓ ω) 0) (phaseStart k T ℓ) (phaseStart k T (ℓ + 1)) ω +
        T ℓ * (mean ν (nthArm (A ℓ ω) 0) - mean ν (nthArm (A ℓ ω) i)))
      (c * (2 * T ℓ)) (banditLaw ν π) := by
  have hcard (ω : ℕ → Fin k × ℝ) : (A ℓ ω).card = halvingSize k ℓ := by
    simpa only [Fintype.card_fin] using (h.survivors ω).card_eq_halvingSize hℓ.le
  have hmeas (idx : ℕ) : Measurable fun ω ↦ nthArm (A ℓ ω) idx :=
    measurable_comp_finset (h.measurableSet_mem ℓ hℓ.le) (fun S ↦ nthArm S idx)
  have hdep (idx : ℕ) :
      DependsOn (fun ω ↦ nthArm (A ℓ ω) idx) (Set.Iio (phaseStart (Fintype.card (Fin k)) T ℓ)) :=
    fun _ _ hω ↦ congrArg (fun S ↦ nthArm S idx) (dependsOn_finset (h.dependsOn_mem ℓ hℓ.le) hω)
  simpa only [Fintype.card_fin] using h.hasSubgaussianMGF_phaseSum_sub hν hℓ
    (a₀ := fun ω ↦ nthArm (A ℓ ω) 0) (b := fun ω ↦ nthArm (A ℓ ω) i)
    (fun ω ↦ nthArm_mem (by rw [hcard ω]; omega)) (fun ω ↦ nthArm_mem (by rw [hcard ω]; exact hi))
    (hmeas 0) (hmeas i) (hdep 0) (hdep i)

private lemma measureReal_pair_phaseSum_le
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (h : IsSequentialHalving L T A π ψ) {ℓ r : ℕ} (hℓ : ℓ < L)
    (hr : r < halvingSize k ℓ - (halvingSize k ℓ + 3) / 4) :
    (banditLaw ν π).real (phasePairEvent ν T A ℓ r) ≤
      Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * complexityH2 ν)) := by
  set q := (halvingSize k ℓ + 3) / 4
  have hi : q + r < halvingSize k ℓ := by omega
  let ε := (T ℓ : ℝ) * √(((q + 1 : ℕ) : ℝ) / complexityH2 ν)
  have htail := (hasSubgaussianMGF_nthArm_phaseSum_sub hν h hℓ hi).measure_ge_le (ε := ε)
    (by positivity)
  rw [neg_sq_sqrt_div_eq _ _ _ (complexityH2_nonneg ν)] at htail
  refine (measureReal_mono ?_).trans htail
  rintro ω ⟨hgap0, hgapb, hsum⟩
  have hcard : (A ℓ ω).card = halvingSize k ℓ := by
    simpa only [Fintype.card_fin] using (h.survivors ω).card_eq_halvingSize hℓ.le
  have hmean_sub : mean ν (nthArm (A ℓ ω) 0) - mean ν (nthArm (A ℓ ω) (q + r)) =
      gap ν (nthArm (A ℓ ω) (q + r)) := by rw [gap_def] at hgap0 ⊢; linarith
  have hrank : q + 1 ≤ (nthArm (A ℓ ω) (q + r) : ℕ) + 1 := by
    have := le_val_nthArm (S := A ℓ ω) (idx := q + r) (by rw [hcard]; exact hi); omega
  have hmul : ε ≤ T ℓ * gap ν (nthArm (A ℓ ω) (q + r)) :=
    mul_le_mul_of_nonneg_left (sqrt_div_complexityH2_le_gap ν hgapb hrank) (Nat.cast_nonneg _)
  rw [Set.mem_ofPred_eq, hmean_sub]
  linarith

private lemma indicator_phaseElim_le (hmono : Antitone (mean ν))
    (h : IsSequentialHalving L T A π ψ) {ℓ : ℕ} (hℓ : ℓ < L) (hm : 2 ≤ halvingSize k ℓ)
    (ω : ℕ → Fin k × ℝ) :
    (phaseElimEvent ν A ℓ).indicator
        (fun _ ↦ ((halvingSize k ℓ - (halvingSize k ℓ + 3) / 4 : ℕ) : ℝ)) ω ≤
      3 * ∑ r ∈ range (halvingSize k ℓ - (halvingSize k ℓ + 3) / 4),
        (phasePairEvent ν T A ℓ r).indicator (1 : (ℕ → Fin k × ℝ) → ℝ) ω := by
  classical
  set m := halvingSize k ℓ
  set q := (m + 3) / 4
  by_cases hω : ω ∈ phaseElimEvent ν A ℓ
  · rw [Set.indicator_of_mem hω]
    obtain ⟨⟨a, ha, hga⟩, hall⟩ := hω
    have hg0 : gap ν (nthArm (A ℓ ω) 0) = 0 :=
      le_antisymm ((monotone_gap_of_antitone_mean ν hmono (nthArm_zero_le ha)).trans_eq hga)
        (gap_nonneg ν _)
    have h0not : nthArm (A ℓ ω) 0 ∉ A (ℓ + 1) ω := fun hmem ↦ (hall _ hmem).ne' hg0
    have hcard : (A ℓ ω).card = m := by
      simpa only [Fintype.card_fin] using (h.survivors ω).card_eq_halvingSize hℓ.le
    have hcnt := card_le_three_mul_card_tail_survivors hcard hm ((h.survivors ω).subset ℓ hℓ)
      (by rw [(h.survivors ω).card_succ ℓ hℓ, hcard]) h0not
    have hsub : #{r ∈ range (m - q) | nthArm (A ℓ ω) (q + r) ∈ A (ℓ + 1) ω} ≤
        #{r ∈ range (m - q) | ω ∈ phasePairEvent ν T A ℓ r} := by
      refine card_le_card fun r hr ↦ ?_
      obtain ⟨hr_range, hr_mem⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨hr_range, hg0, hall _ hr_mem, ?_⟩
      simpa only [Fintype.card_fin] using (h.survivors ω).top ℓ hℓ (nthArm (A ℓ ω) (q + r)) hr_mem
        (nthArm (A ℓ ω) 0) (mem_sdiff.mpr ⟨nthArm_mem (by rw [hcard]; omega), h0not⟩)
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast hcnt.trans (Nat.mul_le_mul_left 3 hsub)
  · rw [Set.indicator_of_notMem hω]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ Set.indicator_nonneg (by simp) _)

private lemma measureReal_phaseElim_le_of_two_le
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hmono : Antitone (mean ν)) (h : IsSequentialHalving L T A π ψ) {ℓ : ℕ} (hℓ : ℓ < L)
    (hm : 2 ≤ halvingSize k ℓ) :
    (banditLaw ν π).real (phaseElimEvent ν A ℓ) ≤
      3 * Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * complexityH2 ν)) := by
  set m := halvingSize k ℓ
  set q := (m + 3) / 4
  have hE := measurableSet_phaseElimEvent (ν := ν) h hℓ
  have hF (r : ℕ) := measurableSet_phasePairEvent (ν := ν) h hℓ r
  have hint : ((m - q : ℕ) : ℝ) * (banditLaw ν π).real (phaseElimEvent ν A ℓ) ≤
      3 * ∑ r ∈ range (m - q), (banditLaw ν π).real (phasePairEvent ν T A ℓ r) := by
    have hmono_int := integral_mono (μ := banditLaw ν π) ((integrable_const _).indicator hE)
      ((integrable_finsetSum _ fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hF r)).const_mul 3)
      (indicator_phaseElim_le hmono h hℓ hm)
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm, integral_const_mul,
      integral_finsetSum _ fun r _ ↦ (integrable_const (1 : ℝ)).indicator (hF r)] at hmono_int
    simpa only [integral_indicator_const (1 : ℝ) (hF _), smul_eq_mul, mul_one] using hmono_int
  have hsum_le : ∑ r ∈ range (m - q), (banditLaw ν π).real (phasePairEvent ν T A ℓ r) ≤
      ((m - q : ℕ) : ℝ) * Real.exp (-((T ℓ * (q + 1) : ℕ) : ℝ) / (4 * c * complexityH2 ν)) := by
    have := sum_le_sum (s := range (m - q)) fun r hr ↦
      measureReal_pair_phaseSum_le hν h hℓ (mem_range.mp hr)
    simpa only [sum_const, card_range, nsmul_eq_mul] using this
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast (by omega : 0 < m - q) : (0 : ℝ) < ↑(m - q))
  linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 3)]

end PhaseHelpers

/-- **Phase survival bound.** In phase `ℓ` of a sequential-halving schedule on a `c`-sub-Gaussian
bandit with decreasing means, the probability that `A ℓ` contains an optimal arm while `A (ℓ + 1)`
contains none is at most `3 * exp (-(T ℓ * ((halvingSize k ℓ + 3) / 4 + 1)) / (4 * c * H₂))`. -/
theorem IsSequentialHalving.measureReal_phaseElim_le {k L : ℕ} [NeZero k]
    {ν : Fin k → ProbabilityMeasure ℝ} {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hmono : Antitone (mean ν)) {T : ℕ → ℕ} {A : ℕ → (ℕ → Fin k × ℝ) → Finset (Fin k)}
    {π : Policy (Fin k)} {ψ : (ℕ → Fin k × ℝ) → Fin k} (h : IsSequentialHalving L T A π ψ)
    {ℓ : ℕ} (hℓ : ℓ < L) :
    (banditLaw ν π).real
      {ω | (∃ a ∈ A ℓ ω, gap ν a = 0) ∧ ∀ a ∈ A (ℓ + 1) ω, 0 < gap ν a} ≤
      3 * Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * complexityH2 ν)) := by
  by_cases hm : 2 ≤ halvingSize k ℓ
  · exact measureReal_phaseElim_le_of_two_le hν hmono h hℓ hm
  · have hm1 : halvingSize k ℓ = 1 := by
      have hpos : 0 < halvingSize k ℓ := halvingSize_pos_iff.mpr (NeZero.pos k)
      omega
    have hempty : {ω | (∃ a ∈ A ℓ ω, gap ν a = 0) ∧ ∀ a ∈ A (ℓ + 1) ω, 0 < gap ν a} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨a, ha, hga⟩ hall
      have hcard : (A ℓ ω).card = 1 := by
        simpa only [Fintype.card_fin, hm1] using (h.survivors ω).card_eq_halvingSize hℓ.le
      have hcard' : (A (ℓ + 1) ω).card = 1 := by rw [(h.survivors ω).card_succ ℓ hℓ, hcard]
      have heq : A (ℓ + 1) ω = A ℓ ω :=
        eq_of_subset_of_card_le ((h.survivors ω).subset ℓ hℓ) (by omega)
      exact (hall a (heq ▸ ha)).ne' hga
    rw [hempty, measureReal_empty]
    positivity

private lemma exists_phaseElim_of_gap_pos {k L : ℕ} [NeZero k] (hkL : k ≤ 2 ^ L)
    {ν : Fin k → ProbabilityMeasure ℝ} (hmono : Antitone (mean ν))
    {T : ℕ → ℕ} {A : ℕ → Finset (Fin k)} {ω : ℕ → Fin k × ℝ} {ψ : Fin k}
    (h : IsHalvingSurvivors L T A ω ψ) (hψ : 0 < gap ν ψ) :
    ∃ ℓ < L, (∃ a ∈ A ℓ, gap ν a = 0) ∧ ∀ a ∈ A (ℓ + 1), 0 < gap ν a := by
  have h0 : ∃ a ∈ A 0, gap ν a = 0 :=
    ⟨0, by rw [h.first_eq]; exact mem_univ 0, gap_zero_of_antitone_mean ν hmono⟩
  have hL : ∀ a ∈ A L, 0 < gap ν a := by
    have hsing : A L = {ψ} := h.last_eq_singleton (by simpa only [Fintype.card_fin] using hkL)
    intro a ha; rw [hsing, mem_singleton] at ha; exact ha ▸ hψ
  suffices ∀ n ≤ L, (∀ a ∈ A n, 0 < gap ν a) →
      ∃ ℓ < n, (∃ a ∈ A ℓ, gap ν a = 0) ∧ ∀ a ∈ A (ℓ + 1), 0 < gap ν a from this L le_rfl hL
  intro n
  induction n with
  | zero => intro _ hall; obtain ⟨a, ha, hga⟩ := h0; exact absurd hga (hall a ha).ne'
  | succ n ih =>
    intro hn hall
    by_cases hopt : ∃ a ∈ A n, gap ν a = 0
    · exact ⟨n, Nat.lt_succ_self n, hopt, hall⟩
    · have hall' : ∀ a ∈ A n, 0 < gap ν a := fun a ha ↦
        lt_of_le_of_ne (gap_nonneg ν a) fun h0' ↦ hopt ⟨a, ha, h0'.symm⟩
      obtain ⟨ℓ, hℓ, h1, h2⟩ := ih (Nat.le_of_succ_le hn) hall'
      exact ⟨ℓ, Nat.lt_succ_of_lt hℓ, h1, h2⟩

/-- **Sequential halving error bound (general schedule).** On a `c`-sub-Gaussian bandit with
`k ≤ 2 ^ L` arms listed in decreasing order of mean, any halving schedule with `L` phases and
`T ℓ` plays per surviving arm in phase `ℓ` recommends a suboptimal arm with probability at most
`3 * ∑ ℓ ∈ range L, exp (-(T ℓ * ((halvingSize k ℓ + 3) / 4 + 1)) / (4 * c * complexityH2 ν))`. -/
theorem measureReal_gap_pos_le_of_isSequentialHalving {k L : ℕ} [NeZero k] (hkL : k ≤ 2 ^ L)
    (ν : Fin k → ProbabilityMeasure ℝ) {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hmono : Antitone (mean ν)) {T : ℕ → ℕ} {A : ℕ → (ℕ → Fin k × ℝ) → Finset (Fin k)}
    {π : Policy (Fin k)} {ψ : (ℕ → Fin k × ℝ) → Fin k} (h : IsSequentialHalving L T A π ψ) :
    (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} ≤
      3 * ∑ ℓ ∈ range L, Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * complexityH2 ν)) := by
  have hsub : {ω | 0 < gap ν (ψ ω)} ⊆ ⋃ ℓ ∈ range L, phaseElimEvent ν A ℓ := by
    intro ω hω
    obtain ⟨ℓ, hℓ, h1, h2⟩ := exists_phaseElim_of_gap_pos hkL hmono (h.survivors ω) hω
    exact Set.mem_biUnion (mem_range.mpr hℓ) ⟨h1, h2⟩
  calc (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)}
      ≤ (banditLaw ν π).real (⋃ ℓ ∈ range L, phaseElimEvent ν A ℓ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ ℓ ∈ range L, (banditLaw ν π).real (phaseElimEvent ν A ℓ) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ ℓ ∈ range L, 3 * Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
          (4 * c * complexityH2 ν)) :=
        sum_le_sum fun ℓ hℓ ↦ h.measureReal_phaseElim_le hν hmono (mem_range.mp hℓ)
    _ = _ := by rw [mul_sum]

end PhaseBound

/-! ### Even-split sequential halving on `2 ^ L` arms -/

section EvenSplit

/-- When `2 ^ L * L ∣ n`, every phase `ℓ < L` of the even-split halving schedule on `2 ^ L` arms
uses exactly `n / L` rounds. -/
theorem evenSplit_phase_rounds {L n ℓ : ℕ} (hn : 2 ^ L * L ∣ n) (hℓ : ℓ < L) :
    halvingSize (2 ^ L) ℓ * (n / (L * 2 ^ (L - ℓ))) = n / L := by
  rw [halvingSize_two_pow]
  obtain ⟨m, rfl⟩ := hn
  have hL : 0 < L := Nat.zero_lt_of_lt hℓ
  have hsplit : 2 ^ L = 2 ^ ℓ * 2 ^ (L - ℓ) := by rw [← pow_add, Nat.add_sub_of_le hℓ.le]
  calc 2 ^ (L - ℓ) * (2 ^ L * L * m / (L * 2 ^ (L - ℓ)))
      = 2 ^ (L - ℓ) * ((L * 2 ^ (L - ℓ)) * (2 ^ ℓ * m) / (L * 2 ^ (L - ℓ))) := by
        rw [hsplit]; ring_nf
    _ = 2 ^ (L - ℓ) * (2 ^ ℓ * m) := by rw [Nat.mul_div_right _ (by positivity)]
    _ = 2 ^ L * m := by rw [hsplit]; ring
    _ = L * (2 ^ L * m) / L := (Nat.mul_div_right _ hL).symm
    _ = 2 ^ L * L * m / L := by ring_nf

/-- When `2 ^ L * L ∣ n`, the even-split halving schedule on `2 ^ L` arms ends at round `n`. -/
theorem phaseStart_evenSplit {L n : ℕ} (hn : 2 ^ L * L ∣ n) :
    phaseStart (2 ^ L) (fun ℓ ↦ n / (L * 2 ^ (L - ℓ))) L = n := by
  rcases eq_or_ne L 0 with rfl | _
  · simp only [pow_zero, one_mul, zero_dvd_iff] at hn; simp [hn]
  · rw [phaseStart_def, sum_congr rfl fun ℓ hℓ ↦ evenSplit_phase_rounds hn (mem_range.mp hℓ),
      sum_const, card_range, smul_eq_mul]
    exact Nat.mul_div_cancel' (dvd_trans (dvd_mul_left L (2 ^ L)) hn)

private lemma evenSplit_exp_le {L n ℓ : ℕ} (hn : 2 ^ L * L ∣ n) (hL : L ≠ 0) (hℓ : ℓ < L)
    (c : ℝ≥0) {H : ℝ} (hH : 0 ≤ H) :
    Real.exp (-((n / (L * 2 ^ (L - ℓ)) * ((halvingSize (2 ^ L) ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * H)) ≤
      Real.exp (-(n : ℝ) / (16 * c * L * H)) := by
  apply Real.exp_le_exp.mpr
  rcases eq_or_ne (4 * (c : ℝ) * H) 0 with hzero | hne
  · rw [show 16 * (c : ℝ) * (L : ℝ) * H = 4 * (L : ℝ) * (4 * (c : ℝ) * H) by ring, hzero,
      mul_zero, div_zero, div_zero]
  · have hpos : 0 < 4 * (c : ℝ) * H :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg (by norm_num) c.coe_nonneg) hH) (Ne.symm hne)
    have h4L : (0 : ℝ) < 4 * (L : ℝ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL))
    have hmul : n ≤ 4 * L * (n / (L * 2 ^ (L - ℓ)) *
        ((halvingSize (2 ^ L) ℓ + 3) / 4 + 1)) := by
      have hstep : halvingSize (2 ^ L) ℓ ≤ 4 * ((halvingSize (2 ^ L) ℓ + 3) / 4 + 1) := by omega
      have hdiv : L * (n / L) = n := Nat.mul_div_cancel' (dvd_trans (dvd_mul_left L (2 ^ L)) hn)
      calc n = L * (halvingSize (2 ^ L) ℓ * (n / (L * 2 ^ (L - ℓ)))) := by
            rw [evenSplit_phase_rounds hn hℓ, hdiv]
        _ ≤ L * (4 * ((halvingSize (2 ^ L) ℓ + 3) / 4 + 1) * (n / (L * 2 ^ (L - ℓ)))) :=
            Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hstep)
        _ = _ := by ring
    rw [show 16 * (c : ℝ) * (L : ℝ) * H = (4 * (L : ℝ)) * (4 * (c : ℝ) * H) by ring,
      neg_div, neg_div, neg_le_neg_iff, ← div_div, div_le_div_iff_of_pos_right hpos,
      div_le_iff₀' h4L]
    exact_mod_cast hmul

/-- **Sequential halving error bound (even budget split).** On a `c`-sub-Gaussian bandit with
`2 ^ L` arms listed in decreasing order of mean and a budget `n` divisible by `2 ^ L * L`,
sequential halving with `n / (L * 2 ^ (L - ℓ))` plays per surviving arm in phase `ℓ` recommends a
suboptimal arm with probability at most `3 * L * exp (-n / (16 * c * L * complexityH2 ν))`. -/
theorem measureReal_gap_pos_le_sequentialHalving {L n : ℕ} (hn : 2 ^ L * L ∣ n)
    (ν : Fin (2 ^ L) → ProbabilityMeasure ℝ) {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    (hmono : Antitone (mean ν)) {A : ℕ → (ℕ → Fin (2 ^ L) × ℝ) → Finset (Fin (2 ^ L))}
    {π : Policy (Fin (2 ^ L))} {ψ : (ℕ → Fin (2 ^ L) × ℝ) → Fin (2 ^ L)}
    (h : IsSequentialHalving L (fun ℓ ↦ n / (L * 2 ^ (L - ℓ))) A π ψ) :
    (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} ≤
      3 * L * Real.exp (-(n : ℝ) / (16 * c * L * complexityH2 ν)) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp [gap_eq_zero_of_subsingleton]
  calc (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)}
      ≤ 3 * ∑ ℓ ∈ range L, Real.exp (-((n / (L * 2 ^ (L - ℓ)) *
          ((halvingSize (2 ^ L) ℓ + 3) / 4 + 1) : ℕ) : ℝ) / (4 * c * complexityH2 ν)) :=
        measureReal_gap_pos_le_of_isSequentialHalving le_rfl ν hν hmono h
    _ ≤ 3 * ∑ _ℓ ∈ range L, Real.exp (-(n : ℝ) / (16 * c * L * complexityH2 ν)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun ℓ hℓ ↦ evenSplit_exp_le hn hL (mem_range.mp hℓ) c (complexityH2_nonneg ν))
          (by norm_num)
    _ = 3 * L * Real.exp (-(n : ℝ) / (16 * c * L * complexityH2 ν)) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]

end EvenSplit

/-! ### Degenerate checks and sharpness examples -/

section Examples

private lemma hasSubgaussianMGF_diracProba_sub_mean {ι : Type*} (y : ι → ℝ) (c : ℝ≥0) (a : ι) :
    HasSubgaussianMGF (fun x ↦ x - mean (fun b ↦ diracProba (y b)) a) c
      (diracProba (y a) : Measure ℝ) := by
  refine ⟨fun t ↦ by simpa only [mean_diracProba, diracProba_toMeasure] using
      integrable_dirac (f := fun x ↦ Real.exp (t * (x - y a))) (by simp), fun t ↦ ?_⟩
  rw [mgf, mean_diracProba, diracProba_toMeasure, integral_dirac]
  simpa only [sub_self, mul_zero, Real.exp_zero] using Real.one_le_exp (by positivity)

private lemma diracTwo_props :
    let ν : Fin 2 → ProbabilityMeasure ℝ := fun i ↦ diracProba (if i = 0 then 1 else 0)
    Antitone (mean ν) ∧ gap ν 0 = 0 ∧ gap ν 1 = 1 ∧ complexityH2 ν = 2 := by
  intro ν
  have hmean0 : mean ν 0 = 1 := by simp [ν]
  have hmean1 : mean ν 1 = 0 := by simp [ν]
  have hsup : univ.sup' univ_nonempty (mean ν) = 1 :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [hmean0, hmean1])
      (hmean0 ▸ le_sup' (mean ν) (mem_univ (0 : Fin 2)))
  have hgap0 : gap ν 0 = 0 := by rw [gap_def, hsup, hmean0, sub_self]
  have hgap1 : gap ν 1 = 1 := by rw [gap_def, hsup, hmean1, sub_zero]
  refine ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, hgap0, hgap1,
    le_antisymm (sup'_le _ _ fun i _ ↦ by
      fin_cases i
      · simp [hgap0]
      · simp [hgap1]; norm_num) ?_⟩
  have := le_complexityH2 ν 1
  simp only [Fin.val_one, Nat.cast_one, hgap1, one_pow, div_one] at this
  linarith

private lemma isSequentialHalving_diracTwo_zeroPlays :
    IsSequentialHalving 1 (fun ℓ ↦ 1 / (1 * 2 ^ (1 - ℓ)))
      (fun ℓ _ ↦ if ℓ = 0 then (univ : Finset (Fin (2 ^ 1))) else {1})
      (Policy.const 0) (fun _ ↦ 1) := by
  let T : ℕ → ℕ := fun ℓ ↦ 1 / (1 * 2 ^ (1 - ℓ))
  have hs1 : phaseStart 2 T 1 = 0 := by
    rw [phaseStart_succ, phaseStart_zero, show T 0 = 0 by decide, mul_zero, add_zero]
  refine ⟨fun ω ↦ ⟨rfl, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ a _ b _ ↦ ?_, by simp⟩,
    fun ℓ _ a ↦ by by_cases hℓ : ℓ = 0 <;> simp [hℓ],
    fun _ _ _ _ _ _ ↦ rfl, (Policy.const_playsIn 0).mono fun t ω ↦ ?_⟩
  · obtain rfl : ℓ = 0 := by omega
    simp
  · obtain rfl : ℓ = 0 := by omega
    simp
  · obtain rfl : ℓ = 0 := by omega
    change phaseSum b (phaseStart 2 T 0) (phaseStart 2 T 1) ω ≤
      phaseSum a (phaseStart 2 T 0) (phaseStart 2 T 1) ω
    rw [phaseStart_zero, hs1, phaseSum_self, phaseSum_self]
  · have hle : phaseStart (Fintype.card (Fin (2 ^ 1))) T 1 ≤ t := by
      rw [Fintype.card_fin]; exact hs1.le.trans (Nat.zero_le t)
    rw [halvingAvailableArms_eq_univ _ hle]
    exact Set.subset_univ _

/-- Check (`k = 1`, `L = 0`): with one arm and zero phases, both bounds and the error vanish. -/
example (ν : Fin (2 ^ 0) → ProbabilityMeasure ℝ) {c : ℝ≥0}
    (hν : ∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ))
    {A : ℕ → (ℕ → Fin (2 ^ 0) × ℝ) → Finset (Fin (2 ^ 0))}
    {π : Policy (Fin (2 ^ 0))} {ψ : (ℕ → Fin (2 ^ 0) × ℝ) → Fin (2 ^ 0)}
    (h : IsSequentialHalving 0 (fun ℓ ↦ 0 / (0 * 2 ^ (0 - ℓ))) A π ψ) :
    (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} = 0 ∧
      (3 : ℝ) * ∑ ℓ ∈ range 0, Real.exp (-((0 * ((halvingSize 1 ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * c * complexityH2 ν)) = 0 ∧
      3 * (0 : ℕ) * Real.exp (-(0 : ℝ) / (16 * c * (0 : ℕ) * complexityH2 ν)) = 0 := by
  have hmono : Antitone (mean ν) := fun a b _ ↦ by rw [show a = b by omega]
  have _ := measureReal_gap_pos_le_of_isSequentialHalving le_rfl ν hν hmono h
  have _ := measureReal_gap_pos_le_sequentialHalving (dvd_refl 0) ν hν hmono h
  have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
  simp [gap_eq_zero_of_subsingleton]

/-- Check (`c = 0` and all-optimal arms): when every arm is optimal, `complexityH2` vanishes and
the `c = 0` general bound evaluates to `3 * L`. -/
example {k L : ℕ} [NeZero k] (ν : Fin k → ProbabilityMeasure ℝ) (T : ℕ → ℕ)
    (hopt : ∀ i : Fin k, gap ν i = 0) :
    complexityH2 ν = 0 ∧
      (3 : ℝ) * ∑ ℓ ∈ range L, Real.exp (-((T ℓ * ((halvingSize k ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * ((0 : ℝ≥0) : ℝ) * complexityH2 ν)) = 3 * L :=
  ⟨(complexityH2_eq_zero_iff ν).mpr hopt, by simp⟩

/-- Sharpness of `k ≤ 2 ^ L` in `measureReal_gap_pos_le_of_isSequentialHalving`: with `k = 2`
arms and `L = 0` phases, a halving schedule may recommend the suboptimal arm with probability `1`,
exceeding the empty-sum bound `0`. -/
example :
    let ν : Fin 2 → ProbabilityMeasure ℝ := fun i ↦ diracProba (if i = 0 then 1 else 0)
    ∃ (A : ℕ → (ℕ → Fin 2 × ℝ) → Finset (Fin 2)) (π : Policy (Fin 2))
      (ψ : (ℕ → Fin 2 × ℝ) → Fin 2),
      (∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) 1 (ν a : Measure ℝ)) ∧
      Antitone (mean ν) ∧ IsSequentialHalving 0 (fun _ ↦ 1) A π ψ ∧
      (3 : ℝ) * ∑ ℓ ∈ range 0, Real.exp (-((1 * ((halvingSize 2 ℓ + 3) / 4 + 1) : ℕ) : ℝ) /
        (4 * ((1 : ℝ≥0) : ℝ) * complexityH2 ν)) <
        (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} := by
  intro ν
  obtain ⟨hmono, _, hgap1, _⟩ := diracTwo_props
  refine ⟨fun _ _ ↦ univ, Policy.const 0, fun _ ↦ 1,
    hasSubgaussianMGF_diracProba_sub_mean _ 1, hmono, ?_, by dsimp only [ν]; simp [hgap1]⟩
  refine ⟨fun _ ↦ ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    mem_univ _⟩, fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ rfl,
    (Policy.const_playsIn 0).mono fun _ _ ↦ by
      rw [halvingAvailableArms_eq_univ _ (by simp)]; exact Set.subset_univ _⟩

/-- Sharpness of the divisibility hypothesis `2 ^ L * L ∣ n` in
`measureReal_gap_pos_le_sequentialHalving`: for `L = 1`, `n = 1`, `c = 1 / 100`, and deterministic
arms `(1, 0)`, natural-number floor division gives `T 0 = 0` plays, allowing tie-breaking to name
the suboptimal arm with error `1 > 3 * exp (-25 / 8)`. -/
example :
    let ν : Fin (2 ^ 1) → ProbabilityMeasure ℝ := fun i ↦ diracProba (if i = 0 then 1 else 0)
    let c : ℝ≥0 := (1 : ℝ≥0) / 100
    ∃ (A : ℕ → (ℕ → Fin (2 ^ 1) × ℝ) → Finset (Fin (2 ^ 1))) (π : Policy (Fin (2 ^ 1)))
      (ψ : (ℕ → Fin (2 ^ 1) × ℝ) → Fin (2 ^ 1)),
      (∀ a, HasSubgaussianMGF (fun x ↦ x - mean ν a) c (ν a : Measure ℝ)) ∧
      Antitone (mean ν) ∧
      IsSequentialHalving 1 (fun ℓ ↦ 1 / (1 * 2 ^ (1 - ℓ))) A π ψ ∧
      3 * (1 : ℕ) * Real.exp (-(1 : ℝ) / (16 * c * (1 : ℕ) * complexityH2 ν)) <
        (banditLaw ν π).real {ω | 0 < gap ν (ψ ω)} := by
  intro ν c
  obtain ⟨hmono, _, hgap1, hH2⟩ := diracTwo_props
  refine ⟨fun ℓ _ ↦ if ℓ = 0 then univ else {1}, Policy.const 0, fun _ ↦ 1,
    hasSubgaussianMGF_diracProba_sub_mean _ c, hmono, isSequentialHalving_diracTwo_zeroPlays, ?_⟩
  have hprob : (banditLaw ν (Policy.const 0)).real
      {ω : ℕ → Fin (2 ^ 1) × ℝ | 0 < gap ν ((fun _ ↦ 1) ω)} = 1 := by
    simp [show gap ν 1 = 1 from hgap1]
  rw [hprob, show complexityH2 ν = 2 from hH2, Nat.cast_one, mul_one,
    show -(1 : ℝ) / (16 * (c : ℝ) * 1 * 2) = -(25 / 8) by
      simp only [c, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; norm_num,
    Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
  linarith [Real.add_one_le_exp (25 / 8 : ℝ)]

end Examples

end TauCeti.Bandit
