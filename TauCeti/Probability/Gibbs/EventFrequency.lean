/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
public import TauCeti.Probability.Gibbs.Specification
import TauCeti.Probability.Concentration.BinaryRelativeEntropy

/-!
# Frequencies of local events under a Gibbs measure

Let `μ` be a Gibbs probability measure for `γ`, with `B i`, `i ∈ s`, be finitely many events
with finite sets of sites `Λ i` such that `B j` is determined by the spins off `Λ i` whenever
`i ≠ j`. The typical example is that of events `B i` determined by the spins in pairwise disjoint
blocks `Λ i`. If each `B i` has conditional probability at most `p` given the spins off `Λ i`, the
number of events that occur is no larger than a binomial variable, as far as the Chernoff bound can
tell: for `q ≥ p`, at least `q #s` of them occur with probability at most
`exp (-#s klBin q p)`, where `klBin` is the binary relative entropy. If each conditional probability
is at least `p`, the same bound holds for the probability that at most `q #s` events occur, for
`q ≤ p`. So along families of events with `#s → ∞`, the frequency of occurrence is at least
`p - ε` with probability tending to one for every `ε > 0`.

The tail bounds allow different conditional bounds `r i` whose average is at most `p` for the
upper tail or at least `p` for the lower tail. For finite Gibbs measures, the bounds scale by the
total mass and the exceptional sets in the frequency theorem have measure tending to zero.

At the endpoints `p = 0` of the upper tail and `p = 1` of the lower tail, `klBin q p` takes a
nonpositive junk value for `q` strictly between `0` and `1`, and the bound is trivial there.

The events need not be independent, and no mixing, ergodicity or uniqueness of the Gibbs measure is
assumed.

## Main statements

* `TauCeti.Specification.IsGibbs.measureReal_le_card_filter_mem_le` and
  `TauCeti.Specification.IsGibbs.measureReal_card_filter_mem_le_le`: the upper and the lower tail
  of the number of events that occur.
* `TauCeti.Specification.IsGibbs.tendsto_measure_frequency_le`: the lower bound in probability for
  the frequency.

## References

* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer (2010), Lemma 5.1, p. 194,
  for neighbourhood configurations on a coding set.
* A. Panconesi and A. Srinivasan, *Randomized distributed edge coloring via an extension of the
  Chernoff–Hoeffding bounds*, SIAM J. Comput. 26 (1997), 350–368.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Finset

namespace TauCeti.Specification

variable {Γ I S : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S] [MeasurableSpace S]
  {X : Subshift Γ I S} {γ : Specification X} {μ : Measure X} {ι : Type*} {Λ : ι → Finset I}
  {B : ι → Set X} {s : Finset ι}

/-- A lower bound for a conditional probability is at most `1`, if it holds almost everywhere for a
nonzero measure. -/
private theorem le_one_of_ae_le_kernel [NeZero μ] {Λ : Finset I} {B : Set X} {p : ℝ≥0∞}
    (hp : ∀ᵐ ω ∂μ, p ≤ γ.kernel Λ ω B) : p ≤ 1 := by
  obtain ⟨ω, hω⟩ := hp.exists
  exact hω.trans prob_le_one

section Tail

variable [∀ ω, DecidablePred fun i ↦ ω ∈ B i] {r : ι → ℝ≥0} {p q : ℝ}

/-- The upper tail `IsGibbs.measureReal_le_card_filter_mem_le` for Gibbs probability measures. -/
private theorem IsGibbs.measureReal_le_card_filter_mem_le_aux [IsProbabilityMeasure μ]
    (hμ : γ.IsGibbs μ) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hext : (s : Set ι).Pairwise fun i j ↦ MeasurableSet[X.exterior (Λ i)] (B j))
    (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, γ.kernel (Λ i) ω (B i) ≤ r i)
    (hsum : ∑ i ∈ s, (r i : ℝ) ≤ #s * p) (hpq : p ≤ q) :
    μ.real {ω | q * #s ≤ #{i ∈ s | ω ∈ B i}} ≤ Real.exp (-(#s * klBin q p)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rcases lt_or_ge 1 q with hq | hq
  · -- at most `#s` of the events occur
    have hempty : {ω | q * #s ≤ #{i ∈ s | ω ∈ B i}} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have h₁ : (#{i ∈ s | ω ∈ B i} : ℝ) ≤ #s := by exact_mod_cast s.card_filter_le _
      have h₂ : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
      rw [mem_ofPred_eq] at hω
      nlinarith
    simpa [hempty] using Real.exp_nonneg _
  have hcyl (T : Finset ι) (hT : T ⊆ s) :
      ∫ ω, ∏ i ∈ T, (B i).indicator (1 : X → ℝ) ω ∂μ ≤ ∏ i ∈ T, (r i : ℝ) := by
    have hBT : MeasurableSet (⋂ i ∈ T, B i) :=
      .biInter T.countable_toSet fun i hi ↦ hB i (hT hi)
    simp_rw [prod_indicator_const_apply, one_pow]
    rw [integral_indicator_one hBT]
    have := hμ.measure_biInter_le_prod (fun i hi ↦ hB i (hT hi))
      (hext.mono (Finset.coe_subset.2 hT)) (fun i hi ↦ hp i (hT hi))
    rw [measure_univ, mul_one] at this
    simpa [measureReal_def, ENNReal.toReal_prod] using
      ENNReal.toReal_mono (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top) this
  have h := Probability.measureReal_sum_ge_le_exp_klBin_of_cylinder (μ := μ) (s := s)
    (X := fun i ↦ (B i).indicator (1 : X → ℝ))
    (fun i hi ↦ (measurable_one.indicator (hB i hi)).aemeasurable)
    (fun i _ ↦ ae_of_all _ fun ω ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
      indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩) hcyl hpq hq hsum
  simpa [indicator_apply] using h

/-- **Upper tail for the number of local events.** Let each `B j`, `j ∈ s`, be determined by the
spins off `Λ i` for every other `i ∈ s`, and let the conditional probability of `B i` given the
spins off `Λ i` be almost surely at most `r i`, with `∑ i ∈ s, r i` at most `#s * p`.
Then for `q ≥ p`, at least `q #s` of the
events occur with measure at most `exp (-#s klBin q p)` times the total mass. -/
theorem IsGibbs.measureReal_le_card_filter_mem_le [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ)
    (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hext : (s : Set ι).Pairwise fun i j ↦ MeasurableSet[X.exterior (Λ i)] (B j))
    (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, γ.kernel (Λ i) ω (B i) ≤ r i)
    (hsum : ∑ i ∈ s, (r i : ℝ) ≤ #s * p) (hpq : p ≤ q) :
    μ.real {ω | q * #s ≤ #{i ∈ s | ω ∈ B i}} ≤ Real.exp (-(#s * klBin q p)) * μ.real univ := by
  rcases eq_zero_or_neZero μ with rfl | hμ₀
  · simp
  -- Normalize `μ` to a probability measure.
  have h := (hμ.smul (μ univ)⁻¹).measureReal_le_card_filter_mem_le_aux hB hext
    (fun i hi ↦ Measure.ae_smul_measure (hp i hi) _) hsum hpq
  rwa [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, ← measureReal_def,
    inv_mul_le_iff₀' measureReal_univ_pos] at h

/-- **Lower tail for the number of local events.** Let each `B j`, `j ∈ s`, be determined by the
spins off `Λ i` for every other `i ∈ s`, and let the conditional probability of `B i` given the
spins off `Λ i` be almost surely at least `r i`, with `∑ i ∈ s, r i` at least `#s * p`.
Then for `q ≤ p`, at most `q #s` of the events
occur with measure at most `exp (-#s klBin q p)` times the total mass. -/
theorem IsGibbs.measureReal_card_filter_mem_le_le [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ)
    (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hext : (s : Set ι).Pairwise fun i j ↦ MeasurableSet[X.exterior (Λ i)] (B j))
    (hp : ∀ i ∈ s, ∀ᵐ ω ∂μ, r i ≤ γ.kernel (Λ i) ω (B i))
    (hsum : #s * p ≤ ∑ i ∈ s, (r i : ℝ)) (hqp : q ≤ p) :
    μ.real {ω | (#{i ∈ s | ω ∈ B i} : ℝ) ≤ q * #s} ≤
      Real.exp (-(#s * klBin q p)) * μ.real univ := by
  rcases eq_zero_or_neZero μ with rfl | hμ₀
  · simp
  have hr (i : ι) (hi : i ∈ s) : r i ≤ 1 := by exact_mod_cast le_one_of_ae_le_kernel (hp i hi)
  have hsum' : ∑ i ∈ s, ((1 - r i : ℝ≥0) : ℝ) ≤ #s * (1 - p) := by
    calc
      _ = ∑ i ∈ s, (1 - (r i : ℝ)) := Finset.sum_congr rfl fun i hi ↦ by
        rw [NNReal.coe_sub (hr i hi), NNReal.coe_one]
      _ ≤ _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
  classical
  -- Apply the upper tail to the complements of the events.
  have h := hμ.measureReal_le_card_filter_mem_le (B := fun i ↦ (B i)ᶜ)
    (r := fun i ↦ 1 - r i) (p := 1 - p) (q := 1 - q)
    (fun i hi ↦ (hB i hi).compl) (fun i hi j hj hij ↦ (hext hi hj hij).compl)
    (fun i hi ↦ (hp i hi).mono fun ω hω ↦ ?_) hsum' (by linarith)
  · rw [klBin_one_sub_one_sub] at h
    refine (measureReal_mono fun ω hω ↦ ?_).trans h
    have hcard : (#{i ∈ s | ω ∈ B i} : ℝ) + #{i ∈ s | ω ∈ (B i)ᶜ} = #s := by
      exact_mod_cast s.card_filter_add_card_filter_not (fun i ↦ ω ∈ B i)
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  · rw [prob_compl_eq_one_sub (hB i hi), ENNReal.coe_sub, ENNReal.coe_one]
    gcongr

end Tail

/-- **Frequencies of local events.** Let `s n` be finite index sets with `#(s n) → ∞`. For each
`n`, let `B j`, `j ∈ s n`, be determined by the spins off `Λ i` for every other `i ∈ s n`, and let
the conditional probability of `B i` given the spins off `Λ i` be almost surely at least `p`. Then
for every `ε > 0`, the proportion of the events `B i`, `i ∈ s n`, that occur is larger than `p - ε`
off a set whose measure tends to `0`. -/
theorem IsGibbs.tendsto_measure_frequency_le [IsFiniteMeasure μ] (hμ : γ.IsGibbs μ)
    [∀ ω, DecidablePred fun i ↦ ω ∈ B i] {α : Type*} {l : Filter α} {s : α → Finset ι} {p : ℝ}
    (hs : Tendsto (fun n ↦ #(s n)) l atTop) (hB : ∀ n, ∀ i ∈ s n, MeasurableSet (B i))
    (hext : ∀ n, (s n : Set ι).Pairwise fun i j ↦ MeasurableSet[X.exterior (Λ i)] (B j))
    (hp : ∀ n, ∀ i ∈ s n, ∀ᵐ ω ∂μ, ENNReal.ofReal p ≤ γ.kernel (Λ i) ω (B i)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n ↦ μ {ω | (#(s n) : ℝ)⁻¹ * #{i ∈ s n | ω ∈ B i} ≤ p - ε}) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  rcases eq_zero_or_neZero μ with rfl | hμ₀
  · simp
  rcases lt_or_ge (p - ε) 0 with hpε | hpε
  · -- the frequency is nonnegative
    have hempty (n : α) : {ω | (#(s n) : ℝ)⁻¹ * #{i ∈ s n | ω ∈ B i} ≤ p - ε} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ (hpε.trans_le (by positivity)).not_ge hω
    simp [hempty]
  -- Use the lower tail with the bound `p - ε / 2 ∈ (0, 1)` for the conditional probabilities.
  have hp₁ : p ≤ 1 := by
    obtain ⟨n, hn⟩ := (hs.eventually_gt_atTop 0).exists
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hn
    exact ENNReal.ofReal_le_one.1 (le_one_of_ae_le_kernel (hp n i hi))
  have hmem : p - ε ∈ Icc (0 : ℝ) 1 := ⟨hpε, by linarith⟩
  have hmem' : p - ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hkl : 0 < klBin (p - ε) (p - ε / 2) :=
    (klBin_nonneg hmem hmem').lt_of_ne' ((klBin_eq_zero_iff hmem hmem').not.2 (by linarith))
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal
      (Real.exp (-(#(s n) * klBin (p - ε) (p - ε / 2))) * μ.real univ)) l (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hs).atTop_mul_const hkl)).mul_const (μ.real univ)
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans
    (hμ.measureReal_card_filter_mem_le_le (r := fun _ ↦ (p - ε / 2).toNNReal)
      (p := p - ε / 2) (q := p - ε) (hB n)
      (hext n) (fun i hi ↦ (hp n i hi).mono fun ω hω ↦
        (ENNReal.ofReal_le_ofReal (by linarith)).trans hω)
      (by simp [mul_sub, Real.coe_toNNReal _ hmem'.1.le])
      (by linarith)))
  rwa [mem_ofPred_eq, mul_comm, ← inv_mul_le_iff₀ (by exact_mod_cast hn)]

end TauCeti.Specification
