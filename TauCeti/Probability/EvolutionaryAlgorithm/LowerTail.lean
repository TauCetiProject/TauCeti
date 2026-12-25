/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.EvolutionaryAlgorithm.ElitistKernel
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.EvolutionaryAlgorithm.HammingBound

/-!
# Lower tail and expectation lower bounds for elitist bit-flip mutation

For any objective `f : (Fin n → Bool) → β` (with any decidable relation `≤`), any target string
`xstar`, and standard bit mutation `bitFlipMask n p` at rate `p ∈ [0, 1]`, an elitist step leaves
every unflipped bit unchanged regardless of acceptance. Consequently, a bit that initially differs
from `xstar` and is not flipped during the first `t` steps cannot match `xstar` at time `t`.

By induction on `t` via first-step analysis of the hitting time and the one-step Hamming estimate
`TauCeti.integral_pow_hammingDist_elitistKernel_le`, the probability of reaching `xstar` from `x`
within `t` steps is at most `(1 - (1 - p) ^ t) ^ hammingDist x xstar`. Averaging over a uniform
start gives the universal lower tail bound `(1 - (1 - p) ^ t / 2) ^ n`, and summing or applying
Markov's inequality to the complementary tail yields universal lower bounds on the mean hitting
time: for every rate `p`, at least `(1 - exp (-1)) * ((1 - p) / p) * log (n / 2)`, and in
particular for every rate `p ≤ 1 / n` (such as the standard `(1+1)` EA rate `1 / n`), at least
`(1 - exp (-1)) * (n - 1) * log (n / 2)`.

## Main results

* `TauCeti.hittingTime_le_prob_dirac_le`: from a fixed start `x`, the probability of hitting
  `xstar` by time `t` is at most `(1 - (1 - p) ^ t) ^ hammingDist x xstar`.
* `TauCeti.hittingTime_le_prob_measure_le`: mixture bound for any initial measure `ν`.
* `TauCeti.hittingTime_le_prob_le`: from a uniform start, the probability of hitting `xstar` by
  time `t` is at most `(1 - (1 - p) ^ t / 2) ^ n`.
* `TauCeti.hittingTime_le_prob_finset_le`: union bound for hitting any finite set of targets `A`.
* `TauCeti.le_hittingTime_gt_prob`: complementary lower bound `1 - (1 - (1 - p) ^ t / 2) ^ n` on
  the probability that the hitting time exceeds `t`.
* `TauCeti.meanHittingTime_ge_tsum_of_bitFlip` and `TauCeti.meanHittingTime_ge_mul_of_bitFlip`:
  tail-series and single-horizon lower bounds on the mean hitting time from a uniform start at any
  mutation rate `p`.
* `TauCeti.meanHittingTime_ge_of_bitFlip_rate`: rate-general logarithmic lower bound
  `(1 - exp (-1)) * ((1 - p) / p) * log (n / 2)` for every mutation rate `p`.
* `TauCeti.meanHittingTime_ge_of_bitFlip`: coupon-collector lower bound
  `(1 - exp (-1)) * (n - 1) * log (n / 2)` for every objective, every target `xstar`, and every
  mutation rate `p ≤ 1 / n`.

## References

* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), Theorem 1.9.4 (lower tail bound for the `(1+1)` EA at rate `1 / n`
  with a unique global maximum; proved here for arbitrary objectives, targets, and mutation rates,
  together with the resulting expectation lower bounds).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped symmDiff ENNReal

namespace TauCeti

variable {n : ℕ}

/-! ### First-step recurrence and tail-sum formula for hitting times -/

/-- Adding one in `WithTop ℕ` stays at most `t + 1` iff the original value is at most `t`. -/
private theorem withTop_add_one_le_succ_iff (s : WithTop ℕ) (t : ℕ) :
    s + 1 ≤ ((t + 1 : ℕ) : WithTop ℕ) ↔ s ≤ (t : WithTop ℕ) := by
  induction s using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [← Nat.cast_withTop k]
    norm_cast
    omega

/-- The event that a path hits a measurable set `A` by time `t` is measurable. -/
private theorem measurableSet_hittingAfter_le {S : Type*} [MeasurableSpace S] {A : Set S}
    (hA : MeasurableSet A) (t : ℕ) :
    MeasurableSet {ω : ℕ → S | Function.hittingAfter ω A 0 ≤ (t : WithTop ℕ)} :=
  (measurableSet_Iic (a := (t : WithTop ℕ))).preimage (measurable_hittingAfter_coord hA 0)

/-- The event that a path does not hit a measurable set `A` by time `t` is measurable. -/
private theorem measurableSet_lt_hittingAfter {S : Type*} [MeasurableSpace S] {A : Set S}
    (hA : MeasurableSet A) (t : ℕ) :
    MeasurableSet {ω : ℕ → S | (t : WithTop ℕ) < Function.hittingAfter ω A 0} :=
  (measurableSet_Ioi (a := (t : WithTop ℕ))).preimage (measurable_hittingAfter_coord hA 0)

/-- Hitting a set `A` by time `0` is the same as starting in `A` at time `0`. -/
private theorem hittingAfter_le_zero_eq {S : Type*} (A : Set S) :
    {ω : ℕ → S | Function.hittingAfter ω A 0 ≤ ((0 : ℕ) : WithTop ℕ)} =
      (fun ω : ℕ → S => ω 0) ⁻¹' A := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_preimage, Nat.cast_withTop, Function.hittingAfter_le_iff]
  constructor
  · rintro ⟨k, ⟨-, hk0⟩, hkA⟩
    simpa [Nat.eq_zero_of_le_zero hk0] using hkA
  · intro h0
    exact ⟨0, ⟨le_rfl, le_rfl⟩, h0⟩

/-- Started outside a measurable set `A`, a Markov chain hits `A` at time `0` with probability
zero. -/
private theorem markovChainLaw_dirac_hittingAfter_le_zero_of_notMem {S : Type*}
    [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω A 0 ≤ (0 : ℕ)} = 0 := by
  rw [hittingAfter_le_zero_eq, ← Measure.map_apply (measurable_pi_apply 0) hA,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hx]

/-- First-step analysis for the hitting-time distribution: started at `x ∉ A`, the probability of
hitting `A` by time `t + 1` is the average over one step of hitting `A` by time `t`. -/
private theorem markovChainLaw_dirac_hittingAfter_le_succ_of_notMem {S : Type*}
    [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}
    (hA : MeasurableSet A) {x : S} (hx : x ∉ A) (t : ℕ) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 ≤ ((t + 1 : ℕ) : WithTop ℕ)} =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 ≤ (t : WithTop ℕ)} ∂κ x := by
  let F : WithTop ℕ → ℝ≥0∞ := Set.indicator {s | s ≤ ((t + 1 : ℕ) : WithTop ℕ)} 1
  have hL : ∫⁻ ω, F (Function.hittingAfter ω A 0) ∂markovChainLaw (Measure.dirac x) κ =
      markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 0 ≤ ((t + 1 : ℕ) : WithTop ℕ)} := by
    rw [← lintegral_indicator_one (measurableSet_hittingAfter_le hA (t + 1))]
    refine lintegral_congr fun ω => ?_
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hR (y : S) : ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ =
      markovChainLaw (Measure.dirac y) κ
        {ω | Function.hittingAfter ω A 0 ≤ (t : WithTop ℕ)} := by
    rw [← lintegral_indicator_one (measurableSet_hittingAfter_le hA t)]
    refine lintegral_congr fun ω => ?_
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      withTop_add_one_le_succ_iff]
  simpa only [hL, hR] using lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hx F

/-- Every extended natural number read in `ℝ≥0∞` is the sum of the indicators `1_{s < a}` over
`s : ℕ`. -/
private theorem enat_toENNReal_eq_tsum (a : WithTop ℕ) :
    ENat.toENNReal a =
      ∑' s : ℕ, ({x : WithTop ℕ | (s : WithTop ℕ) < x}).indicator (1 : WithTop ℕ → ℝ≥0∞) a := by
  have h : ∀ b : ℕ∞,
      ENat.toENNReal b = ∑' s : ℕ, ({x : ℕ∞ | (s : ℕ∞) < x}).indicator (1 : ℕ∞ → ℝ≥0∞) b := by
    intro b
    induction b with
    | top =>
      rw [ENat.toENNReal_top]
      have h1 : (fun s : ℕ => ({x : ℕ∞ | (s : ℕ∞) < x}).indicator (1 : ℕ∞ → ℝ≥0∞) ⊤) =
          fun _ => 1 := funext fun s => by simp [ENat.natCast_lt_top]
      rw [h1, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    | coe k =>
      rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range k)]
      · calc (k : ℝ≥0∞) = ∑ _s ∈ Finset.range k, (1 : ℝ≥0∞) := by simp
          _ = ∑ s ∈ Finset.range k,
                ({x : ℕ∞ | (s : ℕ∞) < x}).indicator (1 : ℕ∞ → ℝ≥0∞) (k : ℕ∞) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hlt : (s : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr (Finset.mem_range.mp hs)
            simp [hlt]
      · intro s hs
        have hge : ¬(s : ℕ∞) < (k : ℕ∞) := by
          rw [Nat.cast_lt, not_lt]
          exact not_lt.mp (Finset.mem_range.not.mp hs)
        simp [hge]
  exact h a

/-- The mean hitting time of a measurable set is the sum of its strict upper-tail probabilities. -/
private theorem meanHittingTime_eq_tsum_lt {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) {A : Set S} (hA : MeasurableSet A) :
    κ.meanHittingTime ν A =
      ∑' s : ℕ, markovChainLaw ν κ {ω | (s : WithTop ℕ) < Function.hittingAfter ω A 0} := by
  rw [Kernel.meanHittingTime_def]
  have hcongr (ω : ℕ → S) : ENat.toENNReal (Function.hittingAfter ω A 0) =
      ∑' s : ℕ, ({ω' : ℕ → S | (s : WithTop ℕ) < Function.hittingAfter ω' A 0}).indicator 1 ω := by
    rw [enat_toENNReal_eq_tsum]
    refine tsum_congr fun s => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hcongr]
  rw [lintegral_tsum fun s =>
    (measurable_one.indicator (measurableSet_lt_hittingAfter hA s)).aemeasurable]
  exact tsum_congr fun s => lintegral_indicator_one (measurableSet_lt_hittingAfter hA s)

/-! ### Lower tail bounds for elitist bit-flip mutation -/

/-- For every `p ∈ [0, 1]` and `t : ℕ`, `1 - (1 - p) ^ t` lies in `[0, 1]`. -/
private theorem one_sub_one_sub_pow_mem_Icc (p : unitInterval) (t : ℕ) :
    1 - (1 - (p : ℝ)) ^ t ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ (1 - (p : ℝ)) ^ t := pow_nonneg (sub_nonneg.mpr p.prop.right) t
  have h1 : (1 - (p : ℝ)) ^ t ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr p.prop.right) (sub_le_self 1 p.prop.left)
  exact ⟨sub_nonneg.mpr h1, sub_le_self 1 h0⟩

/-- **Per-start lower tail bound.** For any objective `f`, any starting string `x`, any target
`xstar`, standard bit mutation at any rate `p`, and any time `t : ℕ`, the probability of hitting
`xstar` by time `t` is at most `(1 - (1 - p) ^ t) ^ hammingDist x xstar`. -/
theorem hittingTime_le_prob_dirac_le {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (x xstar : Fin n → Bool) (p : unitInterval) (t : ℕ) :
    markovChainLaw (Measure.dirac x) (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {xstar} 0 ≤ t} ≤
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t) ^ hammingDist x xstar) := by
  induction t generalizing x with
  | zero =>
    rcases eq_or_ne x xstar with rfl | hne
    · simp [prob_le_one]
    · rw [markovChainLaw_dirac_hittingAfter_le_zero_of_notMem .of_discrete hne]
      exact zero_le
  | succ t ih =>
    rcases eq_or_ne x xstar with rfl | hne
    · simp [prob_le_one]
    · set a : ℝ := 1 - (1 - (p : ℝ)) ^ t
      have ha : a ∈ Set.Icc (0 : ℝ) 1 := one_sub_one_sub_pow_mem_Icc p t
      have hrec : (p : ℝ) + (1 - (p : ℝ)) * a = 1 - (1 - (p : ℝ)) ^ (t + 1) := by
        dsimp only [a]
        ring
      rw [markovChainLaw_dirac_hittingAfter_le_succ_of_notMem .of_discrete hne t]
      calc ∫⁻ y, markovChainLaw (Measure.dirac y) (elitistKernel f (bitFlipMask n p))
              {ω | Function.hittingAfter ω {xstar} 0 ≤ t}
            ∂elitistKernel f (bitFlipMask n p) x
          ≤ ∫⁻ y, ENNReal.ofReal (a ^ hammingDist y xstar)
            ∂elitistKernel f (bitFlipMask n p) x := lintegral_mono fun y => ih y
        _ = ENNReal.ofReal (∫ y, a ^ hammingDist y xstar
            ∂elitistKernel f (bitFlipMask n p) x) :=
            (ofReal_integral_eq_lintegral_ofReal .of_finite
              (ae_of_all _ fun _ => pow_nonneg ha.left _)).symm
        _ ≤ ENNReal.ofReal (((p : ℝ) + (1 - (p : ℝ)) * a) ^ hammingDist x xstar) :=
            ENNReal.ofReal_le_ofReal (integral_pow_hammingDist_elitistKernel_le f x xstar p ha)
        _ = ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ (t + 1)) ^ hammingDist x xstar) := by
            rw [hrec]

/-- **Mixture lower tail bound.** From any initial measure `ν`, the probability that the elitist
chain with standard bit mutation at rate `p` hits `xstar` by time `t` is at most the `ν`-integral
of `(1 - (1 - p) ^ t) ^ hammingDist x xstar`. -/
theorem hittingTime_le_prob_measure_le {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (ν : Measure (Fin n → Bool)) (xstar : Fin n → Bool)
    (p : unitInterval) (t : ℕ) :
    markovChainLaw ν (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {xstar} 0 ≤ t} ≤
      ∫⁻ x, ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t) ^ hammingDist x xstar) ∂ν := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_hittingAfter_le .of_discrete t) (Kernel.aemeasurable _)]
  refine lintegral_mono fun x => ?_
  rw [Kernel.markovChainKernel_apply]
  exact hittingTime_le_prob_dirac_le f x xstar p t

/-- The average of `a ^ hammingDist x xstar` over a uniform bit string `x : Fin n → Bool` is
`((1 + a) / 2) ^ n`. -/
private theorem lintegral_uniformOn_pow_hammingDist (xstar : Fin n → Bool) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (a ^ hammingDist x xstar)
        ∂uniformOn (Set.univ : Set (Fin n → Bool)) =
      ENNReal.ofReal (((1 + a) / 2) ^ n) := by
  rw [lintegral_fintype]
  simp_rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  rw [← ENNReal.sum_div, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg ha _),
    sum_pow_hammingDist_eq xstar a, Fintype.card_bool, Fintype.card_fin,
    show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, one_mul, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity), div_pow]

/-- **Lower tail bound from a uniform start.** For any objective `f`, any target string `xstar`,
standard bit mutation at any rate `p`, and any time `t : ℕ`, the probability of reaching `xstar`
by time `t` from a uniform start is at most `(1 - (1 - p) ^ t / 2) ^ n`. -/
theorem hittingTime_le_prob_le {β : Type*} [LE β] [DecidableLE β] (f : (Fin n → Bool) → β)
    (xstar : Fin n → Bool) (p : unitInterval) (t : ℕ) :
    markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
        (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {xstar} 0 ≤ t} ≤
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ n) := by
  have ha := one_sub_one_sub_pow_mem_Icc p t
  refine (hittingTime_le_prob_measure_le f (uniformOn Set.univ) xstar p t).trans_eq ?_
  rw [lintegral_uniformOn_pow_hammingDist xstar ha.left]
  congr 2
  ring

/-- **Union lower tail bound for a finite target set.** From a uniform start, the probability of
reaching a finite set `A` of targets by time `t` is at most
`#A * (1 - (1 - p) ^ t / 2) ^ n`. -/
theorem hittingTime_le_prob_finset_le {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (A : Finset (Fin n → Bool)) (p : unitInterval) (t : ℕ) :
    markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
        (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω (A : Set (Fin n → Bool)) 0 ≤ t} ≤
      (#A : ℝ≥0∞) * ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ n) := by
  have hsub : {ω : ℕ → Fin n → Bool | Function.hittingAfter ω (A : Set (Fin n → Bool)) 0 ≤ t} ⊆
      ⋃ z ∈ A, {ω | Function.hittingAfter ω {z} 0 ≤ t} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Nat.cast_withTop, Function.hittingAfter_le_iff] at hω
    obtain ⟨k, ⟨hk0, hkt⟩, hkA⟩ := hω
    refine Set.mem_iUnion₂.mpr ⟨ω k, hkA, ?_⟩
    rw [Set.mem_ofPred_eq, Nat.cast_withTop]
    exact (Function.hittingAfter_le_of_mem hk0 rfl).trans (WithTop.coe_le_coe.mpr hkt)
  calc markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
          (elitistKernel f (bitFlipMask n p))
          {ω | Function.hittingAfter ω (A : Set (Fin n → Bool)) 0 ≤ t}
      ≤ ∑ z ∈ A, markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
          (elitistKernel f (bitFlipMask n p))
          {ω | Function.hittingAfter ω {z} 0 ≤ t} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _z ∈ A, ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ n) :=
        Finset.sum_le_sum fun z _ => hittingTime_le_prob_le f z p t
    _ = (#A : ℝ≥0∞) * ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Complementary upper-tail lower bound.** From a uniform start, the probability that the elitist
chain with standard bit mutation at rate `p` has not reached `xstar` by time `t` is at least
`1 - (1 - (1 - p) ^ t / 2) ^ n`. -/
theorem le_hittingTime_gt_prob {β : Type*} [LE β] [DecidableLE β] (f : (Fin n → Bool) → β)
    (xstar : Fin n → Bool) (p : unitInterval) (t : ℕ) :
    ENNReal.ofReal (1 - (1 - (1 - (p : ℝ)) ^ t / 2) ^ n) ≤
      markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
        (elitistKernel f (bitFlipMask n p))
        {ω | (t : WithTop ℕ) < Function.hittingAfter ω {xstar} 0} := by
  have hcompl : {ω : ℕ → Fin n → Bool | (t : WithTop ℕ) < Function.hittingAfter ω {xstar} 0} =
      {ω | Function.hittingAfter ω {xstar} 0 ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hnonneg : 0 ≤ (1 - (1 - (p : ℝ)) ^ t / 2) ^ n := by
    have hle : (1 - (p : ℝ)) ^ t ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr p.prop.right) (sub_le_self 1 p.prop.left)
    exact pow_nonneg (by linarith) n
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_hittingAfter_le .of_discrete t),
    ENNReal.ofReal_sub 1 hnonneg, ENNReal.ofReal_one]
  exact tsub_le_tsub_left (hittingTime_le_prob_le f xstar p t) 1

/-! ### Expectation lower bounds -/

/-- **Tail-series lower bound on the mean hitting time.** For any objective `f`, any target
`xstar`, and standard bit mutation at any rate `p`, the mean hitting time from a uniform start is
at least `∑' t, (1 - (1 - (1 - p) ^ t / 2) ^ n)`. -/
theorem meanHittingTime_ge_tsum_of_bitFlip {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (xstar : Fin n → Bool) (p : unitInterval) :
    ∑' t : ℕ, ENNReal.ofReal (1 - (1 - (1 - (p : ℝ)) ^ t / 2) ^ n) ≤
      Kernel.meanHittingTime (elitistKernel f (bitFlipMask n p))
        (uniformOn (Set.univ : Set (Fin n → Bool))) {xstar} := by
  rw [meanHittingTime_eq_tsum_lt _ _ .of_discrete]
  exact tsum_le_tsum (fun t => le_hittingTime_gt_prob f xstar p t)

/-- **Single-horizon lower bound on the mean hitting time.** For any objective `f`, any target
`xstar`, standard bit mutation at any rate `p`, and any time `t : ℕ`, the mean hitting time from
a uniform start is at least `(t + 1) * (1 - (1 - (1 - p) ^ t / 2) ^ n)`. -/
theorem meanHittingTime_ge_mul_of_bitFlip {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (xstar : Fin n → Bool) (p : unitInterval) (t : ℕ) :
    ENNReal.ofReal (((t + 1 : ℕ) : ℝ) * (1 - (1 - (1 - (p : ℝ)) ^ t / 2) ^ n)) ≤
      Kernel.meanHittingTime (elitistKernel f (bitFlipMask n p))
        (uniformOn (Set.univ : Set (Fin n → Bool))) {xstar} := by
  set P := markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
    (elitistKernel f (bitFlipMask n p))
  have hsub : {ω : ℕ → Fin n → Bool | (t : WithTop ℕ) < Function.hittingAfter ω {xstar} 0} ⊆
      {ω | ((t + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (Function.hittingAfter ω {xstar} 0)} := by
    intro ω hω
    have hstep : ∀ a : ℕ∞, (t : ℕ∞) < a → ((t + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal a := by
      intro a ha
      induction a with
      | top => simp [ENat.toENNReal_top]
      | coe k =>
        rw [Nat.cast_lt] at ha
        rw [ENat.toENNReal_coe]
        exact_mod_cast ha
    exact hstep (Function.hittingAfter ω {xstar} 0) hω
  have hmeas : AEMeasurable
      (fun ω : ℕ → Fin n → Bool => ENat.toENNReal (Function.hittingAfter ω {xstar} 0)) P :=
    ((measurable_of_countable fun s : WithTop ℕ => ENat.toENNReal s).comp
      (measurable_hittingAfter_coord .of_discrete 0)).aemeasurable
  rw [Kernel.meanHittingTime_def, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ((t + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - (1 - (1 - (p : ℝ)) ^ t / 2) ^ n)
      ≤ ((t + 1 : ℕ) : ℝ≥0∞) *
          P {ω | (t : WithTop ℕ) < Function.hittingAfter ω {xstar} 0} :=
        mul_le_mul_right (le_hittingTime_gt_prob f xstar p t) _
    _ ≤ ((t + 1 : ℕ) : ℝ≥0∞) *
          P {ω | ((t + 1 : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (Function.hittingAfter ω {xstar} 0)} :=
        mul_le_mul_right (measure_mono hsub) _
    _ ≤ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω {xstar} 0) ∂P :=
        mul_meas_ge_le_lintegral₀ hmeas _

/-- Elementary exponential bound: for `n ≥ 2`, `0 < p < 1`, and `m ≤ ((1 - p) / p) * log (n / 2)`,
we have `2 / n ≤ (1 - p) ^ m`. -/
private theorem two_div_le_one_sub_pow_of_le (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : (m : ℝ) ≤ (1 - p) / p * Real.log ((n : ℝ) / 2)) :
    2 / (n : ℝ) ≤ (1 - p) ^ m := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hinv : (1 - p)⁻¹ = 1 + p / (1 - p) := by
    field_simp [hq.ne']
    ring
  have hlog_le : -Real.log (1 - p) ≤ p / (1 - p) := by
    rw [← Real.log_inv, hinv]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p / (1 - p))]
  have hmul : (m : ℝ) * (-Real.log (1 - p)) ≤ Real.log ((n : ℝ) / 2) := by
    calc (m : ℝ) * (-Real.log (1 - p))
        ≤ (m : ℝ) * (p / (1 - p)) := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg m)
      _ ≤ ((1 - p) / p * Real.log ((n : ℝ) / 2)) * (p / (1 - p)) :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = Real.log ((n : ℝ) / 2) := by
          field_simp [hp0.ne', hq.ne']
  have hexp := Real.exp_le_exp.mpr
    (show -Real.log ((n : ℝ) / 2) ≤ (m : ℝ) * Real.log (1 - p) by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity : 0 < (n : ℝ) / 2), inv_div,
    Real.exp_natCast_mul, Real.exp_log hq] at hexp
  exact hexp

/-- For `n ≥ 2`, `0 < p < 1`, and `m ≤ ((1 - p) / p) * log (n / 2)`, the lower tail bound at time
`m` is at most `exp (-1)`. -/
private theorem one_sub_half_pow_le_exp_neg_one (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (hm : (m : ℝ) ≤ (1 - p) / p * Real.log ((n : ℝ) / 2)) :
    (1 - (1 - p) ^ m / 2) ^ n ≤ Real.exp (-1) := by
  have h2n := two_div_le_one_sub_pow_of_le hn hp0 hp1 hm
  have hpow_le : (1 - p) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1.le) (by linarith)
  have hbase_nonneg : 0 ≤ 1 - (1 - p) ^ m / 2 := by linarith
  have hdiv : 2 / (n : ℝ) / 2 = 1 / (n : ℝ) := by ring
  have hbase_le : 1 - (1 - p) ^ m / 2 ≤ 1 - 1 / (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have h1n_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega)) hn0.le
  calc (1 - (1 - p) ^ m / 2) ^ n
      ≤ (1 - 1 / (n : ℝ)) ^ n := pow_le_pow_left₀ hbase_nonneg hbase_le n
    _ ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n := by
        refine pow_le_pow_left₀ h1n_nonneg ?_ n
        linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]
    _ = Real.exp (-1) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp [hn0.ne']

/-- **Rate-general expectation lower bound.** For every objective `f`, every target `xstar`, and
standard bit mutation at any rate `p ∈ [0, 1]`, the mean hitting time from a uniform start is at
least `(1 - exp (-1)) * ((1 - p) / p) * log (n / 2)`. -/
theorem meanHittingTime_ge_of_bitFlip_rate {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (xstar : Fin n → Bool) (p : unitInterval) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * ((1 - (p : ℝ)) / (p : ℝ)) * Real.log (n / 2)) ≤
      Kernel.meanHittingTime (elitistKernel f (bitFlipMask n p))
        (uniformOn (Set.univ : Set (Fin n → Bool))) {xstar} := by
  have hexp1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  rcases lt_or_ge n 2 with hn | hn
  · have hnonpos : (1 - Real.exp (-1)) * ((1 - (p : ℝ)) / (p : ℝ)) * Real.log (n / 2) ≤ 0 := by
      have hlog : Real.log ((n : ℝ) / 2) ≤ 0 := by
        interval_cases n
        · simp
        · exact Real.log_nonpos (by norm_num) (by norm_num)
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hexp1 (div_nonneg (sub_nonneg.mpr p.prop.right) p.prop.left)) hlog
    rw [ENNReal.ofReal_eq_zero.mpr hnonpos]
    exact zero_le
  rcases p.prop.left.eq_or_lt with hp0 | hp0
  · rw [← hp0]
    simp
  rcases p.prop.right.eq_or_lt with hp1 | hp1
  · rw [hp1]
    simp
  set L : ℝ := (1 - (p : ℝ)) / (p : ℝ) * Real.log ((n : ℝ) / 2)
  have hlog : 0 ≤ Real.log ((n : ℝ) / 2) :=
    Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact_mod_cast hn)
  have hL : 0 ≤ L := mul_nonneg (div_nonneg (sub_nonneg.mpr hp1.le) hp0.le) hlog
  set m : ℕ := ⌊L⌋₊
  have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL
  have hL_lt : L < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one L
  have htail := one_sub_half_pow_le_exp_neg_one hn hp0 hp1 hm_le
  refine le_trans ?_ (meanHittingTime_ge_mul_of_bitFlip f xstar p m)
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - Real.exp (-1)) * ((1 - (p : ℝ)) / (p : ℝ)) * Real.log ((n : ℝ) / 2)
      = L * (1 - Real.exp (-1)) := by dsimp only [L]; ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * (1 - Real.exp (-1)) := mul_le_mul_of_nonneg_right hL_lt.le hexp1
    _ ≤ ((m + 1 : ℕ) : ℝ) * (1 - (1 - (1 - (p : ℝ)) ^ m / 2) ^ n) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left htail 1) (Nat.cast_nonneg _)

/-- At mutation rate `0` and length `n ≥ 1`, the mean hitting time of any target from a uniform
start is infinite, because every non-target state is absorbing. -/
private theorem meanHittingTime_uniformOn_bitFlip_zero_eq_top {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (xstar : Fin n → Bool) (hn : 1 ≤ n) :
    Kernel.meanHittingTime (elitistKernel f (bitFlipMask n 0))
        (uniformOn (Set.univ : Set (Fin n → Bool))) {xstar} = ⊤ := by
  let x : Fin n → Bool := fun i => !(xstar i)
  have hne : x ≠ xstar := fun h => by
    have h0 := congrFun h ⟨0, hn⟩
    simp [x] at h0
  have habs : elitistKernel f (bitFlipMask n 0) x = Measure.dirac x := by
    rw [bitFlipMask_zero, elitistKernel_dirac_apply]
    congr 1
    ext i
    exact elitistStep_apply_of_eq_false f x rfl
  have htop : Kernel.meanHittingTime (elitistKernel f (bitFlipMask n 0))
      (Measure.dirac x) {xstar} = ⊤ :=
    Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac .of_discrete hne habs
  rw [eq_top_iff, Kernel.meanHittingTime_eq_sum]
  have hpos : (uniformOn (Set.univ : Set (Fin n → Bool))) {x} ≠ 0 := by
    rw [uniformOn_univ]
    simp [Fintype.card_fin, Fintype.card_bool]
  calc (⊤ : ℝ≥0∞) = (uniformOn (Set.univ : Set (Fin n → Bool))) {x} * ⊤ :=
        (ENNReal.mul_top hpos).symm
    _ = (uniformOn (Set.univ : Set (Fin n → Bool))) {x} *
          Kernel.meanHittingTime (elitistKernel f (bitFlipMask n 0)) (Measure.dirac x) {xstar} := by
        rw [htop]
    _ ≤ ∑ y : Fin n → Bool, (uniformOn (Set.univ : Set (Fin n → Bool))) {y} *
          Kernel.meanHittingTime (elitistKernel f (bitFlipMask n 0)) (Measure.dirac y) {xstar} :=
        Finset.single_le_sum
          (f := fun y => (uniformOn (Set.univ : Set (Fin n → Bool))) {y} *
            Kernel.meanHittingTime (elitistKernel f (bitFlipMask n 0)) (Measure.dirac y) {xstar})
          (fun _ _ => zero_le) (Finset.mem_univ x)

/-- **Coupon-collector lower bound on the mean hitting time.** For every objective `f`, every
target string `xstar`, and standard bit mutation at any rate `p ≤ 1 / n` (in particular, the
standard `(1+1)` EA rate `1 / n`), the mean time to reach `xstar` from a uniform start is at least
`(1 - exp (-1)) * (n - 1) * log (n / 2)`. -/
theorem meanHittingTime_ge_of_bitFlip {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (xstar : Fin n → Bool) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1 / n) :
    ENNReal.ofReal ((1 - Real.exp (-1)) * ((n : ℝ) - 1) * Real.log (n / 2)) ≤
      Kernel.meanHittingTime (elitistKernel f (bitFlipMask n p))
        (uniformOn (Set.univ : Set (Fin n → Bool))) {xstar} := by
  rcases le_or_gt n 2 with hn | hn
  · have hzero : (1 - Real.exp (-1)) * ((n : ℝ) - 1) * Real.log ((n : ℝ) / 2) = 0 := by
      interval_cases n <;> simp
    rw [hzero, ENNReal.ofReal_zero]
    exact zero_le
  rcases p.prop.left.eq_or_lt with hp0 | hp0
  · have hpz : p = 0 := Subtype.ext hp0.symm
    rw [hpz, meanHittingTime_uniformOn_bitFlip_zero_eq_top f xstar (by omega)]
    exact le_top
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (meanHittingTime_ge_of_bitFlip_rate f xstar p)
  have hexp1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : 0 ≤ Real.log ((n : ℝ) / 2) :=
    Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact_mod_cast (show 2 ≤ n by omega))
  have hrate : (n : ℝ) - 1 ≤ (1 - (p : ℝ)) / (p : ℝ) := by
    have hn_le : (n : ℝ) ≤ (p : ℝ)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hp0]
      simpa [one_div] using hp
    have hdiv : (1 - (p : ℝ)) / (p : ℝ) = (p : ℝ)⁻¹ - 1 := by
      field_simp [hp0.ne']
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate hexp1) hlog

/-! ### Examples and sharpness -/

/-- Started at `xstar`, any Markov chain hits `{xstar}` by any time `t` with probability `1`. -/
private theorem markovChainLaw_dirac_hittingAfter_self {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (x : S) (t : ℕ) :
    markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω {x} 0 ≤ t} = 1 := by
  refine le_antisymm prob_le_one ?_
  have hsub : (fun ω : ℕ → S => ω 0) ⁻¹' {x} ⊆ {ω | Function.hittingAfter ω {x} 0 ≤ t} :=
    fun ω hω => (Function.hittingAfter_le_of_mem le_rfl hω).trans zero_le
  calc (1 : ℝ≥0∞) = Measure.dirac x {x} := by simp
    _ = markovChainLaw (Measure.dirac x) κ ((fun ω => ω 0) ⁻¹' {x}) := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
          markovChainLaw_map_eval_zero]
    _ ≤ markovChainLaw (Measure.dirac x) κ {ω | Function.hittingAfter ω {x} 0 ≤ t} :=
        measure_mono hsub

/-- For a 1-bit constant objective at rate `1 / 2`, one step from `false` puts mass `1 / 2` on
each of the two 1-bit strings. -/
private theorem elitistKernel_oneBit_const_half_apply :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let κ := elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p)
    κ (fun _ => false) {fun _ => false} = ENNReal.ofReal (1 / 2) ∧
      κ (fun _ => false) {fun _ => true} = ENNReal.ofReal (1 / 2) := by
  intro p κ
  set f : (Fin 1 → Bool) → ℕ := fun _ => 0
  set x0 : Fin 1 → Bool := fun _ => false
  set x1 : Fin 1 → Bool := fun _ => true
  have hκ_eq : κ x0 = bitFlipMask 1 p := by
    have hstep : elitistStep f x0 = id := funext fun m => by
      rw [elitistStep_of_le (le_rfl : f x0 ≤ f (x0 ∆ m))]
      ext i
      simp [x0, Bool.symmDiff_eq_xor]
    rw [elitistKernel_apply, hstep, Measure.map_id]
  constructor
  · rw [hκ_eq, bitFlipMask_apply_singleton,
      show #{i : Fin 1 | x0 i = true} = 0 by decide,
      show #{i : Fin 1 | x0 i = false} = 1 by decide,
      pow_zero, one_mul, pow_one, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, p]
    norm_num
  · rw [hκ_eq, bitFlipMask_apply_singleton,
      show #{i : Fin 1 | x1 i = true} = 1 by decide,
      show #{i : Fin 1 | x1 i = false} = 0 by decide,
      pow_zero, mul_one, pow_one, ← ENNReal.ofReal_coe_nnreal]
    rfl

/-- For a 1-bit constant objective at rate `1 / 2`, starting from `false` reaches `true` by time
`t` with exact probability `1 - (1 / 2) ^ t`. -/
private theorem prob_oneBit_const_half (t : ℕ) :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    markovChainLaw (Measure.dirac (fun _ : Fin 1 => false))
        (elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p))
        {ω | Function.hittingAfter ω {fun _ => true} 0 ≤ t} =
      ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ t) := by
  intro p
  set κ := elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p)
  set x0 : Fin 1 → Bool := fun _ => false
  set x1 : Fin 1 → Bool := fun _ => true
  have hne : x0 ≠ x1 := by decide
  obtain ⟨hκ0, hκ1⟩ := elitistKernel_oneBit_const_half_apply
  induction t with
  | zero =>
    rw [markovChainLaw_dirac_hittingAfter_le_zero_of_notMem .of_discrete hne]
    simp
  | succ t ih =>
    have h12 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [markovChainLaw_dirac_hittingAfter_le_succ_of_notMem .of_discrete hne t,
      lintegral_fintype,
      show (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} by decide,
      Finset.sum_pair hne, hκ0, hκ1, ih, markovChainLaw_dirac_hittingAfter_self κ x1 t,
      one_mul, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
    congr 1
    ring

/-- For a 1-bit constant objective at rate `1 / 2` from a uniform start, the hitting probability
by time `t` attains the lower tail bound `(1 - (1 - 1 / 2) ^ t / 2) ^ 1` with equality. -/
private theorem prob_oneBit_const_half_uniform (t : ℕ) :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    markovChainLaw (uniformOn (Set.univ : Set (Fin 1 → Bool)))
        (elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p))
        {ω | Function.hittingAfter ω {fun _ => true} 0 ≤ t} =
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ 1) := by
  intro p
  set x0 : Fin 1 → Bool := fun _ => false
  set x1 : Fin 1 → Bool := fun _ => true
  have hne : x0 ≠ x1 := by decide
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (measurableSet_hittingAfter_le .of_discrete t) (Kernel.aemeasurable _),
    lintegral_fintype, show (Finset.univ : Finset (Fin 1 → Bool)) = {x0, x1} by decide,
    Finset.sum_pair hne]
  simp only [Kernel.markovChainKernel_apply, uniformOn_univ, Measure.count_singleton,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
  rw [prob_oneBit_const_half t, markovChainLaw_dirac_hittingAfter_self, one_mul]
  have h12 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
  congr 1
  dsimp only [p]
  ring

/-- Exactness of `TauCeti.hittingTime_le_prob_le` at `t = 0`: both sides equal `2 ^ (-n)` for
every objective, target, and mutation rate. -/
example {β : Type*} [LE β] [DecidableLE β] (f : (Fin n → Bool) → β) (xstar : Fin n → Bool)
    (p : unitInterval) :
    markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
        (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {xstar} 0 ≤ (0 : ℕ)} =
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ 0 / 2) ^ n) := by
  rw [hittingAfter_le_zero_eq, ← Measure.map_apply (measurable_pi_apply 0) .of_discrete,
    markovChainLaw_map_eval_zero, uniformOn_univ]
  simp only [Measure.count_singleton, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, pow_zero, one_div]
  rw [show (1 - (2 : ℝ)⁻¹) ^ n = ((2 : ℝ) ^ n)⁻¹ by
      rw [show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, inv_pow],
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat]

/-- Exactness of `TauCeti.hittingTime_le_prob_le` for all `t : ℕ`: at `n = 1`, `p = 1 / 2`, and a
constant objective, the probability of hitting `true` by time `t` equals
`(1 - (1 - 1 / 2) ^ t / 2) ^ 1 = 1 - 2 ^ (-(t + 1))`. -/
example (t : ℕ) :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    markovChainLaw (uniformOn (Set.univ : Set (Fin 1 → Bool)))
        (elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p))
        {ω | Function.hittingAfter ω {fun _ => true} 0 ≤ t} =
      ENNReal.ofReal ((1 - (1 - (p : ℝ)) ^ t / 2) ^ 1) :=
  prob_oneBit_const_half_uniform t

/-- Exactness of `TauCeti.meanHittingTime_ge_tsum_of_bitFlip`: at `n = 1`, `p = 1 / 2`, and a
constant objective from a uniform start, the tail-series lower bound equals the exact mean hitting
time `1`. -/
example :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∑' t : ℕ, ENNReal.ofReal (1 - (1 - (1 - (p : ℝ)) ^ t / 2) ^ 1) =
      Kernel.meanHittingTime (elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 p))
        (uniformOn (Set.univ : Set (Fin 1 → Bool))) {fun _ => true} := by
  intro p
  rw [meanHittingTime_eq_tsum_lt _ _ .of_discrete]
  refine tsum_congr fun t => ?_
  have hcompl : {ω : ℕ → Fin 1 → Bool | (t : WithTop ℕ) < Function.hittingAfter ω {fun _ => true} 0}
      = {ω | Function.hittingAfter ω {fun _ => true} 0 ≤ t}ᶜ := by
    ext ω
    simp [not_le]
  have hnonneg : 0 ≤ (1 - (1 - (p : ℝ)) ^ t / 2) ^ 1 := by
    dsimp only [p]
    have hle : (1 - (1 / 2 : ℝ)) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [pow_one]
    linarith
  rw [hcompl, prob_compl_eq_one_sub (measurableSet_hittingAfter_le .of_discrete t),
    prob_oneBit_const_half_uniform t, ENNReal.ofReal_sub 1 hnonneg, ENNReal.ofReal_one]

/-- Sharpness of the uniform start in `TauCeti.hittingTime_le_prob_le`: started at the target
itself (`Measure.dirac xstar`) with `n = 1`, `p = 0`, `t = 0`, the hitting probability is `1`,
strictly exceeding `(1 - (1 - 0) ^ 0 / 2) ^ 1 = 1 / 2`. -/
example :
    ¬markovChainLaw (Measure.dirac (fun _ : Fin 1 => true))
        (elitistKernel (fun _ : Fin 1 → Bool => (0 : ℕ)) (bitFlipMask 1 0))
        {ω | Function.hittingAfter ω {fun _ => true} 0 ≤ (0 : ℕ)} ≤
      ENNReal.ofReal ((1 - (1 - ((0 : unitInterval) : ℝ)) ^ 0 / 2) ^ 1) := by
  rw [markovChainLaw_dirac_hittingAfter_self]
  have hlt : ENNReal.ofReal ((1 - (1 - ((0 : unitInterval) : ℝ)) ^ 0 / 2) ^ 1) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact hlt.not_ge

/-- Sharpness of the uniform start in `TauCeti.meanHittingTime_ge_of_bitFlip` (and
`TauCeti.meanHittingTime_ge_of_bitFlip_rate`): started at `xstar` with `n = 3` and rate `1 / 3`,
the mean hitting time is `0`, strictly below `(1 - exp (-1)) * (3 - 1) * log (3 / 2)`. -/
example :
    let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    ¬ENNReal.ofReal ((1 - Real.exp (-1)) * ((3 : ℝ) - 1) * Real.log ((3 : ℝ) / 2)) ≤
      Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 3 p))
        (Measure.dirac fun _ => true) {fun _ => true} := by
  intro p
  rw [Kernel.meanHittingTime_dirac_of_mem .of_discrete rfl]
  have hpos : 0 < (1 - Real.exp (-1)) * ((3 : ℝ) - 1) * Real.log ((3 : ℝ) / 2) :=
    mul_pos (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) (by norm_num))
      (Real.log_pos (by norm_num))
  exact (ENNReal.ofReal_pos.mpr hpos).not_ge

/-- The exponential tail form `exp (-n ^ ε)` at time `(1 - ε) * (n - 1) * log (n / 2)` fails at
`ε = 1` (time `0`): for every `n ≥ 1`, `P(T ≤ 0) = 2 ^ (-n) > exp (-n)`. -/
example {β : Type*} [LE β] [DecidableLE β] (f : (Fin n → Bool) → β) (xstar : Fin n → Bool)
    (p : unitInterval) (hn : 1 ≤ n) :
    ENNReal.ofReal (Real.exp (-(n : ℝ))) <
      markovChainLaw (uniformOn (Set.univ : Set (Fin n → Bool)))
        (elitistKernel f (bitFlipMask n p))
        {ω | Function.hittingAfter ω {xstar} 0 ≤ (0 : ℕ)} := by
  rw [hittingAfter_le_zero_eq, ← Measure.map_apply (measurable_pi_apply 0) .of_discrete,
    markovChainLaw_map_eval_zero, uniformOn_univ]
  simp only [Measure.count_singleton, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, one_div]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp_eq : Real.exp (-(n : ℝ)) = (Real.exp (-1)) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [← inv_pow, hexp_eq]
  exact pow_lt_pow_left₀ (by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) h2e) (Real.exp_nonneg _) (by omega)

/-- Necessity of `p ≤ 1 / n` for the coupon-collector threshold `exp (-1)` at horizon
`(n - 1) * log (n / 2)`: at `n = 4` and `p = 1 / 2 > 1 / 4`, at integer time `t = 2` (which
satisfies `2 ≤ 3 * log 2`), the unflipped-bit tail bound `(1 - (1 - 1 / 2) ^ 2 / 2) ^ 4` equals
`(7 / 8) ^ 4` and strictly exceeds `exp (-1)`. -/
example : Real.exp (-1) < (1 - (1 - (1 / 2 : ℝ)) ^ 2 / 2) ^ 4 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2e
  linarith [show (1 / 2 : ℝ) < (1 - (1 - (1 / 2 : ℝ)) ^ 2 / 2) ^ 4 by norm_num]

end TauCeti
