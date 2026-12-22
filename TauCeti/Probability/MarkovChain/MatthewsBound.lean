/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CoverTime
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.NumberTheory.Harmonic.FinsetRecursion
import TauCeti.Probability.MarkovChain.StrongMarkov.Lintegral

/-!
# Matthews' bounds on the mean cover time

For a Markov chain, write `t_hit = ⨆ a, ⨆ b, E_a τ_b` for the largest mean hitting time,
`t_min^A` for the least `E_a τ_b` over distinct states `a`, `b` of a finite set `A`, and
`H_k = 1 + 1/2 + ... + 1/k`. Matthews' upper bound says that for every initial probability law
and every finite set `B` of states, the mean cover time of `B` satisfies `E τ_cov^B ≤ t_hit * H_#B`.
On a finite state space with `n` states, from every starting state `x`, the state `x` is visited at
time `0`, and this gives `E_x τ_cov ≤ t_hit * H_(n - 1)`. Matthews' lower bound says that for every
initial probability law and every finite set `A`, `t_min^A * H_(#A - 1) ≤ E τ_cov^A`.

The proofs here use no random ordering of the states. For a finite set `B` of states and `y ∈ B`,
let `T = τ_cov^(B \ {y})`. Along each path, `τ_cov^B = T + 1{T < τ_y} * τ_y ∘ θ_T`, and the
strong Markov property at `T` gives the last-visit decomposition
`E τ_cov^B = E τ_cov^(B \ {y}) + E[1{T < τ_y} * E_(X_T) τ_y]`. The events
`{τ_cov^(B \ {y}) < τ_y}`, `y ∈ B`, are pairwise disjoint: on each path only the state of `B` that
is visited last can occur.

* For the upper bound, `E_(X_T) τ_y ≤ t_hit`, and a sum over `y ∈ B` gives
  `#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`. An induction on `#B`
  (`TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase`) gives `E τ_cov^B ≤ t_hit * H_#B`.
* For the lower bound, start the chain at `x ∈ A` and let `B ⊆ A \ {x}`. On the event
  `{T < τ_y}`, the state `X_T` is a state of `A` other than `y`: it is the state of `B \ {y}`
  visited last, or `x` when `B = {y}`. So `t_min^A ≤ E_(X_T) τ_y` there. If `B` is covered almost
  surely, the events `{τ_cov^(B \ {y}) < τ_y}`, `y ∈ B`, have total probability one, since the
  chain does not start in `B`. This gives
  `∑ y ∈ B, E_x τ_cov^(B \ {y}) + t_min^A ≤ #B * E_x τ_cov^B`, and an induction on `#B`
  (`TauCeti.mul_harmonic_card_le_of_sum_erase_le_card_mul`) gives
  `t_min^A * H_(#A - 1) ≤ E_x τ_cov^(A \ {x}) = E_x τ_cov^A`. For a general initial law, the
  strong Markov property at the entrance time of `A` reduces to a start in `A`.

No irreducibility is needed: if some state does not reach some other state, then
`t_hit = ⊤`, and the upper bound is trivial for `n ≥ 2`; if `A` is not covered almost surely,
then the mean cover time of `A` is `⊤`.

## Main statements

* `ProbabilityTheory.Kernel.meanCoverTime_le_mul_harmonic`: for every initial probability law
  and every finite set `B`, `E τ_cov^B ≤ t_hit * H_#B`.
* `ProbabilityTheory.Kernel.meanCoverTime_dirac_univ_le_mul_harmonic`: its corollary
  `E_x τ_cov ≤ t_hit * H_(n - 1)` from a fixed state `x` on `n` states.
* `ProbabilityTheory.Kernel.mul_harmonic_le_meanCoverTime`: for every initial probability law
  and every finite set `A`, `t_min^A * H_(#A - 1) ≤ E τ_cov^A`.
* `ProbabilityTheory.Kernel.meanCoverTime_eq_meanCoverTime_erase_add`: the last-visit
  decomposition.
* `ProbabilityTheory.Kernel.card_mul_meanCoverTime_le` and
  `ProbabilityTheory.Kernel.sum_meanCoverTime_erase_add_le_card_mul`: the two recursions.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Theorem 11.2 and Proposition 11.4.
* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Theorem 2.22 and §2.7.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
  [IsMarkovKernel κ] {ν : Measure S}

/-- **The last-visit decomposition of the mean cover time.** For `y ∈ B`, let `T` be the cover
time of `B.erase y`. The mean cover time of `B` is that of `B.erase y`, plus the integral, over the
event that `y` is not visited by time `T`, of the mean hitting time of `y` from the state at
time `T`. -/
theorem meanCoverTime_eq_meanCoverTime_erase_add [DecidableEq S] {B : Finset S} {y : S}
    (hyB : y ∈ B) (hB : ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S))
    (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν B = κ.meanCoverTime ν (B.erase y) +
      ∫⁻ ω in {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0},
        κ.meanHittingTime
          (Measure.dirac (stoppedValue (fun n ω => ω n) (coverTime (B.erase y)) ω)) {y}
        ∂markovChainLaw ν κ := by
  set T := coverTime (B.erase y)
  set E := {ω | T ω < Function.hittingAfter ω {y} 0}
  have hT := isStoppingTime_coverTime (B.erase y) hB
  have hEF : MeasurableSet[hT.measurableSpace] E := measurableSet_coverTime_lt_hittingAfter hB hy
  have hE : MeasurableSet E := hT.measurableSpace_le _ hEF
  have hEsub : E ∩ {ω | T ω ≠ ⊤} = E :=
    Set.inter_eq_left.mpr fun _ hω => hω.out.ne_top
  have hg : Measurable fun w : ℕ → S =>
      ENat.toENNReal (Function.hittingAfter w {y} 0) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_hittingAfter_coord hy 0)
  have hTm : Measurable fun ω => ENat.toENNReal (T ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
      (measurable_coverTime hB)
  simp only [meanCoverTime_def, meanHittingTime_def]
  rw [lintegral_congr (toENNReal_coverTime_eq_add_indicator hyB), lintegral_add_left hTm,
    lintegral_indicator hE, ← hEsub,
    Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw ν κ hT hEF hg]

/-- **One step of Matthews' bound.** Covering `B` takes, in mean, at most the mean time to cover
`B.erase y`, plus `t_hit` times the probability that `y` is not yet visited at that time. -/
theorem meanCoverTime_le_meanCoverTime_erase_add [DecidableEq S] {B : Finset S} {y : S}
    (hB : ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S)) (hy : MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν B ≤ κ.meanCoverTime ν (B.erase y) +
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * markovChainLaw ν κ
        {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} := by
  by_cases hyB : y ∈ B
  · rw [meanCoverTime_eq_meanCoverTime_erase_add hyB hB hy]
    gcongr
    refine (setLIntegral_mono measurable_const fun ω _ => ?_).trans_eq
      (MeasureTheory.setLIntegral_const _ _)
    exact le_iSup₂ (f := fun a b => κ.meanHittingTime (Measure.dirac a) {b}) _ y
  · rw [erase_eq_of_notMem hyB]
    exact le_self_add

/-- **The recursion of Matthews' bound.** For an initial probability law and a finite set `B`,
`#B * E τ_cov^B ≤ ∑ y ∈ B, E τ_cov^(B \ {y}) + t_hit`. -/
theorem card_mul_meanCoverTime_le [IsProbabilityMeasure ν] [DecidableEq S] {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) :
    (#B : ℝ≥0∞) * κ.meanCoverTime ν B ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) +
      ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b} := by
  set t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}
  have hdisj := pairwiseDisjoint_setOf_coverTime_erase_lt B
  have hmeas : ∀ y ∈ B, MeasurableSet
      {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} :=
    fun y hy => (isStoppingTime_coverTime (B.erase y) fun z hz => hB z (mem_of_mem_erase hz))
      |>.measurableSpace_le _ (measurableSet_coverTime_lt_hittingAfter
        (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy))
  have hprob : ∑ y ∈ B, markovChainLaw ν κ
      {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact prob_le_one
  calc (#B : ℝ≥0∞) * κ.meanCoverTime ν B = ∑ _y ∈ B, κ.meanCoverTime ν B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, (κ.meanCoverTime ν (B.erase y) + t * markovChainLaw ν κ
          {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0}) :=
        Finset.sum_le_sum fun y hy => meanCoverTime_le_meanCoverTime_erase_add
          (fun z hz => hB z (mem_of_mem_erase hz)) (hB y hy)
    _ ≤ ∑ y ∈ B, κ.meanCoverTime ν (B.erase y) + t := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
        exact (mul_le_mul_right hprob t).trans_eq (mul_one t)

/-- **Matthews' bound for a finite set.** For an initial probability law and a finite set `B` of
states, `E τ_cov^B ≤ t_hit * H_#B`, where `t_hit` is the supremum of the `E_a τ_b`. -/
theorem meanCoverTime_le_mul_harmonic [IsProbabilityMeasure ν] {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) :
    κ.meanCoverTime ν B ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) * ENNReal.ofReal (harmonic #B) := by
  classical
  -- The recursion holds for the subsets of `B`; the other sets get the value `0`.
  have h := TauCeti.le_mul_harmonic_card_of_card_mul_le_sum_erase
    (f := fun C => if C ⊆ B then κ.meanCoverTime ν C else 0)
    (t := ⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) (by simp) (fun C _ => ?_) B
  · simpa only [subset_refl, ↓reduceIte] using h
  by_cases hC : C ⊆ B
  · simp only [hC, ↓reduceIte, fun y => (erase_subset y C).trans hC]
    exact card_mul_meanCoverTime_le fun y hy => hB y (hC hy)
  · simp only [hC, ↓reduceIte, mul_zero, zero_le]

/-- **Matthews' upper bound on the mean cover time.** On a finite state space with `n` states,
from every starting state `x`, `E_x τ_cov ≤ t_hit * (1 + 1/2 + ... + 1/(n - 1))`, where
`t_hit = max_{a, b} E_a τ_b`. -/
theorem meanCoverTime_dirac_univ_le_mul_harmonic [MeasurableSingletonClass S] [Fintype S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.meanCoverTime (Measure.dirac x) univ ≤
      (⨆ a, ⨆ b, κ.meanHittingTime (Measure.dirac a) {b}) *
        ENNReal.ofReal (harmonic (Fintype.card S - 1)) := by
  classical
  rw [← insert_erase (mem_univ x), meanCoverTime_dirac_insert_self (measurableSet_singleton x),
    ← card_univ, ← card_erase_of_mem (mem_univ x)]
  exact meanCoverTime_le_mul_harmonic fun y _ => measurableSet_singleton y

/-- **One step of Matthews' lower bound.** Start the chain at `x`, let `y ∈ B`, and let `s` be at
most `E_a τ_y` for every `a ≠ y` in `insert x (B.erase y)`. Covering `B` takes, in mean, at least
the mean time to cover `B.erase y`, plus `s` times the probability that `y` is not yet visited at
that time. -/
theorem meanCoverTime_erase_add_le_meanCoverTime [DecidableEq S] {x : S}
    (hx : MeasurableSet ({x} : Set S)) {B : Finset S} {y : S} (hyB : y ∈ B)
    (hB : ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S)) (hy : MeasurableSet ({y} : Set S))
    {s : ℝ≥0∞} (hs : ∀ a ∈ insert x (B.erase y), a ≠ y →
      s ≤ κ.meanHittingTime (Measure.dirac a) {y}) :
    κ.meanCoverTime (Measure.dirac x) (B.erase y) + s * markovChainLaw (Measure.dirac x) κ
        {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} ≤
      κ.meanCoverTime (Measure.dirac x) B := by
  have hE : MeasurableSet {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0} :=
    (isStoppingTime_coverTime (B.erase y) hB).measurableSpace_le _
      (measurableSet_coverTime_lt_hittingAfter hB hy)
  rw [meanCoverTime_eq_meanCoverTime_erase_add hyB hB hy, ← MeasureTheory.setLIntegral_const]
  refine add_le_add le_rfl (lintegral_mono_ae ((ae_restrict_iff' hE).mpr ?_))
  -- On the event, the state at the cover time `T` of `B.erase y` is not `y`, and it is the state
  -- of `B.erase y` visited last, or the starting state `x` if `B.erase y` is empty.
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff (κ := κ) hx x] with ω hω0 hωE
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hωE.ne_top
  rw [stoppedValue_of_eq hn.symm]
  refine hs _ ?_ fun hny => Function.notMem_of_lt_hittingAfter (Nat.zero_le n)
    (hn ▸ hωE) (Set.mem_singleton_iff.mpr hny)
  rcases (B.erase y).eq_empty_or_nonempty with he | he
  · rw [he, coverTime_empty, WithTop.coe_eq_zero] at hn
    rw [hn, Set.mem_singleton_iff.mp (hω0.mpr (Set.mem_singleton x))]
    exact mem_insert_self x _
  · exact mem_insert_of_mem (apply_coverTime_mem he hn.symm)

/-- **The recursion of Matthews' lower bound.** Start the chain at a state `x` outside a nonempty
finite set `B`, and let `s` be at most every `E_a τ_b` with `a ∈ insert x B`, `b ∈ B` and
`a ≠ b`. Then `∑ y ∈ B, E_x τ_cov^(B \ {y}) + s ≤ #B * E_x τ_cov^B`. -/
theorem sum_meanCoverTime_erase_add_le_card_mul [DecidableEq S] {x : S}
    (hx : MeasurableSet ({x} : Set S)) {B : Finset S}
    (hB : ∀ y ∈ B, MeasurableSet ({y} : Set S)) (hne : B.Nonempty) (hxB : x ∉ B) {s : ℝ≥0∞}
    (hs : ∀ a ∈ insert x B, ∀ b ∈ B, a ≠ b → s ≤ κ.meanHittingTime (Measure.dirac a) {b}) :
    ∑ y ∈ B, κ.meanCoverTime (Measure.dirac x) (B.erase y) + s ≤
      #B * κ.meanCoverTime (Measure.dirac x) B := by
  set P := markovChainLaw (Measure.dirac x) κ
  set E : S → Set (ℕ → S) := fun y =>
    {ω | coverTime (B.erase y) ω < Function.hittingAfter ω {y} 0}
  have hBe : ∀ y, ∀ z ∈ B.erase y, MeasurableSet ({z} : Set S) :=
    fun y z hz => hB z (mem_of_mem_erase hz)
  have hmeas : ∀ y ∈ B, MeasurableSet (E y) := fun y hy =>
    (isStoppingTime_coverTime (B.erase y) (hBe y)).measurableSpace_le _
      (measurableSet_coverTime_lt_hittingAfter (hBe y) (hB y hy))
  by_cases htop : κ.meanCoverTime (Measure.dirac x) B = ⊤
  · rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    exact le_top
  -- `B` is covered almost surely, and the chain starts outside `B`, so the disjoint events `E y`
  -- have total probability one.
  have hcm : Measurable fun ω => ENat.toENNReal (coverTime B ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp (measurable_coverTime hB)
  have hprob : 1 ≤ ∑ y ∈ B, P (E y) := by
    rw [← measure_biUnion_finset (pairwiseDisjoint_setOf_coverTime_erase_lt B) hmeas,
      ← measure_univ (μ := P)]
    refine measure_mono_ae ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff (κ := κ) hx x,
      ae_lt_top' hcm.aemeasurable (by rwa [meanCoverTime_def] at htop)] with ω hω0 hωfin _
    obtain ⟨y, hy, h⟩ := exists_coverTime_erase_lt_hittingAfter hne
      (fun h0 => hxB (Set.mem_singleton_iff.mp (hω0.mpr (Set.mem_singleton x)) ▸ h0))
      (ENat.toENNReal_ne_top.mp hωfin.ne)
    exact Set.mem_biUnion hy h
  calc ∑ y ∈ B, κ.meanCoverTime (Measure.dirac x) (B.erase y) + s
      ≤ ∑ y ∈ B, κ.meanCoverTime (Measure.dirac x) (B.erase y) + s * ∑ y ∈ B, P (E y) := by
        gcongr
        exact le_mul_of_one_le_right' hprob
    _ = ∑ y ∈ B, (κ.meanCoverTime (Measure.dirac x) (B.erase y) + s * P (E y)) := by
        rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ∑ _y ∈ B, κ.meanCoverTime (Measure.dirac x) B :=
        sum_le_sum fun y hy => meanCoverTime_erase_add_le_meanCoverTime hx hy (hBe y) (hB y hy)
          fun a ha hay => hs a (insert_subset_insert x (erase_subset y B) ha) y hy hay
    _ = #B * κ.meanCoverTime (Measure.dirac x) B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Matthews' lower bound from a starting state in `A`. -/
private theorem mul_harmonic_le_meanCoverTime_dirac_of_mem {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) {x : S} (hxA : x ∈ A) :
    (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b}) *
      ENNReal.ofReal (harmonic (#A - 1)) ≤ κ.meanCoverTime (Measure.dirac x) A := by
  classical
  have hx := hA x hxA
  have hcov : κ.meanCoverTime (Measure.dirac x) A =
      κ.meanCoverTime (Measure.dirac x) (A.erase x) := by
    conv_lhs => rw [← insert_erase hxA]
    exact meanCoverTime_dirac_insert_self hx _
  rw [hcov, ← card_erase_of_mem hxA]
  -- The recursion holds for the subsets of `A.erase x`; the other sets get the value `⊤`.
  have h := TauCeti.mul_harmonic_card_le_of_sum_erase_le_card_mul
    (f := fun C => if C ⊆ A.erase x then κ.meanCoverTime (Measure.dirac x) C else ⊤)
    (t := ⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b})
    (fun C hC => ?_) (A.erase x)
  · simpa only [subset_refl, ↓reduceIte] using h
  by_cases hCA : C ⊆ A.erase x
  · simp only [hCA, ↓reduceIte, fun y => (erase_subset y C).trans hCA]
    refine sum_meanCoverTime_erase_add_le_card_mul hx (fun y hy => hA y (mem_of_mem_erase (hCA hy)))
      hC (fun hxC => notMem_erase x A (hCA hxC)) fun a ha b hb hab => ?_
    have ha' : a ∈ A := by
      rcases mem_insert.mp ha with rfl | ha
      exacts [hxA, mem_of_mem_erase (hCA ha)]
    exact iInf₂_le_of_le a ha' (iInf₂_le_of_le b (mem_of_mem_erase (hCA hb)) (iInf_le _ hab))
  · rw [ite_eq_right hCA, ENNReal.mul_top (Nat.cast_ne_zero.mpr hC.card_pos.ne')]
    exact le_top

/-- If the mean cover time of a nonempty finite set `A` is at least `m` from every state of `A`,
then it is at least `m` for every initial probability law. -/
theorem le_meanCoverTime_of_forall_mem [IsProbabilityMeasure ν] {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) (hne : A.Nonempty) {m : ℝ≥0∞}
    (hm : ∀ a ∈ A, m ≤ κ.meanCoverTime (Measure.dirac a) A) : m ≤ κ.meanCoverTime ν A := by
  set P := markovChainLaw ν κ
  obtain ⟨y, hy⟩ := hne
  by_cases htop : κ.meanCoverTime ν A = ⊤
  · exact htop ▸ le_top
  -- The strong Markov property at the entrance time `τ` of `A` reduces to a start in `A`.
  set τ := fun ω : ℕ → S => Function.hittingAfter ω (A : Set S) 0
  have hAm : MeasurableSet (A : Set S) := by
    have h := A.measurableSet_biUnion hA
    rwa [← set_biUnion_coe, Set.biUnion_of_singleton] at h
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => S)) τ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter hAm
  have hg : Measurable fun ω => ENat.toENNReal (coverTime A ω) :=
    (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp (measurable_coverTime hA)
  have hS : MeasurableSet (Set.univ ∩ {ω | τ ω ≠ ⊤}) :=
    MeasurableSet.univ.inter ((measurableSet_singleton ⊤).preimage hτ.measurable').compl
  -- `A` is covered almost surely, so it is entered almost surely.
  have hfin : ∀ᵐ ω ∂P, ω ∈ Set.univ ∩ {ω | τ ω ≠ ⊤} := by
    filter_upwards [ae_lt_top' hg.aemeasurable (by rwa [meanCoverTime_def] at htop)] with ω hω
    exact ⟨trivial, ne_top_of_le_ne_top (ENat.toENNReal_ne_top.mp hω.ne)
      ((Function.hittingAfter_set_antitone ω 0 (Set.singleton_subset_iff.mpr hy)).trans
        (hittingAfter_le_coverTime hy ω))⟩
  calc m = ∫⁻ _ in Set.univ ∩ {ω | τ ω ≠ ⊤}, m ∂P := by
        rw [Measure.restrict_eq_self_of_ae_mem hfin, MeasureTheory.lintegral_const,
          measure_univ, mul_one]
    _ ≤ ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤}, ∫⁻ w, ENat.toENNReal (coverTime A w)
          ∂markovChainLaw (Measure.dirac (stoppedValue (fun n x => x n) τ ω)) κ ∂P := by
        refine setLIntegral_mono' hS fun ω hω => ?_
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2
        rw [← meanCoverTime_def, stoppedValue_of_eq hn.symm]
        have hmem := Function.hittingAfter_mem_of_ne_top hω.2
        rw [show Function.hittingAfter ω (A : Set S) 0 = n from hn.symm] at hmem
        simp only [WithTop.untopA, mem_coe] at hmem
        exact hm _ hmem
    _ = ∫⁻ ω in Set.univ ∩ {ω | τ ω ≠ ⊤},
          ENat.toENNReal (coverTime A (stoppedValue (fun n => (shift S)^[n]) τ ω)) ∂P :=
        (Measure.setLIntegral_stoppedValue_shift_iterate_markovChainLaw ν κ hτ
          MeasurableSet.univ hg).symm
    _ ≤ ∫⁻ ω, ENat.toENNReal (coverTime A ω) ∂P := by
        refine (setLIntegral_mono' hS fun ω hω => ENat.toENNReal_mono ?_).trans
          (setLIntegral_le_lintegral _ _)
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω.2
        rw [stoppedValue_of_eq hn.symm]
        exact coverTime_shift_iterate_le hn.le
    _ = κ.meanCoverTime ν A := (meanCoverTime_def κ ν A).symm

/-- **Matthews' lower bound on the mean cover time.** For every initial probability law and every
finite set `A` of states, `t_min^A * (1 + 1/2 + ... + 1/(#A - 1)) ≤ E τ_cov^A`, where `t_min^A` is
the least of the `E_a τ_b` over distinct `a`, `b` in `A`. For `#A ≤ 1` both factors on the left
are degenerate and their product is `0`. -/
theorem mul_harmonic_le_meanCoverTime [IsProbabilityMeasure ν] {A : Finset S}
    (hA : ∀ y ∈ A, MeasurableSet ({y} : Set S)) :
    (⨅ a ∈ A, ⨅ b ∈ A, ⨅ (_ : a ≠ b), κ.meanHittingTime (Measure.dirac a) {b}) *
      ENNReal.ofReal (harmonic (#A - 1)) ≤ κ.meanCoverTime ν A := by
  obtain rfl | hne := A.eq_empty_or_nonempty
  · simp
  exact le_meanCoverTime_of_forall_mem hA hne fun a ha =>
    mul_harmonic_le_meanCoverTime_dirac_of_mem hA ha

end ProbabilityTheory.Kernel
