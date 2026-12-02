/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Visits
public import TauCeti.Probability.Distributions.Geometric.HasLaw
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

import TauCeti.Probability.MarkovChain.Recurrence

/-!
# The geometric law of visits to a transient state

A chain started at `y` makes a geometrically distributed number of positive-time visits to `y`.
The parameter is the probability of never returning. Mathlib's
`geometricMeasure p` counts failures before the first success: here a failure is a return and a
success is the first nonreturn. Thus the total number of visits, including time zero, is one
plus this geometric variable.

We use `Set.ncard` for the positive-time visit count. It assigns zero to infinite sets; this
choice does not affect the law at a transient state, whose visits are almost surely finite. At a
recurrent state, where the parameter is zero, the visits are almost surely infinite, so their
`Set.ncard` is almost surely zero and has the law `geometricMeasure 0`, the point mass at zero.
The law is also transferred to processes on arbitrary sample spaces, using their path law.
No countability assumption on the state space or finite-mean return-time assumption is needed.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.5, Lemma 1.5.1.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  (κ : Kernel α α) [IsMarkovKernel κ] (y : α) {p : unitInterval}

/-- The positive-time visit count has the geometric law with parameter equal to the
nonreturn probability. The case `p = 1`, where there are no returns, is included. So is the
recurrent case `p = 0`: the visits are then almost surely infinite, their `Set.ncard` is zero,
and `geometricMeasure 0` is the point mass at zero. -/
theorem hasLaw_ncard_setOf_succ_eq_geometricMeasure
    (hy : markovChainLaw (Measure.dirac y) κ
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} = ENNReal.ofReal (1 - (p : ℝ))) :
    HasLaw (fun x : ℕ → α => {n | x (n + 1) = y}.ncard) (geometricMeasure p)
      (markovChainLaw (Measure.dirac y) κ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hrec : κ.IsRecurrent y := by simpa [isRecurrent_iff] using hy
    rw [geometricMeasure_zero]
    refine hasLaw_dirac_of_ae_eq ?_
    filter_upwards [isRecurrent_iff_ae_encard_setOf_succ_eq_eq_top.mp hrec] with x hx
    exact (Set.encard_eq_top_iff.mp hx).ncard
  have hp0 : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hρ : markovChainLaw (Measure.dirac y) κ
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} < 1 := by
    rw [hy]
    exact ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 hp0)
  have hfin : ∀ᵐ x ∂markovChainLaw (Measure.dirac y) κ, {n | x n = y}.Finite := by
    rw [ae_iff]
    simpa only [Set.Infinite] using
      Measure.markovChainLaw_setOf_infinite_setOf_eq_eq_zero (Measure.dirac y) κ hρ
  have hm : Measurable (fun x : ℕ → α => {n | x (n + 1) = y}.ncard) :=
    measurable_ncard.comp (measurable_set_iff.mpr fun n =>
      ((measurableSet_singleton y).preimage (measurable_pi_apply (n + 1))).mem)
  refine ⟨hm.aemeasurable, Measure.ext_of_Ici _ _ fun k => ?_⟩
  rw [Measure.map_apply hm measurableSet_Ici]
  -- Off the null event of infinitely many visits, `Set.ncard` and `Set.encard` agree.
  have hevent : {x : ℕ → α | k ≤ {n | x (n + 1) = y}.ncard} =ᵐ[
      markovChainLaw (Measure.dirac y) κ]
      {x | (k : ℕ∞) ≤ {n | x (n + 1) = y}.encard} := by
    filter_upwards [hfin] with x hx
    have hs : {n | x (n + 1) = y}.Finite := hx.preimage Nat.succ_injective.injOn
    simp only [← hs.cast_ncard_eq, Nat.cast_le]
  have htail : markovChainLaw (Measure.dirac y) κ
      {x | k ≤ {n | x (n + 1) = y}.ncard} = ENNReal.ofReal (1 - (p : ℝ)) ^ k := by
    rw [measure_congr hevent, markovChainLaw_dirac_setOf_le_encard_setOf_succ_eq, hy]
  -- Membership in the preimage of an upper interval is the visit-count tail inequality.
  have hpre : (fun x : ℕ → α => {n | x (n + 1) = y}.ncard) ⁻¹' Ici k =
      {x | k ≤ {n | x (n + 1) = y}.ncard} := rfl
  rw [hpre, htail]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  exact (geometricMeasure_real_Ici hp k).symm

/-- The probability of exactly `k` positive-time visits to a transient starting state. -/
theorem markovChainLaw_setOf_ncard_setOf_succ_eq_eq (hp : p ≠ 0)
    (hy : markovChainLaw (Measure.dirac y) κ
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} = ENNReal.ofReal (1 - (p : ℝ))) (k : ℕ) :
    markovChainLaw (Measure.dirac y) κ {x | {n | x (n + 1) = y}.ncard = k} =
      ENNReal.ofReal ((1 - (p : ℝ)) ^ k * p) := by
  have hlaw := κ.hasLaw_ncard_setOf_succ_eq_geometricMeasure y hy
  simpa only [Set.ofPred_eq_eq_singleton] using
    (hlaw.measure_eq (measurableSet_singleton k)).trans (geometricMeasure_singleton hp k)

/-- The positive-time visit count is integrable for every chain. It is geometric with parameter
the nonreturn probability; at a recurrent state it is almost surely zero, because `Set.ncard`
assigns zero to infinite sets. -/
theorem integrable_ncard_setOf_succ_eq :
    Integrable (fun x : ℕ → α => ({n | x (n + 1) = y}.ncard : ℝ))
      (markovChainLaw (Measure.dirac y) κ) := by
  have hρ : (markovChainLaw (Measure.dirac y) κ).real
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} ∈ unitInterval :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  refine (κ.hasLaw_ncard_setOf_succ_eq_geometricMeasure y (p := unitInterval.symm ⟨_, hρ⟩)
    ?_).integrable_fun_comp integrable_cast_geometricMeasure
  simp

/-- The expected positive-time visit count is the return probability divided by the
nonreturn probability. Integrability is supplied by `integrable_ncard_setOf_succ_eq`. At a
recurrent state, where `p = 0`, both sides are zero, by the junk values of `Set.ncard` and of
real division. -/
theorem integral_ncard_setOf_succ_eq
    (hy : markovChainLaw (Measure.dirac y) κ
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} = ENNReal.ofReal (1 - (p : ℝ))) :
    ∫ x, ({n | x (n + 1) = y}.ncard : ℝ) ∂markovChainLaw (Measure.dirac y) κ =
      (1 - (p : ℝ)) / p := by
  have hlaw := (hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).fun_comp
    (κ.hasLaw_ncard_setOf_succ_eq_geometricMeasure y hy)
  exact integral_of_hasLaw_map_cast_geometricMeasure hlaw

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  {P : Measure Ω} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
  {y : α} {p : unitInterval}

/-- The geometric visit law depends only on the path law, not on the sample space. -/
theorem ncard_setOf_succ_eq_geometricMeasure (hX : HasLaw (fun ω n => X n ω)
    (markovChainLaw (Measure.dirac y) κ) P)
    (hy : markovChainLaw (Measure.dirac y) κ
      {x | hittingAfter (fun n x => x n) {y} 1 x ≠ ⊤} = ENNReal.ofReal (1 - (p : ℝ))) :
    HasLaw (fun ω => {n | X (n + 1) ω = y}.ncard) (geometricMeasure p) P := by
  exact (κ.hasLaw_ncard_setOf_succ_eq_geometricMeasure y hy).fun_comp hX

end ProbabilityTheory.HasLaw
