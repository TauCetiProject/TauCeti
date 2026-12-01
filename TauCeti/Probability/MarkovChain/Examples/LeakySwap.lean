/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.MarkovChain.Classification

/-!
# A transient state leaking into a closed two-cycle

`leakySwapChain p` is the Markov kernel on `Fin 3` that stays at `0` with probability `p`,
moves from `0` to `1` with probability `1 - p`, and alternates deterministically between `1`
and `2`. For `p < 1` it has a transient communicating class that is not closed next to a
closed positive recurrent class, so it separates the notions of the class decomposition of a
finite chain: not every communicating class is closed, and the chain leaves the open class for
good.

* Only `0` reaches `0`, the states `1` and `2` reach exactly `1` and `2`, and `0` reaches `1`
  and `2` exactly when `p ≠ 1` (`leakySwapChain_reaches_zero_iff`,
  `leakySwapChain_reaches_iff_of_ne_zero`, `leakySwapChain_zero_reaches_iff`).
* Hence the communicating classes are `{0}` and `{1, 2}` for every `p`
  (`leakySwapChain_communicatingClass_zero`, `leakySwapChain_communicatingClass_of_ne_zero`).
* The two-cycle `{1, 2}` is closed, while `{0}` is closed exactly when `p = 1`
  (`leakySwapChain_isClosedSet_communicatingClass_iff`). So for `p < 1` the class `{0}` is a
  communicating class that is not closed, and the union of the closed classes is `{1, 2}`
  (`leakySwapChain_setOf_isClosedSet_communicatingClass`).
* The states `1` and `2` have mean return time `2` (`leakySwapChain_meanReturnTime_of_ne_zero`),
  and `0` is transient exactly when `p ≠ 1` (`leakySwapChain_isTransient_iff`), with mean return
  time `1` for `p = 1` and `∞` otherwise (`leakySwapChain_meanReturnTime_zero`). A state is
  positive recurrent exactly when it is not transient (`leakySwapChain_isPositiveRecurrent_iff`).
* For `p ≠ 1`, from every initial measure the chain enters `{1, 2}` almost surely
  (`ae_hittingAfter_zero_ne_top_leakySwapChain`), as it must enter the union of the closed
  communicating classes of a finite chain.

For `p = 1` the state `0` is absorbing, both classes are closed and every state is positive
recurrent, which is why the statements about `0` exclude this value.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press (1997), §1.2 (class structure)
  and §1.5 (recurrence and transience as class properties, Theorems 1.5.6 and 1.5.7).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable (p : unitInterval)

/-- The Markov kernel on `Fin 3` that stays at `0` with probability `p` and otherwise moves to
`1`, and alternates deterministically between `1` and `2`. -/
def leakySwapChain : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable ![bernoulliMeasure 0 1 p, Measure.dirac 2, Measure.dirac 1]

/-- From `0` the chain stays with probability `p` and moves to `1` otherwise. -/
@[simp] theorem leakySwapChain_zero : leakySwapChain p 0 = bernoulliMeasure 0 1 p := (rfl)

/-- From `1` the chain moves to `2`. -/
@[simp] theorem leakySwapChain_one : leakySwapChain p 1 = Measure.dirac 2 := (rfl)

/-- From `2` the chain moves to `1`. -/
@[simp] theorem leakySwapChain_two : leakySwapChain p 2 = Measure.dirac 1 := (rfl)

instance : IsMarkovKernel (leakySwapChain p) :=
  ⟨fun x => by fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    leakySwapChain_zero, leakySwapChain_one, leakySwapChain_two] <;> infer_instance⟩

/-- The two-cycle `{1, 2}` is closed: from either of its states the chain stays in it. -/
@[simp]
theorem leakySwapChain_isClosedSet_one_two : (leakySwapChain p).IsClosedSet {1, 2} := by
  rw [Kernel.isClosedSet_iff_forall_apply_eq_one (Set.toFinite _).measurableSet]
  rintro x (rfl | rfl) <;> simp

/-- The singleton `{0}` is closed exactly when `0` is absorbing, that is when `p = 1`. -/
@[simp]
theorem leakySwapChain_isClosedSet_zero_iff : (leakySwapChain p).IsClosedSet {0} ↔ p = 1 := by
  rw [Kernel.isClosedSet_iff_forall_apply_eq_one (measurableSet_singleton 0)]
  simp only [Set.mem_singleton_iff, forall_eq, leakySwapChain_zero]
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 0) rfl (by simp),
    ENNReal.coe_eq_one, ← NNReal.coe_eq_one, unitInterval.coe_toNNReal, Set.Icc.coe_eq_one]

/-- Only `0` reaches `0`: no state of the closed two-cycle leads back to it. -/
@[simp]
theorem leakySwapChain_reaches_zero_iff {x : Fin 3} :
    (leakySwapChain p).Reaches x 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact Kernel.Reaches.refl 0⟩
  by_contra hx
  have hx' : x ∈ ({1, 2} : Set (Fin 3)) := by fin_cases x <;> simp_all
  simpa using (leakySwapChain_isClosedSet_one_two p).mem_of_reaches
    (Set.toFinite _).measurableSet hx' h

/-- The states `1` and `2` reach exactly the states `1` and `2`. -/
theorem leakySwapChain_reaches_iff_of_ne_zero {x y : Fin 3} (hx : x ≠ 0) :
    (leakySwapChain p).Reaches x y ↔ y ≠ 0 := by
  refine ⟨fun h hy => hx ((leakySwapChain_reaches_zero_iff p).1 (hy ▸ h)), fun hy => ?_⟩
  have h12 : (leakySwapChain p).Reaches 1 2 := Kernel.reaches_of_pos (by simp)
  have h21 : (leakySwapChain p).Reaches 2 1 := Kernel.reaches_of_pos (by simp)
  fin_cases x <;> fin_cases y <;> simp_all

/-- The state `0` reaches the two-cycle exactly when it is not absorbing, that is when
`p ≠ 1`. -/
@[simp]
theorem leakySwapChain_zero_reaches_iff {y : Fin 3} :
    (leakySwapChain p).Reaches 0 y ↔ y = 0 ∨ p ≠ 1 := by
  constructor
  · intro h
    by_contra! hc
    obtain ⟨hy, rfl⟩ := hc
    have hclosed := (leakySwapChain_isClosedSet_zero_iff 1).2 rfl
    exact hy (hclosed.mem_of_reaches (measurableSet_singleton 0) rfl h)
  · rintro (rfl | hp)
    · exact Kernel.Reaches.refl 0
    have h01 : (leakySwapChain p).Reaches 0 1 := by
      refine Kernel.reaches_of_pos ?_
      rw [leakySwapChain_zero, bernoulliMeasure_apply_of_notMem_of_mem _
        (measurableSet_singleton 1) (by simp) rfl, ENNReal.coe_pos, pos_iff_ne_zero, Ne,
        ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal, Set.Icc.coe_eq_zero,
        unitInterval.symm_eq_zero]
      exact hp
    obtain rfl | hy := eq_or_ne y 0
    · exact Kernel.Reaches.refl 0
    · exact h01.trans ((leakySwapChain_reaches_iff_of_ne_zero p one_ne_zero).2 hy)

/-- The communicating class of `0` is `{0}`, whatever the value of `p`. -/
@[simp]
theorem leakySwapChain_communicatingClass_zero :
    (leakySwapChain p).communicatingClass 0 = {0} := by
  ext y
  simp only [Kernel.mem_communicatingClass_iff, Kernel.communicates_def,
    leakySwapChain_reaches_zero_iff, Set.mem_singleton_iff]
  exact ⟨And.right, fun hy => ⟨by subst hy; exact Kernel.Reaches.refl 0, hy⟩⟩

/-- The communicating class of `1` and of `2` is the two-cycle `{1, 2}`. -/
theorem leakySwapChain_communicatingClass_of_ne_zero {x : Fin 3} (hx : x ≠ 0) :
    (leakySwapChain p).communicatingClass x = {1, 2} := by
  ext y
  simp only [Kernel.mem_communicatingClass_iff, Kernel.communicates_def,
    leakySwapChain_reaches_iff_of_ne_zero p hx]
  constructor
  · rintro ⟨hy, -⟩
    fin_cases y <;> simp_all
  · intro hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    exact ⟨hy0, (leakySwapChain_reaches_iff_of_ne_zero p hy0).2 hx⟩

/-- The communicating class of a state is closed unless the state is `0` and `p ≠ 1`. In
particular, for `p < 1` the class `{0}` is a communicating class that is not closed. -/
@[simp]
theorem leakySwapChain_isClosedSet_communicatingClass_iff {x : Fin 3} :
    (leakySwapChain p).IsClosedSet ((leakySwapChain p).communicatingClass x) ↔
      x ≠ 0 ∨ p = 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [leakySwapChain_communicatingClass_of_ne_zero p hx, hx]

/-- For `p ≠ 1` the union of the closed communicating classes is the two-cycle `{1, 2}`. -/
theorem leakySwapChain_setOf_isClosedSet_communicatingClass (hp : p ≠ 1) :
    {x | (leakySwapChain p).IsClosedSet ((leakySwapChain p).communicatingClass x)} =
      {1, 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, leakySwapChain_isClosedSet_communicatingClass_iff, hp,
    or_false]
  fin_cases x <;> simp

/-- **Entrance into the closed class.** For `p ≠ 1`, from every initial measure the chain
enters the two-cycle `{1, 2}` almost surely; entrance at time zero is included. -/
theorem ae_hittingAfter_zero_ne_top_leakySwapChain (hp : p ≠ 1) (ν : Measure (Fin 3)) :
    ∀ᵐ ω ∂markovChainLaw ν (leakySwapChain p),
      hittingAfter (fun n ω => ω n) {1, 2} 0 ω ≠ ⊤ := by
  simpa only [leakySwapChain_setOf_isClosedSet_communicatingClass p hp] using
    (leakySwapChain p).ae_hittingAfter_isClosedSet_communicatingClass_ne_top ν

/-- The states `1` and `2` of the two-cycle have mean return time `2`. -/
theorem leakySwapChain_meanReturnTime_of_ne_zero {x : Fin 3} (hx : x ≠ 0) :
    (leakySwapChain p).meanReturnTime x = 2 := by
  -- Restricted to the closed two-cycle, the chain is the deterministic swap of `1` and `2`,
  -- whose minimal period is `2`; restriction to a closed set preserves mean return times.
  set s : Set (Fin 3) := {1, 2}
  have hs : MeasurableSet s := (Set.toFinite _).measurableSet
  have hxs : x ∈ s := by fin_cases x <;> simp_all [s]
  have hswap : ∀ z ∈ s, Equiv.swap (1 : Fin 3) 2 z ∈ s := by
    rintro z (rfl | rfl) <;> simp [s]
  have : IsMarkovKernel ((leakySwapChain p).subtype hs) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).2 (leakySwapChain_isClosedSet_one_two p)
  let f : s → s := fun z => ⟨Equiv.swap 1 2 z, hswap z z.property⟩
  have hf : Measurable f := measurable_of_countable f
  have hdet : (leakySwapChain p).subtype hs = Kernel.deterministic f hf := by
    refine Kernel.ext fun z => Measure.ext_iff_singleton.2 fun w => ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨w, hw⟩ := w
    rw [Kernel.subtype_apply_singleton, Kernel.deterministic_apply]
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
      simp [f, Subtype.ext_iff]
  have hper : Function.IsPeriodicPt f 2 ⟨x, hxs⟩ := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, f]
  have hfix : ¬ Function.IsFixedPt f ⟨x, hxs⟩ := by
    rcases hxs with rfl | rfl <;> simp [Function.IsFixedPt, f, Subtype.ext_iff]
  have hmin : Function.minimalPeriod f ⟨x, hxs⟩ = 2 := Function.minimalPeriod_eq_prime hper hfix
  rw [← Kernel.meanReturnTime_subtype (leakySwapChain p) hs ⟨x, hxs⟩,
    Kernel.meanReturnTime_congr hdet, Kernel.meanReturnTime_deterministic]
  simp [Function.mk_mem_periodicPts two_pos hper, hmin]

/-- The state `0` is transient exactly when `p ≠ 1`, and the states `1` and `2` are never
transient. -/
@[simp]
theorem leakySwapChain_isTransient_iff {x : Fin 3} :
    (leakySwapChain p).IsTransient x ↔ x = 0 ∧ p ≠ 1 := by
  rw [Kernel.isTransient_iff]
  obtain rfl | hx := eq_or_ne x 0
  · simp only [true_and]
    constructor
    · rintro hrec rfl
      refine hrec (Kernel.isRecurrent_of_meanReturnTime_ne_top ?_)
      rw [Kernel.meanReturnTime_eq_one_of_apply_singleton_self (by simp)]
      exact ENNReal.one_ne_top
    · intro hp hrec
      have h10 := hrec.reaches_of_reaches ((leakySwapChain_zero_reaches_iff p).2 (Or.inr hp) :
        (leakySwapChain p).Reaches 0 1)
      exact one_ne_zero ((leakySwapChain_reaches_zero_iff p).1 h10)
  · simp only [hx, false_and, iff_false, not_not]
    refine Kernel.isRecurrent_of_meanReturnTime_ne_top ?_
    rw [leakySwapChain_meanReturnTime_of_ne_zero p hx]
    exact ENNReal.ofNat_ne_top

/-- The mean return time of `0` is `1` when `0` is absorbing, that is when `p = 1`, and infinite
otherwise. -/
@[simp]
theorem leakySwapChain_meanReturnTime_zero :
    (leakySwapChain p).meanReturnTime 0 = if p = 1 then 1 else ∞ := by
  split_ifs with hp
  · subst hp
    exact Kernel.meanReturnTime_eq_one_of_apply_singleton_self (by simp)
  · exact ((leakySwapChain_isTransient_iff p).2 ⟨rfl, hp⟩).meanReturnTime_eq_top

/-- A state is positive recurrent exactly when it is not transient: always for `1` and `2`,
and for `0` exactly when `p = 1`. -/
@[simp]
theorem leakySwapChain_isPositiveRecurrent_iff {x : Fin 3} :
    (leakySwapChain p).IsPositiveRecurrent x ↔ x ≠ 0 ∨ p = 1 := by
  rw [← Kernel.isRecurrent_iff_isPositiveRecurrent_of_finite, ← not_iff_not,
    ← Kernel.isTransient_iff, leakySwapChain_isTransient_iff]
  tauto

end TauCeti.Probability
