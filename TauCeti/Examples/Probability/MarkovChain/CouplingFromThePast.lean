/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.CouplingFromThePast.Monotone

/-!
# Coupling from the past for a fair coin

The fair coin chain mixes in one step. Driven by independent fair bits, any monotone update
representing this chain gives a fair bit at backward coalescence. The XOR update represents the
same chain but is not monotone, and it never coalesces.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures and Algorithms 9 (1996), 223–252, for the exactness
  theorem used to identify the backward law.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017, Chapter 25 by J. G. Propp and D. B. Wilson, Remark 25.1 and §§25.2–25.3.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory TauCeti.Probability Topology unitInterval

namespace TauCeti.Examples.CouplingFromThePast

-- Copying the noise erases the initial state in one step.
private theorem backwardCoalescenceTime_copy (u : ℕ → Bool) :
    backwardCoalescenceTime (fun _ : Bool => id) u = (1 : ℕ) := by
  rw [backwardCoalescenceTime_eq_natCast_iff]
  simp

-- Transfer coalescence from the copy update to any monotone update of the same chain.
-- XOR represents this kernel too, but fails the monotonicity hypothesis.
example :
    (∀ x : Bool, Ber(true, false, half).map (xor x) =
      (Kernel.const Bool Ber(true, false, half)) x) ∧
    Tendsto (Kernel.const Bool Ber(true, false, half)).tvBetweenStarts atTop (𝓝 0) ∧
    ∀ f : Bool → Bool → Bool, (∀ b, Monotone fun x => f x b) →
      (∀ x, Ber(true, false, half).map (f x) = (Kernel.const Bool Ber(true, false, half)) x) →
      ∀ x, HasLaw (fun u => backwardMap f u (backwardCoalescenceTime f u).toNat x)
        Ber(true, false, half) (Measure.infinitePi fun _ : ℕ => Ber(true, false, half)) := by
  have hU := Measure.isIndependentIdenticallyDistributed_eval_infinitePi
    (ι := ℕ) Ber(true, false, half)
  have hmix : Tendsto (Kernel.const Bool Ber(true, false, half)).tvBetweenStarts atTop (𝓝 0) := by
    refine (ae_backwardCoalescenceTime_lt_top_iff_tendsto_tvBetweenStarts
      (f := fun _ : Bool => id) (fun _ => monotone_const) (measurable_of_finite _)
      hU.iIndepFun hU.hasLaw (fun _ => by rw [Measure.map_id, Kernel.const_apply])).mp ?_
    exact ae_of_all _ fun _ => by simp [backwardCoalescenceTime_copy]
  refine ⟨fun x => ?_, hmix, fun f hmono hrep x => ?_⟩
  · rw [map_bernoulliMeasure, Kernel.const_apply]
    cases x <;> simp [bernoulliMeasure_def, symm_half, add_comm]
  · have hf : Measurable (uncurry f) := measurable_of_finite _
    have hT := (ae_backwardCoalescenceTime_lt_top_iff_tendsto_tvBetweenStarts hmono hf
      hU.iIndepFun hU.hasLaw hrep).mpr hmix
    exact hasLaw_backwardMap_backwardCoalescenceTime hf hU.iIndepFun hU.hasLaw hrep
      (Kernel.invariant_const _) hT x

/-- The XOR update preserves the difference of two states, so it never coalesces in either
direction, whatever the noise. -/
theorem coalescenceTime_xor (u : ℕ → Bool) :
    backwardCoalescenceTime xor u = ⊤ ∧ forwardCoalescenceTime xor u = ⊤ := by
  have hinj (b : Bool) : Injective fun y => xor y b := fun _ _ h => Bool.xor_left_inj.mp h
  exact ⟨backwardCoalescenceTime_eq_top_of_injective hinj u,
    forwardCoalescenceTime_eq_top_of_injective hinj u⟩

-- At infinite time the natural-number convention returns the initial state.
example (u : ℕ → Bool) (x : Bool) :
    backwardMap xor u (backwardCoalescenceTime xor u).toNat x = x := by
  simp [(coalescenceTime_xor u).1]

end TauCeti.Examples.CouplingFromThePast
