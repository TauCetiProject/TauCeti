/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Conditional expectation onto the invariant σ-algebra of an action

Conditional expectations only see a σ-algebra up to null sets. For the invariant σ-algebra
`TauCeti.aeSMulInvariants M μ` of an action this has two consequences.

If the action is ergodic, every invariant set is null or conull, so conditioning
on the invariant σ-algebra is conditioning on the trivial one: the conditional expectation is the
space average. For the `ℕ`-action of the iterates of a single map `T` preserving `μ`, every set
invariant up to null sets agrees almost everywhere with a strictly invariant set, so conditioning
on the invariant σ-algebra of the action is conditioning on Mathlib's
`MeasurableSpace.invariants T`.

## Main results

* `TauCeti.condExp_aeSMulInvariants_ae_eq_average`,
  `TauCeti.condExp_aeSMulInvariants_ae_eq_integral`: for an ergodic action, conditional expectation
  onto the invariant σ-algebra is the space average, respectively the integral for a probability
  measure.
* `TauCeti.condExp_aeSMulInvariants_iterateMulAct_ae_eq_condExp_invariants`: for the iterates of `T`
  it is conditional expectation onto `MeasurableSpace.invariants T`.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

section Ergodic

variable {M : Type*} [SMul M X] [ErgodicSMul M X μ]

variable (M) in
/-- For an ergodic action, the conditional expectation of any function onto the invariant σ-algebra
is almost everywhere its space average. Neither integrability of `f` nor finiteness of `μ` is
needed: when either fails, both sides vanish. -/
@[to_additive /-- For an ergodic additive action, the conditional expectation of any function onto
the invariant σ-algebra is almost everywhere its space average. Neither integrability of `f` nor
finiteness of `μ` is needed: when either fails, both sides vanish. -/]
theorem condExp_aeSMulInvariants_ae_eq_average (f : X → E) :
    μ[f | aeSMulInvariants M μ] =ᵐ[μ] fun _ ↦ ⨍ y, f y ∂μ := by
  have h : μ[f | aeSMulInvariants M μ] =ᵐ[μ] μ[f | ⊥] := by
    refine TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq bot_le aeSMulInvariants_le
      fun s hs ↦ ?_
    rcases eventuallyEmptyOrUniv_iff.1 (ergodicSMul_iff_aeSMulInvariants.1 ‹_› s hs) with h | h
    · exact ⟨univ, @MeasurableSet.univ X ⊥, eventuallyEqSet_univ.2 h⟩
    · exact ⟨∅, @MeasurableSet.empty X ⊥, eventuallyEqSet_empty.2 h⟩
  simpa only [average_eq] using h.trans (condExp_bot_ae_eq f)

variable (M) in
/-- For an ergodic action preserving a probability measure, the conditional expectation of any
function onto the invariant σ-algebra is almost everywhere its integral. -/
@[to_additive /-- For an ergodic additive action preserving a probability measure, the conditional
expectation of any function onto the invariant σ-algebra is almost everywhere its integral. -/]
theorem condExp_aeSMulInvariants_ae_eq_integral [IsProbabilityMeasure μ] (f : X → E) :
    μ[f | aeSMulInvariants M μ] =ᵐ[μ] fun _ ↦ ∫ y, f y ∂μ := by
  simpa only [average_eq_integral] using condExp_aeSMulInvariants_ae_eq_average M (μ := μ) f

end Ergodic

/-- Up to null sets, the sets invariant under the iterates of a nonsingular map `T` are the strictly
`T`-invariant ones: conditioning on the invariant σ-algebra of the `ℕ`-action of the iterates of `T`
is conditioning on `MeasurableSpace.invariants T`. -/
@[to_additive /-- Up to null sets, the sets invariant under the iterates of a nonsingular map `T`
are the strictly `T`-invariant ones: conditioning on the invariant σ-algebra of the additive
`ℕ`-action of the iterates of `T` is conditioning on `MeasurableSpace.invariants T`. -/]
theorem condExp_aeSMulInvariants_iterateMulAct_ae_eq_condExp_invariants {T : X → X}
    (hT : Measurable T) (hTμ : QuasiMeasurePreserving T μ μ) (f : X → E) :
    μ[f | aeSMulInvariants (IterateMulAct T) μ] =ᵐ[μ] μ[f | MeasurableSpace.invariants T] := by
  refine TauCeti.MeasureTheory.condExp_ae_eq_of_forall_exists_ae_eq
    (invariants_le_aeSMulInvariants_iterateMulAct T) aeSMulInvariants_le fun s hs ↦ ?_
  rw [measurableSet_aeSMulInvariants] at hs
  obtain ⟨t, ht, hts, htT⟩ := hTμ.exists_preimage_eq_of_preimage_ae hT hs.1.nullMeasurableSet
    (by simpa using hs.2 ⟨1⟩)
  exact ⟨t, MeasurableSpace.measurableSet_invariants.2 ⟨ht, htT⟩, hts.symm⟩

end TauCeti
