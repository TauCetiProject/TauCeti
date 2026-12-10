/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Int

/-!
# Simple random walks

`IsSimpleRandomWalk` requires mutual independence and the fair-sign law `signLaw`
for integer steps. `IsSimpleRandomWalk.hasLaw_steps_fin` gives the joint law of the first
`n` steps using Mathlib's `iIndepFun.hasLaw_pi`.
`IsSimpleRandomWalk.neg` and `IsSimpleRandomWalk.precomp` say that negated steps and steps
taken along an injective reindexing again drive a simple random walk, and
`IsSimpleRandomWalk.ae_eq_one_or_eq_neg_one` says that each step is almost surely `1` or `-1`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The integer steps `ξ` drive a simple random walk under `P` if they are mutually independent
and each has law `signLaw`. -/
structure IsSimpleRandomWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Ω → ℤ) : Prop where
  hasLaw : ∀ i, HasLaw (ξ i) signLaw P
  indep : iIndepFun ξ P

/-- Under `P`, the first `n` steps of a simple random walk form an almost everywhere measurable
vector with law `Measure.pi (fun _ : Fin n ↦ signLaw)`. -/
theorem IsSimpleRandomWalk.hasLaw_steps_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ ξ i ω) (Measure.pi (fun _ : Fin n ↦ signLaw)) P := by
  have hindep : iIndepFun (fun (i : Fin n) ↦ ξ i) P :=
    h.indep.precomp Fin.val_injective
  exact hindep.hasLaw_pi (fun i ↦ h.hasLaw i)

namespace IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The negated steps of a simple random walk drive a simple random walk. -/
theorem neg (h : IsSimpleRandomWalk P ξ) : IsSimpleRandomWalk P (-ξ) where
  -- The step `(-ξ) i` is the composition of `ξ i` with `fun x ↦ -x` by `Pi.neg_apply`.
  hasLaw i := HasLaw.comp (Y := fun x : ℤ ↦ -x)
    { aemeasurable := measurable_neg.aemeasurable, map_eq := signLaw_map_neg } (h.hasLaw i)
  indep := h.indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg

/-- The steps of a simple random walk taken along an injective reindexing drive a simple random
walk. -/
theorem precomp (h : IsSimpleRandomWalk P ξ) {f : ℕ → ℕ} (hf : f.Injective) :
    IsSimpleRandomWalk P fun i ↦ ξ (f i) where
  hasLaw i := h.hasLaw (f i)
  indep := h.indep.precomp hf

/-- Almost surely, each step of a simple random walk is `1` or `-1`. -/
theorem ae_eq_one_or_eq_neg_one (h : IsSimpleRandomWalk P ξ) (i : ℕ) :
    ∀ᵐ ω ∂P, ξ i ω = 1 ∨ ξ i ω = -1 := by
  rw [(h.hasLaw i).ae_iff (p := fun x ↦ x = 1 ∨ x = -1) .of_discrete, ae_iff, signLaw_apply]
  simp

end IsSimpleRandomWalk

end TauCeti.Probability
