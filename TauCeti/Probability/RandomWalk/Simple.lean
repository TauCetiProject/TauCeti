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

end TauCeti.Probability
