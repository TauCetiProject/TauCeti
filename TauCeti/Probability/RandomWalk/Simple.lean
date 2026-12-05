/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Int
public import TauCeti.Probability.IndependentSeries.PartialSum

/-!
# Simple random walks

The position after `n` steps is `partialSum ξ n`, starting from zero. For integer steps,
`IsSimpleRandomWalk` requires mutual independence and the fair-sign law `signLaw`.
`IsSimpleRandomWalk.map_steps_fin_eq_pi_signLaw` gives the joint law of the first `n` steps
using Mathlib's `iIndepFun.hasLaw_pi`.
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

/-- The joint law of the first `n` steps of a simple random walk is the product of `n` copies
of `signLaw`. -/
theorem IsSimpleRandomWalk.hasLaw_steps_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ ξ i ω) (Measure.pi (fun _ : Fin n ↦ signLaw)) P := by
  have hindep : iIndepFun (fun (i : Fin n) ↦ ξ i) P :=
    h.indep.precomp Fin.val_injective
  exact hindep.hasLaw_pi (fun i ↦ h.hasLaw i)

/-- The joint law of the first `n` steps of a simple random walk is the product of `n` copies
of `signLaw`. -/
theorem IsSimpleRandomWalk.map_steps_fin_eq_pi_signLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P.map (fun ω (i : Fin n) ↦ ξ i ω) = Measure.pi (fun _ : Fin n ↦ signLaw) :=
  (h.hasLaw_steps_fin n).map_eq

end TauCeti.Probability
