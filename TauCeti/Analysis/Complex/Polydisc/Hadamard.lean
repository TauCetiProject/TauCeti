/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Hadamard
public import TauCeti.Analysis.Complex.Polydisc.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Holomorphic Hadamard division on polydiscs

Open polydiscs are star-convex, so the global Hadamard lemma from
`TauCeti.Analysis.Analytic.Hadamard` gives coordinate division on them.
`TauCeti.exists_analyticOnNhd_polydisc_sub_eq_sum` expresses `f z - f a` as a sum of
coordinate differences multiplied by analytic cofactors, with their values at the centre
fixed by the derivative. No positivity restriction on the radii is required.

## References

* Olivier Benoist, *Stein spaces and Stein algebras*, arXiv:2410.05521, Theorem 3.1.
* Hans Grauert and Reinhold Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter V, §7.
-/

public section

open Metric Set

namespace TauCeti

/-- Every open polydisc `TauCeti.polydisc a r` is star-convex with respect to its centre `a` (it is
convex and contains `a` when all radii are positive, and empty when some radius is nonpositive). -/
theorem starConvex_polydisc {ι : Type*} [Finite ι] (a : ι → ℂ) (r : ι → ℝ) :
    StarConvex ℝ a (polydisc a r) := by
  by_cases hr : ∃ i, r i ≤ 0
  · rw [polydisc_eq_bot_iff.2 hr, TopologicalSpace.Opens.coe_bot]
    exact starConvex_empty a
  · push Not at hr
    rw [coe_polydisc]
    exact (convex_pi fun i _ ↦ convex_ball (a i) (r i)).starConvex fun i _ ↦ mem_ball_self (hr i)

/-- **Holomorphic Hadamard division on a polydisc.** For `f : (ι → ℂ) → ℂ` analytic on an open
polydisc `TauCeti.polydisc a r`, there exist analytic functions `g j` on `polydisc a r` with
`g j a = fderiv ℂ f a (Pi.single j 1)` such that `f z - f a = ∑ j, (z j - a j) * g j z` for every
`z ∈ polydisc a r`. No positivity assumption on `r` is needed. -/
theorem exists_analyticOnNhd_polydisc_sub_eq_sum {ι : Type*} [Fintype ι] {a : ι → ℂ} {r : ι → ℝ}
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc a r)) :
    ∃ g : ι → (ι → ℂ) → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) (polydisc a r)) ∧
      (∀ [DecidableEq ι] (j : ι), g j a = fderiv ℂ f a (Pi.single j 1)) ∧
      ∀ z ∈ polydisc a r, f z - f a = ∑ j, (z j - a j) * g j z :=
  (starConvex_polydisc a r).exists_analyticOnNhd_sub_eq_sum hf

end TauCeti
