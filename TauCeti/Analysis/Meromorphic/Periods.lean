/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Periods
public import TauCeti.Analysis.Meromorphic.Identity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Periods of meromorphic functions

The periods of a meromorphic function on `ℝ` or `ℂ` that is not constant off a discrete set form
a discrete subgroup. If nonzero periods `pₙ` tend to `0`, then near a point `z₀` where `f` is
analytic the function `f - f z₀` vanishes at the points `z₀ + pₙ`, so it vanishes near `z₀` by
the principle of isolated zeros, and `f` is constant off a discrete set by the identity theorem.

## Main results

* `Meromorphic.discreteTopology_periods`: the periods of a meromorphic function on `ℝ` or `ℂ`
  that is not constant off a discrete set form a discrete subgroup.

## References

* E. Freitag and R. Busam, *Complex Analysis*, 2nd ed., Universitext, Springer, 2009, Appendix
  to V.1, p. 259.
* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, London Mathematical Society Student
  Texts 67, Cambridge University Press, 2006, Lemmas 3.1 and 3.2, p. 63.
-/

public section

open Filter
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}

/-- **Discreteness of the periods.** The periods of a meromorphic function on `ℝ` or `ℂ` that is
not constant off a discrete set form a discrete subgroup. -/
theorem Meromorphic.discreteTopology_periods (hf : Meromorphic f)
    (hc : ¬ ∃ c : E, f =ᶠ[codiscrete 𝕜] fun _ ↦ c) : DiscreteTopology (Function.periods f) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  by_contra! hsmall
  -- A point `z₀` where `f` is analytic.
  have han : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), AnalyticAt 𝕜 f z := by
    simpa only [Set.sdiff_eq, Set.univ_inter] using
      (meromorphicOn_univ.2 hf).eventually_analyticAt (Set.mem_univ 0)
  obtain ⟨z₀, hz₀⟩ := han.exists
  refine hc ⟨f z₀, hf.eventuallyEq_codiscrete_const (z₀ := z₀) ?_⟩
  have hg : AnalyticAt 𝕜 (fun z ↦ f z - f z₀) z₀ := hz₀.sub analyticAt_const
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact (h.filter_mono nhdsWithin_le_nhds).mono fun z hz ↦ sub_eq_zero.1 hz
  · -- A small nonzero period `p` gives a zero `z₀ + p` of `f - f z₀` close to `z₀`.
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    obtain ⟨p, hpε, hp0⟩ := hsmall ε hε
    have hp : (p : 𝕜) ≠ 0 := fun h0 ↦ hp0 (Subtype.ext h0)
    refine (hball (y := z₀ + p) ?_ (by simpa using hp) ?_).elim
    · rwa [dist_self_add_left, ← dist_zero_right]
    · rw [Function.mem_periods.mp p.property z₀, sub_self]
