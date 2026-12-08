/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.RCLike
public import TauCeti.Algebra.Group.Periods
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Periods of meromorphic functions

The periods of a meromorphic function on `ℝ` or `ℂ` that is not constant off a discrete set form
a discrete subgroup. If nonzero periods `pₙ` tend to `0`, then near a point `z₀` where `f` is
analytic the function `f - f z₀` vanishes at the points `z₀ + pₙ`, so it vanishes near `z₀` by
the principle of isolated zeros, and `f` is constant off a discrete set by the identity theorem.

## Main results

* `Meromorphic.eventuallyEq_codiscrete_const`: a meromorphic function on `ℝ` or `ℂ` that is
  constant on a punctured neighbourhood of one point is constant off a discrete set.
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

/-- A meromorphic function on `ℝ` or `ℂ` that is equal to `c` on a punctured neighbourhood of
one point is equal to `c` off a discrete set. -/
theorem Meromorphic.eventuallyEq_codiscrete_const {c : E} {z₀ : 𝕜} (hf : Meromorphic f)
    (h : ∀ᶠ z in 𝓝[≠] z₀, f z = c) : f =ᶠ[codiscrete 𝕜] fun _ ↦ c := by
  have h0 := (hf.sub (Meromorphic.const c)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.1
    ⟨z₀, meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz ↦ by rw [Pi.sub_apply, hz, sub_self])⟩
  filter_upwards [h0] with z hz
  exact sub_eq_zero.1 hz

/-- **Discreteness of the periods.** The periods of a meromorphic function on `ℝ` or `ℂ` that is
not constant off a discrete set form a discrete subgroup. -/
theorem Meromorphic.discreteTopology_periods [CompleteSpace E] (hf : Meromorphic f)
    (hc : ¬ ∃ c : E, f =ᶠ[codiscrete 𝕜] fun _ ↦ c) : DiscreteTopology (Function.periods f) := by
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  by_contra! hsmall
  -- A point `z₀` where `f` is analytic.
  obtain ⟨z₀, hz₀⟩ := (hf 0).eventually_analyticAt.exists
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
    · rw [p.property z₀, sub_self]
