/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic
import Mathlib.Data.Rat.BigOperators

/-!
# Optimal fractional colourings

The fractional chromatic number `χ_f(G)` of a finite graph, defined as the infimum of the total
weights of the fractional colourings, is a minimum, and it is attained at a fractional colouring
with rational weights. The fractional colourings of `G` restrict to the fractional covers of the
family of its cocliques, with the same total weight, and for that family the linear program has a
rational optimum (`TauCeti.exists_isFractionalCover_ratCast_sum_mul_le`).

## Main results

* `SimpleGraph.exists_isFractionalColoring_sum_eq`: some fractional colouring with rational
  weights has total weight `χ_f(G)`.
* `SimpleGraph.isLeast_fractionalChromaticNumber`: `χ_f(G)` is the least total weight of a
  fractional colouring.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer GTM 207 (2001), Theorem 7.3.2,
  p. 138.
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

variable (G) in
/-- **Rational optimal fractional colourings** (Godsil–Royle, Theorem 7.3.2). The fractional
chromatic number of a finite graph is attained, at a fractional colouring with rational
weights. -/
theorem exists_isFractionalColoring_sum_eq :
    ∃ w, G.IsFractionalColoring w ∧ (∀ s, ∃ q : ℚ, w s = q) ∧
      ∑ s, w s = G.fractionalChromaticNumber := by
  classical
  obtain ⟨x, hx, hmin⟩ := exists_isFractionalCover_ratCast_sum_mul_le
    (fun s : {s : Finset V // G.IsIndepSet (s : Set V)} ↦ (s : Finset V))
    (c := fun _ ↦ 1) fun _ ↦ zero_le_one
  -- The optimal cover of the cocliques gives a colouring, since every singleton is a coclique.
  have hcover (v : V) : 1 ≤ ∑ s : {s : Finset V // G.IsIndepSet (s : Set V)} with v ∈ s.val,
      (x s : ℝ) := hx.one_le_sum ⟨{v}, by simp⟩ v (mem_singleton_self v)
  have hw := isFractionalColoring_sum_fiber_of_cover (G := G) Subtype.val (fun s ↦ (x s : ℝ))
    hx.nonneg (fun s _ ↦ s.property) hcover
  have hsum := sum_fiberwise univ
    (Subtype.val : {s : Finset V // G.IsIndepSet (s : Set V)} → Finset V) fun s ↦ (x s : ℝ)
  refine ⟨_, hw, fun s ↦ ⟨∑ i with i.val = s, x i, ?_⟩, ?_⟩
  · rw [Rat.cast_sum]
  refine le_antisymm (le_fractionalChromaticNumber fun w' hw' ↦ ?_)
    (fractionalChromaticNumber_le_sum hw)
  rw [hsum]
  have hle := hmin _ hw'.isFractionalCover_isIndepSet
  have hrestrict := hw'.sum_isIndepSet_filter fun _ ↦ True
  simp only [Rat.cast_one, one_mul] at hle
  simp only [filter_true] at hrestrict
  exact hle.trans_eq hrestrict

variable (G) in
/-- The fractional chromatic number of a finite graph is the least total weight of a fractional
colouring. -/
theorem isLeast_fractionalChromaticNumber :
    IsLeast {t | ∃ w, G.IsFractionalColoring w ∧ ∑ s, w s = t} G.fractionalChromaticNumber := by
  obtain ⟨w, hw, -, hsum⟩ := G.exists_isFractionalColoring_sum_eq
  exact ⟨⟨w, hw, hsum⟩, by rintro _ ⟨w, hw, rfl⟩; exact fractionalChromaticNumber_le_sum hw⟩

end SimpleGraph
