/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.InfPivot
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.IntervalCover

/-!
# Unions of overlapping intervals

An interval cover of a finite meet semilattice induces a strong inner anodyne
inclusion into its nerve provided it contains a monotone chain of intervals
covering all vertices, with consecutive intervals intersecting. Other intervals
may be added freely, even when the original cover no longer has a linear indexing.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemmas 6.5 and 6.6.
-/

open SSet

universe u v w

namespace CategoryTheory.nerve

variable {P : Type u} [SemilatticeInf P] [Finite P]
  {I : Type v} [LinearOrder I] [Finite I] {l r : I → P}

/-- Intervals admitting a monotone, consecutively overlapping subcover. Each member
of the subcover need only be contained in one of the given intervals. -/
public theorem strongInnerAnodyneExtensions_intervalCover_of_subcover
    {J : Type w} {a b : J → P} (hl : Monotone l) (hr : Monotone r)
    (hcross : ∀ i j, i ⋖ j → l j ≤ r i) (hcover : ∀ x, ∃ i, l i ≤ x ∧ x ≤ r i)
    (hsub : ∀ i, ∃ j, a j ≤ l i ∧ r i ≤ b j) :
    strongInnerAnodyneExtensions (intervalCover a b).ι := by
  have h : ∀ x y, (∃ i, l i ≤ x ∧ y ≤ r i) → ∃ j, a j ≤ x ∧ y ≤ b j := by
    rintro x y ⟨i, h₀, h₁⟩
    obtain ⟨j, hj, hj'⟩ := hsub i
    exact ⟨j, hj.trans h₀, h₁.trans hj'⟩
  refine strongInnerAnodyneExtensions_of_infPivot (fun x y => ∃ j, a j ≤ x ∧ y ≤ b j)
    mem_intervalCover_iff (fun x => h x x (hcover x)) ?_
  exact fun x y hxy hn =>
    exists_inf_pivot_of_intervalCover_of_covBy hl hr hcross hcover hxy (mt (h x y) hn)

/-- A monotone, consecutively overlapping chain of intervals covering all vertices. -/
public theorem strongInnerAnodyneExtensions_intervalCover
    (hl : Monotone l) (hr : Monotone r)
    (hcross : ∀ i j, i ⋖ j → l j ≤ r i) (hcover : ∀ x, ∃ i, l i ≤ x ∧ x ≤ r i) :
    strongInnerAnodyneExtensions (intervalCover l r).ι :=
  strongInnerAnodyneExtensions_intervalCover_of_subcover hl hr hcross hcover
    fun i => ⟨i, le_rfl, le_rfl⟩

end CategoryTheory.nerve
