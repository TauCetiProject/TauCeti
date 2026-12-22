/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Extension
public import Mathlib.Algebra.Ring.Semireal.Basic

/-! # Ordering formally real fields

The sums of squares in a formally real field form a preordering
(Mathlib's `Subsemiring.IsPreordering.sumSq`), which extends to an ordering. This supplies an
order when deriving polynomial intermediate value from `IsRealClosed`.

## References

Salma Kuhlmann,
[Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
Corollary 3.4.
-/

public section

/-- A formally real field admits a compatible linear order. -/
theorem IsSemireal.exists_linearOrder {K : Type*} [Field K] [IsSemireal K] :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K := by
  obtain ⟨o, ho, _⟩ := (Subsemiring.IsPreordering.sumSq K).exists_linearOrder
  exact ⟨o, ho⟩
