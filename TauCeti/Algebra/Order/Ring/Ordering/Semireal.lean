/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Extension
public import Mathlib.Algebra.Ring.Semireal.Basic

/-! # Orderings of semireal rings

The sums of squares in a semireal commutative ring form a preordering
(Mathlib's `Subsemiring.IsPreordering.sumSq`), which extends to an ordering. So a commutative ring
has an ordering exactly when it is semireal (`TauCeti.isSemireal_iff_exists_isOrdering`), and a
formally real field admits a compatible linear order (`IsSemireal.exists_linearOrder`). The latter
supplies an order when deriving polynomial intermediate value from `IsRealClosed`.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Theorem 4.3.7,
  p. 89.
* Salma Kuhlmann,
  [Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
  Corollary 3.4.
-/

public section

/-- A commutative ring has an ordering exactly when it is semireal, that is, when `-1` is not a
sum of squares. This is the ordering counterpart of Mathlib's
`isSemireal_iff_exists_isPreordering`. -/
theorem TauCeti.isSemireal_iff_exists_isOrdering {A : Type*} [CommRing A] :
    IsSemireal A ↔ ∃ P : Subsemiring A, P.IsOrdering where
  mp _ :=
    let ⟨Q, _, hQ⟩ := (Subsemiring.IsPreordering.sumSq A).exists_le_isOrdering
    ⟨Q, hQ⟩
  mpr | ⟨_, hP⟩ => hP.isPreordering.isSemireal

/-- A formally real field admits a compatible linear order. -/
theorem IsSemireal.exists_linearOrder {K : Type*} [Field K] [IsSemireal K] :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K := by
  obtain ⟨o, ho, _⟩ := (Subsemiring.IsPreordering.sumSq K).exists_linearOrder
  exact ⟨o, ho⟩
