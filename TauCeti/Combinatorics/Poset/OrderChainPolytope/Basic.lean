/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Preorder.Chain

/-!
# The order polytope and the chain polytope of a poset

For a poset `P`, the *order polytope* `O(P)` is the set of weakly increasing functions
`f : P → ℝ` with values in `[0, 1]`, and the *chain polytope* `C(P)` is the set of nonnegative
functions `g : P → ℝ` whose sum over every finite chain is at most `1` (Stanley, *Two poset
polytopes*, Definitions 1.1 and 2.1). Stanley's transfer map, a bijection between them, is in
`TauCeti.Combinatorics.Poset.OrderChainPolytope.Transfer`.

## Main definitions

* `TauCeti.orderPolytope`: the order polytope `O(P)`.
* `TauCeti.chainPolytope`: the chain polytope `C(P)`.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23.
-/

public section

namespace TauCeti

variable {P : Type*}

/-- The order polytope `O(P)` of a preorder `P`: the weakly increasing functions `P → ℝ` with
values in the unit interval. -/
def orderPolytope [Preorder P] : Set (P → ℝ) :=
  {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f}

theorem orderPolytope_def [Preorder P] :
    (orderPolytope : Set (P → ℝ)) = {f | (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f} := (rfl)

theorem mem_orderPolytope_iff [Preorder P] {f : P → ℝ} :
    f ∈ orderPolytope ↔ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Monotone f := Iff.rfl

/-- The chain polytope `C(P)`: the nonnegative functions `P → ℝ` whose sum over every finite
chain is at most `1`. -/
def chainPolytope [LE P] : Set (P → ℝ) :=
  {g | (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1}

theorem chainPolytope_def [LE P] :
    (chainPolytope : Set (P → ℝ)) =
      {g | (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1} :=
  (rfl)

theorem mem_chainPolytope_iff [LE P] {g : P → ℝ} :
    g ∈ chainPolytope ↔
      (∀ x, 0 ≤ g x) ∧ ∀ s : Finset P, IsChain (· ≤ ·) (s : Set P) → ∑ x ∈ s, g x ≤ 1 :=
  Iff.rfl

end TauCeti
