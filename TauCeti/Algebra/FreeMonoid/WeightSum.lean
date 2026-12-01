/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Weight sums along words in a free monoid

Given a family of weights `α : I → A` into an additive commutative monoid `A`,
`FreeMonoid.weightSum α w` sums `α i` over the letters `i` of a word `w : FreeMonoid I`.

## Main definitions

* `FreeMonoid.weightSum α`: the sum of a weight family `α` along a word in `FreeMonoid I`.

## Main results

* `FreeMonoid.weightSum_one`, `FreeMonoid.weightSum_of_mul`, `FreeMonoid.weightSum_of`, and
  `FreeMonoid.weightSum_mul`: evaluation and additivity of `FreeMonoid.weightSum`.
* `FreeMonoid.map_weightSum`: additive monoid homomorphisms commute with `FreeMonoid.weightSum`.
-/

public section

namespace FreeMonoid

variable {I A : Type*} [AddCommMonoid A] (α : I → A)

/-- The sum of the weights `α` along a word in `FreeMonoid I`. -/
@[expose] def weightSum (w : FreeMonoid I) : A :=
  (FreeMonoid.lift (Multiplicative.ofAdd ∘ α) w).toAdd

/-- The weight sum of the empty word is zero. -/
@[simp] theorem weightSum_one : weightSum α (1 : FreeMonoid I) = 0 := by simp [weightSum]

/-- Prepending a letter adds its weight to the weight sum. -/
theorem weightSum_of_mul (i : I) (w : FreeMonoid I) :
    weightSum α (.of i * w) = α i + weightSum α w := by simp [weightSum]

/-- The weight sum of a single-letter word is its weight `α i`. -/
@[simp] theorem weightSum_of (i : I) : weightSum α (.of i) = α i := by simp [weightSum]

/-- The weight sum is additive under word concatenation. -/
@[simp] theorem weightSum_mul (w w' : FreeMonoid I) :
    weightSum α (w * w') = weightSum α w + weightSum α w' := by simp [weightSum]

/-- An additive monoid homomorphism commutes with taking the weight sum along a word. -/
theorem map_weightSum {B : Type*} [AddCommMonoid B] (f : A →+ B) (w : FreeMonoid I) :
    f (weightSum α w) = weightSum (fun i => f (α i)) w :=
  FreeMonoid.inductionOn' w (by simp) fun i w ih => by simp [ih]

end FreeMonoid
