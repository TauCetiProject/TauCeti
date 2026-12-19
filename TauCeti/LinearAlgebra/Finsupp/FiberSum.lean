/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators

/-!
# Weighted pullback and fiber sums of functions

Let `r : X → Y` be a map and let `d : X → ℕ` be a weight on `X`.
The weighted pullback of `x : Y → M` along `r` is the function `a ↦ d a • x (r a)`.
The fiber sum of `y : X → M` along `r` is the function `b ↦ ∑ a ∈ r⁻¹ {b}, y a`.
If the weights add up to the same natural number `n` on every fiber of `r`,
the fiber sum of the weighted pullback of `x` equals `n • x`.

## Main definitions

* `TauCeti.weightedPullback`: the weighted pullback of a function along `r`.
* `TauCeti.fiberSum`: the sum of a function over the fibers of `r`.

## Main results

* `TauCeti.weightedPullback_apply`: the value of the weighted pullback at a point.
* `TauCeti.fiberSum_apply`: the value of the fiber sum at a point.
* `TauCeti.fiberSum_weightedPullback`: the fiber sum of the weighted pullback is `n • x`.
-/

public section

namespace TauCeti

variable {X Y M : Type*}

/-- The weighted pullback of `x : Y → M` along `r : X → Y` with weight `d : X → ℕ` is
the function `a ↦ d a • x (r a)`. -/
def weightedPullback [AddCommMonoid M] (r : X → Y) (d : X → ℕ) (x : Y → M) : X → M :=
  fun a ↦ d a • x (r a)

/-- The fiber sum of `y : X → M` along `r : X → Y` is the function
`b ↦ ∑ a ∈ r⁻¹ {b}, y a`. -/
def fiberSum [Fintype X] [DecidableEq Y] [AddCommMonoid M] (r : X → Y) (y : X → M) :
    Y → M :=
  fun b ↦ ∑ a ∈ Finset.filter (fun a ↦ r a = b) Finset.univ, y a

/-- The weighted pullback takes the value `d a • x (r a)` at `a`. -/
@[simp]
theorem weightedPullback_apply [AddCommMonoid M] (r : X → Y) (d : X → ℕ) (x : Y → M)
    (a : X) :
    weightedPullback r d x a = d a • x (r a) :=
  -- The value holds by the definition of `weightedPullback`.
  (rfl)

/-- The fiber sum takes at `b` the sum of `y` over the fiber of `r` above `b`. -/
@[simp]
theorem fiberSum_apply [Fintype X] [DecidableEq Y] [AddCommMonoid M] (r : X → Y)
    (y : X → M) (b : Y) :
    fiberSum r y b = ∑ a ∈ Finset.filter (fun a ↦ r a = b) Finset.univ, y a :=
  -- The value holds by the definition of `fiberSum`.
  (rfl)

/-- **The fiber sum of a weighted pullback.** If the weights add up to `n` on every fiber
of `r`, then the fiber sum of the weighted pullback of `x` is `n • x`. -/
theorem fiberSum_weightedPullback [Fintype X] [DecidableEq Y] [AddCommMonoid M]
    (r : X → Y) (d : X → ℕ) (n : ℕ)
    (hd : ∀ b : Y, ∑ a ∈ Finset.filter (fun a ↦ r a = b) Finset.univ, d a = n)
    (x : Y → M) :
    fiberSum r (weightedPullback r d x) = n • x := by
  funext b
  simp only [fiberSum_apply, weightedPullback_apply, Pi.smul_apply]
  rw [← hd b, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

end TauCeti
