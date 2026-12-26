/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Weight

/-!
# Weights given by the coordinate vectors

Give the variable `i` the weight `f (single i 1)`, the image of the `i`-th coordinate vector of
`σ → G` under an additive map `f`. Then the weight of an exponent vector `d : σ →₀ ℕ` is the image
under `f` of `d` itself, read as a function `σ → G` (`Finsupp.weight_map_single_one`).

For `f` the projection onto a quotient of `σ → G`, such as `ℤ^σ / ℤ·(1, …, 1)` or
`(ℤ/n)^σ / ℤ/n·(1, …, 1)`, this computes the weight of a monomial as the class of its exponent
vector.
-/

public section

namespace Finsupp

/-- For the weights `f (single i 1)` of the variables, the weight of `d` is the image under `f`
of `d` read as a function `σ → G`. -/
theorem weight_map_single_one {σ G M : Type*} [AddCommMonoidWithOne G] [AddCommMonoid M]
    (f : (σ → G) →+ M) (d : σ →₀ ℕ) :
    weight (fun i ↦ f (single i (1 : G))) d = f fun i ↦ (d i : G) := by
  have h : weight (fun i ↦ ⇑(single i (1 : G))) d = fun i ↦ (d i : G) := by
    ext j
    classical
    simp +contextual [weight_apply, Finsupp.sum, Finset.sum_apply, single_apply]
  rw [← h, ← weight_comp]
  rfl

end Finsupp
