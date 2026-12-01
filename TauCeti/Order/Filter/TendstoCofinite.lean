/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.TendstoCofinite

/-!
# Products of maps with finite fibers

A product `Prod.map f g` of maps with finite fibers has finite fibers: its fiber over `(x, y)` is
the product of the fiber of `f` over `x` and the fiber of `g` over `y`. In particular
`Prod.map e id` has finite fibers when `e` does, so renaming along `e` extends to pairs.
-/

public section

namespace Filter.TendstoCofinite

/-- A product of maps with finite fibers has finite fibers: the fiber over `(x, y)` is the product
of the fibers over `x` and over `y`. -/
instance prodMap {α β γ δ : Type*} (f : α → β) (g : γ → δ) [TendstoCofinite f]
    [TendstoCofinite g] : TendstoCofinite (Prod.map f g) := by
  refine (tendstoCofinite_iff_finite_preimage_singleton _).2 fun y ↦ ?_
  have h : Prod.map f g ⁻¹' {y} = (f ⁻¹' {y.1}) ×ˢ (g ⁻¹' {y.2}) := by
    ext t
    simp [Prod.ext_iff]
  rw [h]
  exact (finite_preimage_singleton f y.1).prod (finite_preimage_singleton g y.2)

end Filter.TendstoCofinite
