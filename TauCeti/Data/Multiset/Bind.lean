/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind

/-!
# Products of multisets

The image of a product `s ×ˢ t` of multisets under a product map `Prod.map f g` is the product of
the images (`Multiset.prodMap_map_product`), the multiset form of `Finset.prodMap_map_product`.

The product of `s` with `k` copies of `b` is `k` copies of `s` paired with `b`
(`Multiset.product_replicate`).

The image of a dependent product `s.sigma t` is assembled from the images of its slices `t a`
(`Multiset.map_sigma`).
-/

public section

namespace Multiset

/-- The image of `s ×ˢ t` under `Prod.map f g` is the product of the images of `s` and `t`. -/
theorem prodMap_map_product {α β γ δ : Type*} (f : α → γ) (g : β → δ) (s : Multiset α)
    (t : Multiset β) : (s ×ˢ t).map (Prod.map f g) = s.map f ×ˢ t.map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- The product of `s` with `k` copies of `b` is `k` copies of `s` paired with `b`. -/
theorem product_replicate {α β : Type*} (s : Multiset α) (k : ℕ) (b : β) :
    s ×ˢ replicate k b = k • s.map (·, b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [replicate_succ, product_cons, ih, succ_nsmul']

/-- The image of `s.sigma t` under `F` is the sum over `a` in `s` of the images of the slices `t a`
under `F ⟨a, ·⟩`. -/
theorem map_sigma {α γ : Type*} {β : α → Type*} (F : (Σ a, β a) → γ) (s : Multiset α)
    (t : ∀ a, Multiset (β a)) :
    (s.sigma t).map F = s.bind fun a ↦ (t a).map fun b ↦ F ⟨a, b⟩ := by
  simp only [Multiset.sigma, map_bind, map_map, Function.comp_def]

end Multiset
