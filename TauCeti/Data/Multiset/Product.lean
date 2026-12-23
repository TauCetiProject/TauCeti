/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Bind

/-!
# Images of products of multisets

The image of the product `s ×ˢ t` of two multisets under `Prod.map f g` is the product of the
images `s.map f ×ˢ t.map g`, with multiplicities (`Multiset.map_prodMap_product`). This is the
multiset form of `Finset.prodMap_image_product`, without the deduplication of `Finset.image`.
The product of `s` with `k` copies of `b` is `k` copies of `s` paired with `b`
(`Multiset.product_replicate`).
-/

public section

namespace Multiset

variable {α β γ δ : Type*}

/-- The image of a product of multisets under `Prod.map f g` is the product of the images. -/
theorem map_prodMap_product (f : α → γ) (g : β → δ) (s : Multiset α) (t : Multiset β) :
    (s ×ˢ t).map (Prod.map f g) = s.map f ×ˢ t.map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [cons_product, ih]

/-- The product of `s` with `k` copies of `b` is `k` copies of `s` paired with `b`. -/
theorem product_replicate (s : Multiset α) (k : ℕ) (b : β) :
    s ×ˢ replicate k b = k • s.map (·, b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [replicate_succ, product_cons, ih, succ_nsmul']

end Multiset
