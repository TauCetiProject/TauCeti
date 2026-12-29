/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Products along filtered lists

Entries whose image is `1` can be removed from a list without changing the product of the images, in
any monoid (`List.prod_map_filter_of_ne`, `List.sum_map_filter_of_ne`). This is the analogue for
lists of `Finset.prod_filter_of_ne`.
-/

public section

namespace List

/-- If `p` holds for all entries of a list whose image under `f` is not `1`, then the product of the
images of the entries which satisfy `p` is the product of the images of all entries. -/
@[to_additive
/-- If `p` holds for all entries of a list whose image under `f` is not `0`, then the sum of the
images of the entries which satisfy `p` is the sum of the images of all entries. -/]
theorem prod_map_filter_of_ne {α M : Type*} [MulOneClass M] {p : α → Prop} [DecidablePred p]
    {f : α → M} {l : List α} (h : ∀ a ∈ l, f a ≠ 1 → p a) :
    ((l.filter p).map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun b hb ↦ h b (mem_cons_of_mem a hb)
    by_cases ha : p a
    · simp [ha, ih]
    · simp [ha, ih, not_not.1 (mt (h a mem_cons_self) ha)]

end List
