/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting a finite subset of a group through the fibres of a map

Let `s` be a finite subset of a group and `g` any map out of the group. If any two elements of
`s` with the same image under `g` have quotient in a finite set `t`, then dividing each fibre of
`g` on `s` by one of its elements maps that fibre injectively into `t`, so
`#s ≤ #t · #(g '' s)`.

Let `S` be a finite subset of a group `A`, and let `f` and `g` be homomorphisms out of `A`. Two
elements of `S` with the same image under `g` have quotient in `(S / S) ∩ ker g`. So `f '' S` is
covered by the right translates of `f '' ((S / S) ∩ ker g)` by the images under `f` of one
representative of each fibre of `g` on `S`, and

`#(f '' S) ≤ #(g '' S) · #(f '' ((S / S) ∩ ker g))`.

The additive form, with `S - S` in place of `S / S`, is obtained by `to_additive`. For additive
quotient maps `f = π_{V'}` and `g = π_V` modulo subspaces `V'` and `V`, this bounds the
number of classes of the differences of `S` lying in `V` from below by `#π_{V'}(S) / #π_V(S)`.

## Main results

* `Finset.card_le_card_mul_card_image_of_div_mem`: the fibre bound `#s ≤ #t · #(s.image g)`.
* `Finset.card_le_card_mul_card_image_of_sub_mem`: its additive form, with differences in place
  of quotients.
* `MonoidHom.ncard_image_le_mul_ncard_image_div_inter_ker`: the inequality above.
* `AddMonoidHom.ncard_image_le_mul_ncard_image_sub_inter_ker`: its additive form.
-/

public section

open Set
open scoped Pointwise

namespace Finset

/-- If any two elements of `s` with the same image under `g` have quotient in `t`, then `s` has at
most `#t * #(s.image g)` elements: dividing a fibre of `g` on `s` by one of its elements maps it
injectively into `t`. -/
@[to_additive card_le_card_mul_card_image_of_sub_mem
/-- If any two elements of `s` with the same image under `g` have difference in `t`, then `s` has
at most `#t * #(s.image g)` elements: subtracting one of its elements from a fibre of `g` on `s`
maps it injectively into `t`. -/]
theorem card_le_card_mul_card_image_of_div_mem {G σ : Type*} [Group G] [DecidableEq σ]
    {s t : Finset G} {g : G → σ} (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x / y ∈ t) :
    #s ≤ #t * #(s.image g) := by
  refine card_le_mul_card_image s #t fun b _ ↦ ?_
  obtain h₀ | ⟨y, hy⟩ := ({x ∈ s | g x = b} : Finset G).eq_empty_or_nonempty
  · simp [h₀]
  rw [mem_filter] at hy
  refine card_le_card_of_injOn (· / y) (fun x hx ↦ ?_) fun x _ z _ hxz ↦ div_left_injective hxz
  rw [mem_coe, mem_filter] at hx
  exact h x hx.1 y hy.1 (hx.2.trans hy.2.symm)

end Finset

namespace MonoidHom

variable {A B C : Type*} [Group A] [MulOneClass B] [MulOneClass C]

/-- The image of a finite set `S` under `f` has at most `#(g '' S) · #(f '' ((S / S) ∩ ker g))`
elements: each element of `S` is a quotient of elements of `S` lying in `ker g` times a
representative of its fibre under `g`. -/
@[to_additive ncard_image_le_mul_ncard_image_sub_inter_ker
/-- The image of a finite set `S` under `f` has at most
`#(g '' S) · #(f '' ((S - S) ∩ ker g))` elements: each element of `S` is a difference of elements
of `S` lying in `ker g` plus a representative of its fibre under `g`. -/]
theorem ncard_image_le_mul_ncard_image_div_inter_ker (f : A →* B) (g : A →* C) {S : Set A}
    (hS : S.Finite) :
    (f '' S).ncard ≤ (g '' S).ncard * (f '' ((S / S) ∩ g.ker)).ncard := by
  have hfin : ((g '' S) ×ˢ (f '' ((S / S) ∩ g.ker))).Finite :=
    (hS.image g).prod (((hS.div hS).inter_of_left _).image f)
  calc (f '' S).ncard
      ≤ ((fun p : C × B ↦ p.2 * f (Function.invFunOn g S p.1)) ''
          ((g '' S) ×ˢ (f '' ((S / S) ∩ g.ker)))).ncard := by
        refine ncard_le_ncard ?_ (hfin.image _)
        rintro _ ⟨s, hs, rfl⟩
        have hex : ∃ r ∈ S, g r = g s := ⟨s, hs, rfl⟩
        set r := Function.invFunOn g S (g s)
        have hker : s / r ∈ g.ker := (g.div_mem_ker_iff).2 (Function.invFunOn_eq hex).symm
        exact ⟨(g s, f (s / r)), ⟨⟨s, hs, rfl⟩, _, ⟨div_mem_div hs (Function.invFunOn_mem hex),
          hker⟩, rfl⟩, (map_mul f _ _).symm.trans (congrArg f (div_mul_cancel _ _))⟩
    _ ≤ ((g '' S) ×ˢ (f '' ((S / S) ∩ g.ker))).ncard := ncard_image_le hfin
    _ = (g '' S).ncard * (f '' ((S / S) ∩ g.ker)).ncard := ncard_prod

end MonoidHom
