/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.CategoryTheory.ConcreteCategory.ChainInduction

/-!
# Injectivity and surjectivity by downward Zorn induction for abelian groups

The criteria of `TauCeti.CategoryTheory.ConcreteCategory.ChainInduction` for a natural
transformation `π : G ⟶ K` between functors `α ⥤ AddCommGrpCat` on a preorder, with equality of
two elements expressed as vanishing of their difference. Suppose that every nonempty chain `c` of
`α` has an upper bound `t` such that an element of a stage of `c` vanishing at `t` already
vanishes at a later stage of `c` (for `G` in the injective half, for `K` in the surjective half),
and, in the surjective half, every element of `G.obj t` comes from a stage of `c`. Then:

* every `π.app a` is injective, provided that an element of the kernel of `π.app a` that vanishes
  in `G.obj b` for every `b > a` is zero;
* every `π.app a` is surjective, provided that an element of `K.obj a` lifts along `π.app a` as
  soon as its image in `K.obj b` lifts along `π.app b` for every `b > a`.

## Main results

* `CategoryTheory.NatTrans.app_injective_of_isChain_of_map_eq_zero`: the injective half.
* `CategoryTheory.NatTrans.app_surjective_of_isChain_of_map_eq_zero`: the surjective half.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.Variety.injective_of_isFilteredColimit_of_map_eq_zero` and
`New.Variety.surjective_of_isFilteredColimit_of_exists_lift` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean`.

Ports the approach of @weiwensangsang,
[Tau Ceti PR #47828](https://github.com/TauCetiProject/TauCeti/pull/47828).
-/

public section

namespace CategoryTheory.NatTrans

variable {α : Type*} [Preorder α] {G K : α ⥤ AddCommGrpCat} (π : G ⟶ K)

/-- Downward induction for abelian groups, injective half. Suppose every nonempty chain `c` has an
upper bound `t` such that any element of `G.obj z` (`z ∈ c`) vanishing in `G.obj t` already
vanishes in some `G.obj b` with `b ∈ c` and `z ≤ b`. If every element of the kernel of `π.app a`
that vanishes in `G.obj b` for all `b > a` is zero, then every `π.app a` is injective. -/
theorem app_injective_of_isChain_of_map_eq_zero
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        ∀ z (hz : z ∈ c) (x : G.obj z), G.map (homOfLE (ht z hz)) x = 0 →
          ∃ b ∈ c, ∃ hzb : z ≤ b, G.map (homOfLE hzb) x = 0)
    (h_step : ∀ (a : α) (x : G.obj a), π.app a x = 0 →
      (∀ (b : α) (hab : a < b), G.map (homOfLE hab.le) x = 0) → x = 0)
    (a : α) : Function.Injective (π.app a) :=
  π.app_injective_of_isChain
    (fun c hch hne ↦ by
      obtain ⟨t, ht, hker⟩ := h_colim c hch hne
      refine ⟨t, ht, fun z hz x y h ↦ ?_⟩
      simpa only [map_sub, sub_eq_zero] using hker z hz (x - y) (by rw [map_sub, h, sub_self]))
    (fun a x y h h' ↦ sub_eq_zero.1 <| h_step a (x - y) (by rw [map_sub, h, sub_self])
      fun b hab ↦ by rw [map_sub, h' b hab, sub_self]) a

/-- Downward induction for abelian groups, surjective half. Suppose every nonempty chain `c` has
an upper bound `t` such that every element of `G.obj t` comes from some `G.obj b` with `b ∈ c`,
and every element of `K.obj b` (`b ∈ c`) vanishing in `K.obj t` already vanishes in some
`K.obj d` with `d ∈ c` and `b ≤ d`. If every `y : K.obj a` whose images in `K.obj b` lift along
`π.app b` for all `b > a` itself lifts along `π.app a`, then every `π.app a` is surjective. -/
theorem app_surjective_of_isChain_of_map_eq_zero
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        (∀ x₀ : G.obj t, ∃ b, ∃ hb : b ∈ c, ∃ x : G.obj b, G.map (homOfLE (ht b hb)) x = x₀) ∧
        ∀ b (hb : b ∈ c) (y : K.obj b), K.map (homOfLE (ht b hb)) y = 0 →
          ∃ d ∈ c, ∃ hbd : b ≤ d, K.map (homOfLE hbd) y = 0)
    (h_step : ∀ (a : α) (y : K.obj a),
      (∀ (b : α) (hab : a < b), ∃ x : G.obj b, π.app b x = K.map (homOfLE hab.le) y) →
      ∃ x : G.obj a, π.app a x = y)
    (a : α) : Function.Surjective (π.app a) :=
  π.app_surjective_of_isChain
    (fun c hch hne ↦ by
      obtain ⟨t, ht, hsurj, hker⟩ := h_colim c hch hne
      refine ⟨t, ht, hsurj, fun b hb y y' h ↦ ?_⟩
      simpa only [map_sub, sub_eq_zero] using hker b hb (y - y') (by rw [map_sub, h, sub_self]))
    h_step a

end CategoryTheory.NatTrans
