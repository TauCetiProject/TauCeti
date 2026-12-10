/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Preorder.Chain

import TauCeti.Order.Zorn

/-!
# Injectivity and surjectivity by downward Zorn induction

For `π : G ⟶ K` between functors `α ⥤ AddCommGrpCat` on a preorder that satisfy the elementwise
filtered-colimit properties at an upper bound of each nonempty chain, every `π.app a` is injective
(surjective) once it is so at `a` whenever it is so above `a`, by
`TauCeti.forall_gt_of_isChain_counterexample`.

## Main results

* `TauCeti.AddCommGrpCat.injective_app_of_isChain`: the injective half.
* `TauCeti.AddCommGrpCat.surjective_app_of_isChain`: the surjective half.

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

open CategoryTheory

namespace TauCeti.AddCommGrpCat

variable {α : Type*} [Preorder α] {G K : α ⥤ _root_.AddCommGrpCat} (π : G ⟶ K)

private lemma map_map (F : α ⥤ _root_.AddCommGrpCat) {a b c : α} (hab : a ≤ b) (hbc : b ≤ c)
    (x : F.obj a) :
    F.map (homOfLE hbc) (F.map (homOfLE hab) x) = F.map (homOfLE (hab.trans hbc)) x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

/-- Downward induction, injective half. Suppose every nonempty chain `c` has an upper bound `t`
such that any element of `G.obj z` (`z ∈ c`) vanishing in `G.obj t` already vanishes in some
`G.obj b` with `b ∈ c` and `z ≤ b`. If every element of the kernel of `π.app a` that vanishes in
`G.obj b` for all `b > a` is zero, then every `π.app a` is injective. -/
theorem injective_app_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        ∀ z (hz : z ∈ c) (x : G.obj z), G.map (homOfLE (ht z hz)) x = 0 →
          ∃ b ∈ c, ∃ hzb : z ≤ b, G.map (homOfLE hzb) x = 0)
    (h_step : ∀ (a : α) (x : G.obj a), π.app a x = 0 →
      (∀ (b : α) (hab : a < b), G.map (homOfLE hab.le) x = 0) → x = 0)
    (a : α) : Function.Injective (π.app a) := by
  refine (injective_iff_map_eq_zero (π.app a).hom).mpr fun x hx ↦ h_step a x hx fun b hab ↦ ?_
  refine forall_gt_of_isChain_counterexample
    (P := fun b ↦ ∀ h : a < b, G.map (homOfLE h.le) x = 0) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, hker⟩ := h_colim c hch ⟨z, hz⟩
    have haz := (hc hz).1
    have hat := haz.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun h0 ↦ ?_⟩, ht⟩
    obtain ⟨d, hd, _, hd0⟩ :=
      hker z hz (G.map (homOfLE haz.le) x) (by rw [map_map]; exact h0 hat)
    exact (hc hd).2 fun _ ↦ by rwa [map_map] at hd0
  · intro m ham hm _
    refine h_step m _ (by rw [NatTrans.naturality_apply, hx, map_zero]) fun b hmb ↦ ?_
    rw [map_map]
    exact hm b hmb (ham.trans hmb)

/-- Downward induction, surjective half. Suppose every nonempty chain `c` has an upper bound `t`
such that every element of `G.obj t` comes from some `G.obj b` with `b ∈ c`, and every element
of `K.obj b` (`b ∈ c`) vanishing in `K.obj t` already vanishes in some `K.obj d` with `d ∈ c`
and `b ≤ d`. If every `y : K.obj a` whose images in `K.obj b` lift along `π.app b` for all
`b > a` itself lifts along `π.app a`, then every `π.app a` is surjective. -/
theorem surjective_app_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        (∀ x₀ : G.obj t, ∃ b, ∃ hb : b ∈ c, ∃ x : G.obj b, G.map (homOfLE (ht b hb)) x = x₀) ∧
        ∀ b (hb : b ∈ c) (y : K.obj b), K.map (homOfLE (ht b hb)) y = 0 →
          ∃ d ∈ c, ∃ hbd : b ≤ d, K.map (homOfLE hbd) y = 0)
    (h_step : ∀ (a : α) (y : K.obj a),
      (∀ (b : α) (hab : a < b), ∃ x : G.obj b, π.app b x = K.map (homOfLE hab.le) y) →
      ∃ x : G.obj a, π.app a x = y)
    (a : α) : Function.Surjective (π.app a) := by
  refine fun y ↦ h_step a y fun b hab ↦ ?_
  refine forall_gt_of_isChain_counterexample
    (P := fun b ↦ ∀ h : a < b, ∃ x, π.app b x = K.map (homOfLE h.le) y) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, hsurj, hker⟩ := h_colim c hch ⟨z, hz⟩
    have hat := (hc hz).1.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun hlift ↦ ?_⟩, ht⟩
    obtain ⟨x₀, hx₀⟩ := hlift hat
    obtain ⟨b, hb, x, rfl⟩ := hsurj x₀
    have hab := (hc hb).1
    obtain ⟨d, hd, hbd, h0⟩ := hker b hb (π.app b x - K.map (homOfLE hab.le) y)
      (by rw [map_sub, map_map, ← NatTrans.naturality_apply, hx₀, sub_self])
    refine (hc hd).2 fun _ ↦ ⟨G.map (homOfLE hbd) x, ?_⟩
    rwa [map_sub, map_map, ← NatTrans.naturality_apply, sub_eq_zero] at h0
  · intro m ham hm _
    refine h_step m _ fun b hmb ↦ ?_
    obtain ⟨x, hx⟩ := hm b hmb (ham.trans hmb)
    exact ⟨x, by rw [hx, map_map]⟩

end TauCeti.AddCommGrpCat
