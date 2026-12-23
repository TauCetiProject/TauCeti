/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Order.Preorder.Chain

import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.CategoryTheory.Thin
import TauCeti.Order.Zorn

/-!
# Injectivity and surjectivity by downward Zorn induction

Let `π : G ⟶ K` be a natural transformation between functors from a preorder `α` to a concrete
category, such as `Type u` or `AddCommGrpCat`. Suppose that every nonempty chain `c` of `α` has an
upper bound `t` at which the functors behave like a filtered colimit along `c`: two elements of a
stage of `c` with equal images at `t` already have equal images at a later stage of `c` (for `G`
in the injective half, for `K` in the surjective half), and, in the surjective half, every element
of `G.obj t` comes from a stage of `c`. Then, by `TauCeti.strong_decreasing_induction_gt`:

* every `π.app a` is injective, provided that two elements of `G.obj a` with the same image under
  `π.app a` are equal as soon as their images in `G.obj b` agree for every `b > a`;
* every `π.app a` is surjective, provided that an element of `K.obj a` lifts along `π.app a` as
  soon as its image in `K.obj b` lifts along `π.app b` for every `b > a`.

Injectivity or surjectivity of every `π.app b` with `b > a` alone does not suffice as the step.

## Main results

* `CategoryTheory.NatTrans.app_injective_of_isChain`: the injective half.
* `CategoryTheory.NatTrans.app_surjective_of_isChain`: the surjective half.
* `CategoryTheory.Functor.exists_map_eq_of_isColimit_sSupCocone` and
  `CategoryTheory.Functor.exists_map_eq_of_isColimit_sSupCocone'`: on a complete lattice, a
  functor that turns `sSup c` into a colimit along a chain `c` (`CategoryTheory.sSupCocone`)
  satisfies the hypotheses on chains of both halves, with `t = sSup c`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.Variety.injective_of_isFilteredColimit_of_map_eq_zero` and
`New.Variety.surjective_of_isFilteredColimit_of_exists_lift` in
`src/Lib/Cohomology/Etale/ProperFunctors.lean`, stated there for abelian groups.

Ports the approach of @weiwensangsang,
[Tau Ceti PR #47828](https://github.com/TauCetiProject/TauCeti/pull/47828).
-/

public section

namespace CategoryTheory.NatTrans

open TauCeti

variable {α : Type*} [Preorder α] {C : Type*} [Category* C] {FC : C → C → Type*}
  {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  {G K : α ⥤ C} (π : G ⟶ K)

/-- Downward induction, injective half. Suppose every nonempty chain `c` has an upper bound `t`
such that any two elements of `G.obj z` (`z ∈ c`) with equal images in `G.obj t` already have
equal images in some `G.obj b` with `b ∈ c` and `z ≤ b`. If any two elements of `G.obj a` with
the same image under `π.app a` and equal images in `G.obj b` for all `b > a` are equal, then
every `π.app a` is injective. -/
theorem app_injective_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        ∀ z (hz : z ∈ c) (x y : ToType (G.obj z)),
          G.map (homOfLE (ht z hz)) x = G.map (homOfLE (ht z hz)) y →
          ∃ b ∈ c, ∃ hzb : z ≤ b, G.map (homOfLE hzb) x = G.map (homOfLE hzb) y)
    (h_step : ∀ (a : α) (x y : ToType (G.obj a)), π.app a x = π.app a y →
      (∀ (b : α) (hab : a < b), G.map (homOfLE hab.le) x = G.map (homOfLE hab.le) y) → x = y)
    (a : α) : Function.Injective (π.app a) := by
  intro x y hxy
  refine h_step a x y hxy fun b hab ↦ ?_
  refine strong_decreasing_induction_gt
    (P := fun b ↦ ∀ h : a < b, G.map (homOfLE h.le) x = G.map (homOfLE h.le) y) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, heq⟩ := h_colim c hch ⟨z, hz⟩
    have haz := (hc hz).1
    have hat := haz.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun h ↦ ?_⟩, ht⟩
    obtain ⟨d, hd, _, hd'⟩ := heq z hz (G.map (homOfLE haz.le) x) (G.map (homOfLE haz.le) y)
      (by simpa only [G.map_map_apply _ _ (homOfLE hat.le)] using h hat)
    exact (hc hd).2 fun had ↦ by simpa only [G.map_map_apply _ _ (homOfLE had.le)] using hd'
  · intro m ham hm _
    refine h_step m _ _ (by simp only [naturality_apply, hxy]) fun b hmb ↦ ?_
    simpa only [G.map_map_apply _ _ (homOfLE (ham.trans hmb).le)] using
      hm b hmb (ham.trans hmb)

/-- Downward induction, surjective half. Suppose every nonempty chain `c` has an upper bound `t`
such that every element of `G.obj t` comes from some `G.obj b` with `b ∈ c`, and any two elements
of `K.obj b` (`b ∈ c`) with equal images in `K.obj t` already have equal images in some `K.obj d`
with `d ∈ c` and `b ≤ d`. If every `y : K.obj a` whose images in `K.obj b` lift along `π.app b`
for all `b > a` itself lifts along `π.app a`, then every `π.app a` is surjective. -/
theorem app_surjective_of_isChain
    (h_colim : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty →
      ∃ (t : α) (ht : ∀ b ∈ c, b ≤ t),
        (∀ x₀ : ToType (G.obj t), ∃ b, ∃ hb : b ∈ c, ∃ x, G.map (homOfLE (ht b hb)) x = x₀) ∧
        ∀ b (hb : b ∈ c) (y y' : ToType (K.obj b)),
          K.map (homOfLE (ht b hb)) y = K.map (homOfLE (ht b hb)) y' →
          ∃ d ∈ c, ∃ hbd : b ≤ d, K.map (homOfLE hbd) y = K.map (homOfLE hbd) y')
    (h_step : ∀ (a : α) (y : ToType (K.obj a)),
      (∀ (b : α) (hab : a < b), ∃ x, π.app b x = K.map (homOfLE hab.le) y) →
      ∃ x, π.app a x = y)
    (a : α) : Function.Surjective (π.app a) := by
  refine fun y ↦ h_step a y fun b hab ↦ ?_
  refine strong_decreasing_induction_gt
    (P := fun b ↦ ∀ h : a < b, ∃ x, π.app b x = K.map (homOfLE h.le) y) ?_ ?_ hab hab
  · rintro c hc hch ⟨z, hz⟩
    obtain ⟨t, ht, hsurj, heq⟩ := h_colim c hch ⟨z, hz⟩
    have hat := (hc hz).1.trans_le (ht z hz)
    refine ⟨t, ⟨hat, fun hlift ↦ ?_⟩, ht⟩
    obtain ⟨x₀, hx₀⟩ := hlift hat
    obtain ⟨b, hb, x, rfl⟩ := hsurj x₀
    have hab := (hc hb).1.le
    obtain ⟨d, hd, hbd, h⟩ := heq b hb (π.app b x) (K.map (homOfLE hab) y)
      (by simpa only [naturality_apply, K.map_map_apply _ _ (homOfLE (hab.trans (ht b hb)))]
        using hx₀)
    exact (hc hd).2 fun _ ↦ ⟨G.map (homOfLE hbd) x,
      by simpa only [naturality_apply, K.map_map_apply _ _ (homOfLE (hab.trans hbd))] using h⟩
  · intro m ham hm _
    refine h_step m _ fun b hmb ↦ ?_
    obtain ⟨x, hx⟩ := hm b hmb (ham.trans hmb)
    exact ⟨x, by rw [hx, K.map_map_apply _ _ (homOfLE (ham.trans hmb).le)]⟩

end CategoryTheory.NatTrans

namespace CategoryTheory

open Limits

/-- The cocone over a set `c` of elements of a complete lattice, with vertex `sSup c`. -/
@[expose, simps]
def sSupCocone {α : Type*} [CompleteLattice α] (c : Set α) :
    Cocone (Monotone.functor (Subtype.val_monotone (p := (· ∈ c)))) where
  pt := sSup c
  ι := { app a := homOfLE (le_sSup a.property) }

section Supremum

variable {α : Type*} [CompleteLattice α] {C : Type*} [Category* C] {FC : C → C → Type*}
  {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
  {G : α ⥤ C} {c : Set α} (hG : IsColimit ((G ⋙ forget C).mapCocone (sSupCocone c)))
include hG

/-- If `G` turns `sSup c` into a colimit along a chain `c`, two elements of a stage with the same
image at `sSup c` have the same image at a later stage of `c`. -/
lemma Functor.exists_map_eq_of_isColimit_sSupCocone (hc : IsChain (· ≤ ·) c) {z : α} (hz : z ∈ c)
    (x y : ToType (G.obj z)) (h : G.map (homOfLE (le_sSup hz)) x = G.map (homOfLE (le_sSup hz)) y) :
    ∃ b ∈ c, ∃ hzb : z ≤ b, G.map (homOfLE hzb) x = G.map (homOfLE hzb) y := by
  have : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  obtain ⟨⟨b, hb⟩, f, hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' hG (i := ⟨z, hz⟩) x y).1 h
  exact ⟨b, hb, f.le, hf⟩

/-- If `G` turns `sSup c` into a colimit along `c`, every element at `sSup c` comes from a stage. -/
lemma Functor.exists_map_eq_of_isColimit_sSupCocone' (x₀ : ToType (G.obj (sSup c))) :
    ∃ b, ∃ hb : b ∈ c, ∃ x : ToType (G.obj b), G.map (homOfLE (le_sSup hb)) x = x₀ := by
  obtain ⟨⟨b, hb⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit hG x₀
  exact ⟨b, hb, x, hx⟩

end Supremum

end CategoryTheory
