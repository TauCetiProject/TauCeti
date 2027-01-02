/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# General `Tendsto` lemmas for `atTop` and `atBot`

This file collects elementary convergence lemmas for `Filter.atTop` and `Filter.atBot`:

* `Filter.Tendsto.eventually_forall_lt_of_bddAbove` (and dual `eventually_forall_gt_of_bddBelow`):
  a function with values in a preorder without top element (dually, bottom element) that tends to
  `atTop` eventually exceeds every element of a set bounded above, the uniform version of Mathlib's
  `Filter.Tendsto.eventually_gt_atTop`.
* `MonotoneOn.tendsto_atTop_of_tendsto_comp` (and dual `MonotoneOn.tendsto_atBot_of_tendsto_comp`):
  if `f` is monotone on a cofinal set `s` of a linear order, with values in a preorder without top
  element (dually, coinitial and without bottom element), `g` eventually takes values in `s` along
  `l`, and `f ∘ g` tends to `+∞` along `l`, then `g` tends to `+∞` along `l`.
* `Filter.Tendsto.eventually_inf_coe_eq` (and dual `Filter.Tendsto.eventually_sup_coe_eq`):
  truncating a finite element of `WithTop ι`, for a meet-semilattice `ι` (dually, a finite element
  of `WithBot ι` for a join-semilattice), at a function tending to `+∞` (dually, `-∞`) eventually
  leaves it unchanged.
* `MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove` (and dual
  `MonotoneOn.tendsto_atBot_atBot_of_not_bddBelow`): a function to a linear order that is
  monotone on a set belonging to `atTop` and unbounded above there tends to `atTop` (dually, on a
  set belonging to `atBot` and unbounded below there, to `atBot`), the `MonotoneOn` form of
  Mathlib's `Filter.tendsto_atTop_atTop_of_monotone'`.
-/

public section

namespace Filter

variable {α β : Type*} [Preorder β]

/-- If `f`, with values in a preorder without top element, tends to `atTop` along `l`, then
eventually along `l` the value of `f` exceeds every element of a set `s` bounded above. -/
@[to_dual eventually_forall_gt_of_bddBelow /-- If `f`, with values in a preorder without bottom
element, tends to `atBot` along `l`, then eventually along `l` the value of `f` lies below every
element of a set `s` bounded below. -/]
theorem Tendsto.eventually_forall_lt_of_bddAbove [NoTopOrder β] {f : α → β} {l : Filter α}
    (hf : Tendsto f l atTop) {s : Set β} (hs : BddAbove s) : ∀ᶠ x in l, ∀ y ∈ s, y < f x := by
  obtain ⟨b, hb⟩ := hs
  filter_upwards [hf.eventually_gt_atTop b] with x hx y hy
  exact (hb hy).trans_lt hx

/-- Let `f` be a function from a linear order to a preorder without top element that is monotone on
a cofinal set `s`, for instance on `[a, ∞)`. If `g` eventually takes values in `s` along `l` and
`f ∘ g` tends to `+∞` along `l`, then `g` tends to `+∞` along `l`. -/
@[to_dual
/-- Let `f` be a function from a linear order to a preorder without bottom element that is monotone
on a coinitial set `s`, for instance on `(-∞, a]`. If `g` eventually takes values in `s` along `l`
and `f ∘ g` tends to `-∞` along `l`, then `g` tends to `-∞` along `l`. -/]
theorem _root_.MonotoneOn.tendsto_atTop_of_tendsto_comp {γ : Type*} [LinearOrder α]
    [NoTopOrder β] {f : α → β} {s : Set α} (hmono : MonotoneOn f s) (hs : IsCofinal s) {g : γ → α}
    {l : Filter γ} (hgs : ∀ᶠ x in l, g x ∈ s) (hfg : Tendsto (f ∘ g) l atTop) :
    Tendsto g l atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨b, hbs, hMb⟩ := hs M
  filter_upwards [hgs, hfg.eventually_gt_atTop (f b)] with x hx hbx
  exact hMb.trans (hmono.reflect_lt hbs hx hbx).le

/-- If `f` tends to `+∞` along `l` in a meet-semilattice `ι`, then truncating a finite element of
`WithTop ι` at `f x` eventually leaves it unchanged. -/
@[to_dual
/-- If `f` tends to `-∞` along `l` in a join-semilattice `ι`, then taking the supremum of a
non-bottom element of `WithBot ι` with `f x` eventually leaves it unchanged. -/]
theorem Tendsto.eventually_inf_coe_eq {ι : Type*} [SemilatticeInf ι] {f : α → ι}
    {l : Filter α} (hf : Tendsto f l atTop) {τ : WithTop ι} (hfin : τ ≠ ⊤) :
    ∀ᶠ x in l, (f x : WithTop ι) ⊓ τ = τ := by
  cases τ with
  | top => exact absurd rfl hfin
  | coe s =>
    filter_upwards [hf.eventually_ge_atTop s] with x hx
    exact inf_eq_right.mpr (WithTop.coe_le_coe.mpr hx)

end Filter

open Filter in
/-- If `f`, with values in a linear order, is monotone on a set `s` belonging to `atTop`, and the
values of `f` on `s` are not bounded above, then `f` tends to `atTop` along `atTop`. -/
@[to_dual /-- If `f`, with values in a linear order, is monotone on a set `s` belonging to `atBot`,
and the values of `f` on `s` are not bounded below, then `f` tends to `atBot` along `atBot`. -/]
theorem MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove {α β : Type*} [Preorder α] [LinearOrder β]
    {f : α → β} {s : Set α} (hf : MonotoneOn f s) (hs : s ∈ atTop) (h : ¬BddAbove (f '' s)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ := not_bddAbove_iff.1 h b
  filter_upwards [hs, eventually_ge_atTop x] with y hy hxy
  exact hb.le.trans (hf hx hy hxy)
