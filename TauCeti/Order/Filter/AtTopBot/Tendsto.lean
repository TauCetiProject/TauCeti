/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.WithBot

/-!
# General `Tendsto` lemmas for `atTop` and `atBot`

This file collects elementary convergence lemmas for `Filter.atTop` and `Filter.atBot`:

* `Filter.Tendsto.eventually_forall_lt_of_bddAbove` (and dual `eventually_forall_gt_of_bddBelow`):
  a function tending to `atTop` eventually exceeds every element of a set bounded above, the
  uniform version of Mathlib's `Filter.Tendsto.eventually_gt_atTop`.
* `MonotoneOn.tendsto_atTop_of_tendsto_comp` (and dual `MonotoneOn.tendsto_atBot_of_tendsto_comp`):
  if `f` is monotone on `[a, ∞)`, `g` eventually takes values in `[a, ∞)` along `l`, and `f ∘ g`
  tends to `+∞` along `l`, then `g` tends to `+∞` along `l`.
* `Filter.Tendsto.eventually_inf_coe_eq` (and dual `Filter.Tendsto.eventually_sup_coe_eq`):
  truncating a finite `WithTop` element at a function tending to `+∞` eventually leaves it
  unchanged.
* `MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove` (and dual
  `MonotoneOn.tendsto_atBot_atBot_of_not_bddBelow`): a function that is monotone on a set belonging
  to `atTop` and unbounded above there tends to `atTop`, the `MonotoneOn` form of Mathlib's
  `Filter.tendsto_atTop_atTop_of_monotone'`.
-/

public section

namespace Filter

variable {α β : Type*} [Preorder β]

/-- If `f` tends to `atTop` along `l`, then eventually along `l` the value of `f` exceeds every
element of a set `s` bounded above. -/
@[to_dual eventually_forall_gt_of_bddBelow /-- If `f` tends to `atBot` along `l`, then eventually
along `l` the value of `f` lies below every element of a set `s` bounded below. -/]
theorem Tendsto.eventually_forall_lt_of_bddAbove [NoTopOrder β] {f : α → β} {l : Filter α}
    (hf : Tendsto f l atTop) {s : Set β} (hs : BddAbove s) : ∀ᶠ x in l, ∀ y ∈ s, y < f x := by
  obtain ⟨b, hb⟩ := hs
  filter_upwards [hf.eventually_gt_atTop b] with x hx y hy
  exact (hb hy).trans_lt hx

/-- If `f` is monotone on `[a, ∞)`, `g` eventually takes values in `[a, ∞)` along `l`, and
`f ∘ g` tends to `+∞` along `l`, then `g` tends to `+∞` along `l`. -/
@[to_dual
/-- If `f` is monotone on `(-∞, a]`, `g` eventually takes values in `(-∞, a]` along `l`, and
`f ∘ g` tends to `-∞` along `l`, then `g` tends to `-∞` along `l`. -/]
theorem _root_.MonotoneOn.tendsto_atTop_of_tendsto_comp {γ : Type*} [LinearOrder α]
    [NoTopOrder β] {f : α → β} {a : α} (hmono : MonotoneOn f (Set.Ici a)) {g : γ → α}
    {l : Filter γ} (hga : ∀ᶠ x in l, a ≤ g x) (hfg : Tendsto (f ∘ g) l atTop) :
    Tendsto g l atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  filter_upwards [hga, hfg.eventually_gt_atTop (f (max M a))] with x hax hcx
  exact (le_max_left M a).trans (hmono.reflect_lt (le_max_right M a) hax hcx).le

/-- If `f` tends to `+∞` along `l`, then truncating a finite element of `WithTop ι` at `f x`
eventually leaves it unchanged. -/
@[to_dual
/-- If `f` tends to `-∞` along `l`, then taking the supremum of a non-bottom element of
`WithBot ι` with `f x` eventually leaves it unchanged. -/]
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
/-- If `f` is monotone on a set `s` belonging to `atTop`, and the values of `f` on `s` are not
bounded above, then `f` tends to `atTop` along `atTop`. -/
@[to_dual /-- If `f` is monotone on a set `s` belonging to
`atBot`, and the values of `f` on `s` are not bounded below, then `f` tends to `atBot` along
`atBot`. -/]
theorem MonotoneOn.tendsto_atTop_atTop_of_not_bddAbove {α β : Type*} [Preorder α] [LinearOrder β]
    {f : α → β} {s : Set α} (hf : MonotoneOn f s) (hs : s ∈ atTop) (h : ¬BddAbove (f '' s)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ := not_bddAbove_iff.1 h b
  filter_upwards [hs, eventually_ge_atTop x] with y hy hxy
  exact hb.le.trans (hf hx hy hxy)
