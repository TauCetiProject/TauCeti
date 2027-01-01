/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.Set.Finite.Basic

/-!
# Indicator functions

A function `f` all of whose values are `0` or `1` is the indicator function
`{x | f x = 1}.indicator 1` of the set where it is `1`. For instance, a vector of `{0, 1}^ι` is
the indicator vector of a set of coordinates, as for the states of the components of a system.

Restricting every member of a family of functions to one set restricts the uncurried function to
the preimage of that set under the second projection.

The indicator function of a constant on a rectangle `s ×ˢ t`, seen as a family of functions, is the
indicator of `s` applied to the family which is constantly the indicator of that constant on `t`.

A binary operation `op` which vanishes when one of its arguments is `0`, for instance a bilinear
map, sends two indicator functions to the indicator function of the intersection.

## Main results

* `Set.eq_indicator_one_of_eq_zero_or_eq_one`: if `f x = 0 ∨ f x = 1` for all `x`, then
  `f = {x | f x = 1}.indicator 1`.
* `Set.exists_finset_eq_indicator_one`: on a finite type, such a function is the indicator
  function of a `Finset`.
* `Set.uncurry_indicator`, `Set.uncurry_mulIndicator`: the uncurried form of
  `fun i ↦ s.indicator (f i)` is `(Prod.snd ⁻¹' s).indicator (Function.uncurry f)`.
* `Set.curry_indicator_prod_const`, `Set.curry_mulIndicator_prod_const`: the curried form of the
  indicator of a constant on a rectangle `s ×ˢ t`.
* `Set.inter_indicator_map₂`: `(s ∩ t).indicator (fun i ↦ op (f i) (g i))` is
  `op (s.indicator f i) (t.indicator g i)` at `i`, if `op 0 y = 0` and `op x 0 = 0`.
-/

public section

namespace Set

variable {α M : Type*} [Zero M] [One M]

/-- A function with values in `{0, 1}` is the indicator function of the set where it is `1`. -/
theorem eq_indicator_one_of_eq_zero_or_eq_one {f : α → M} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    f = {x | f x = 1}.indicator 1 :=
  funext fun x ↦ by
    by_cases h : f x = 1
    · rw [indicator_of_mem (show x ∈ {x | f x = 1} from h), Pi.one_apply, h]
    · rw [indicator_of_notMem (show x ∉ {x | f x = 1} from h)]
      exact (hf x).resolve_right h

/-- On a finite type, a function with values in `{0, 1}` is the indicator function of a
`Finset`. -/
theorem exists_finset_eq_indicator_one [Finite α] {f : α → M} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    ∃ s : Finset α, f = (s : Set α).indicator 1 :=
  ⟨(toFinite _).toFinset, by
    rw [Finite.coe_toFinset]
    exact eq_indicator_one_of_eq_zero_or_eq_one hf⟩

/-- Uncurrying a family of functions, each restricted to the set `s`, gives the restriction of the
uncurried family to the preimage of `s` under the second projection. -/
@[to_additive /-- Uncurrying a family of functions, each restricted to the set `s`, gives the
restriction of the uncurried family to the preimage of `s` under the second projection. -/]
theorem uncurry_mulIndicator {ι α M : Type*} [One M] (f : ι → α → M) (s : Set α) :
    Function.uncurry (fun i ↦ s.mulIndicator (f i)) =
      (Prod.snd ⁻¹' s).mulIndicator (Function.uncurry f) := by
  ext ⟨i, x⟩
  by_cases hx : x ∈ s <;> simp [hx]

/-- Currying the indicator of the constant `c` on the rectangle `s ×ˢ t` gives the indicator of `s`
applied to the family which is constantly the indicator of `c` on `t`. -/
@[to_additive curry_indicator_prod_const
/-- Currying the indicator of the constant `c` on the rectangle `s ×ˢ t` gives the indicator of `s`
applied to the family which is constantly the indicator of `c` on `t`. -/]
theorem curry_mulIndicator_prod_const {α β M : Type*} [One M] (s : Set α) (t : Set β) (c : M) :
    Function.curry ((s ×ˢ t).mulIndicator fun _ ↦ c) =
      s.mulIndicator fun _ ↦ t.mulIndicator fun _ ↦ c := by
  ext a b
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [ha, hb]

/-- A binary operation `op` which vanishes when one of its arguments is `0` sends the indicator
functions of `s` and `t` to the indicator function of `s ∩ t`. The multiplication is the case of
`Set.inter_indicator_mul`. -/
theorem inter_indicator_map₂ {M N P : Type*} [Zero M] [Zero N] [Zero P] {op : M → N → P}
    (h_left : ∀ y, op 0 y = 0) (h_right : ∀ x, op x 0 = 0) (s t : Set α) (f : α → M) (g : α → N)
    (i : α) :
    (s ∩ t).indicator (fun j ↦ op (f j) (g j)) i = op (s.indicator f i) (t.indicator g i) := by
  classical
  simp only [indicator_apply, mem_inter_iff]
  split_ifs <;> simp_all

end Set
