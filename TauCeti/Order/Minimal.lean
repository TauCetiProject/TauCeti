/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Minimal

/-!
# Covers at which a strictly monotone function is minimal

If `f` is a strictly monotone function on a strongly atomic order, then the elements greater than
`s` at which `f` is minimal are the covers of `s` at which `f` is minimal. Dually, on a strongly
coatomic order, the elements less than `s` at which `f` is maximal are the elements covered by `s`
at which `f` is maximal.

## Main results

* `StrictMono.minimalFor_covBy_iff`: minimizing `f` over the covers of `s` is the same as minimizing
  it over all elements greater than `s`. The dual is `StrictMono.maximalFor_covBy_iff`.

## References

* `StrictMono.minimalFor_covBy_iff` generalizes `EnumerativeCombinatorics.exists_cover_le` in
  AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/PromotionWord.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, which finds, below an element greater than `t`, a
  cover of `t` with at most the same label in a linear extension.
-/

public section

variable {α β : Type*} [Preorder α] [Preorder β] {f : α → β} {s t : α}

/-- If a strictly monotone function is minimal at `t` among the elements greater than `s`, then `t`
covers `s`. -/
@[to_dual /-- If a strictly monotone function is maximal at `t` among the elements less than `s`,
then `s` covers `t`. -/]
theorem StrictMono.covBy_of_minimalFor (hf : StrictMono f) (ht : MinimalFor (s < ·) f t) : s ⋖ t :=
  ⟨ht.prop, fun _ hsu hut => ht.not_lt hsu (hf hut)⟩

/-- A strictly monotone function on a strongly atomic order is minimal at `t` among the covers of
`s` exactly when it is minimal at `t` among all elements greater than `s`. -/
@[to_dual /-- A strictly monotone function on a strongly coatomic order is maximal at `t` among the
elements covered by `s` exactly when it is maximal at `t` among all elements less than `s`. -/]
theorem StrictMono.minimalFor_covBy_iff [IsStronglyAtomic α] (hf : StrictMono f) :
    MinimalFor (s ⋖ ·) f t ↔ MinimalFor (s < ·) f t := by
  refine ⟨fun ht => ⟨ht.prop.lt, fun u hsu hut => ?_⟩, fun ht =>
    ht.anti (fun _ hu => hu.lt) (hf.covBy_of_minimalFor ht)⟩
  obtain ⟨v, hsv, hvu⟩ := exists_covBy_le_of_lt hsu
  by_cases huv : u ≤ v
  · -- `u` is equivalent to the cover `v`, so it is a cover itself
    exact ht.2 ⟨hsu, fun _ hsx hxu => hsv.2 hsx (hxu.trans_le huv)⟩ hut
  · have hfvu : f v < f u := hf (hvu.lt_of_not_ge huv)
    exact (ht.2 hsv (hfvu.le.trans hut)).trans hfvu.le

/-- If `x < y` and every element is `x` or `y`, then `x` is minimal. -/
theorem isMin_of_forall_eq_or_eq {x y : α} (hxy : x < y)
    (h : ∀ z, z = x ∨ z = y) : IsMin x := by
  intro z hzx
  rcases h z with rfl | rfl
  · exact le_rfl
  · exact (hxy.not_ge hzx).elim
