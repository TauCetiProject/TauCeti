/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
public import Mathlib.Order.Minimal

/-!
# Covers at which a strictly monotone function is minimal

If `f` is a strictly monotone function with values in a well-founded order, then the elements
greater than `s` at which `f` is minimal are the covers of `s` at which `f` is minimal. Dually, the
elements less than `s` at which `f` is maximal are the elements covered by `s` at which `f` is
maximal.

## Main results

* `StrictMono.minimalFor_covBy_iff`: minimizing `f` over the covers of `s` is the same as minimizing
  it over all elements greater than `s`. The dual is `StrictMono.maximalFor_covBy_iff`.

## References

* The proof of `StrictMono.minimalFor_covBy_iff` generalizes that of
  `EnumerativeCombinatorics.exists_cover_le` in AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache-2.0), `EnumerativeCombinatorics/Poset/Promotion/PromotionWord.lean` at commit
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

/-- A strictly monotone function is minimal at `t` among the covers of `s` exactly when it is
minimal at `t` among all elements greater than `s`. -/
@[to_dual /-- A strictly monotone function is maximal at `t` among the elements covered by `s`
exactly when it is maximal at `t` among all elements less than `s`. -/]
theorem StrictMono.minimalFor_covBy_iff [WellFoundedLT β] (hf : StrictMono f) :
    MinimalFor (s ⋖ ·) f t ↔ MinimalFor (s < ·) f t := by
  refine ⟨fun ht => ⟨ht.prop.lt, fun u hsu hut => ?_⟩, fun ht =>
    ht.anti (fun _ hu => hu.lt) (hf.covBy_of_minimalFor ht)⟩
  -- among the elements greater than `s`, one with minimal value below that of `u` is a cover
  obtain ⟨v, ⟨hsv, hvu⟩, hv⟩ := exists_minimalFor_of_wellFoundedLT (fun v => s < v ∧ f v ≤ f u) f
    ⟨u, hsu, le_rfl⟩
  have hcov : s ⋖ v := hf.covBy_of_minimalFor ⟨hsv, fun x hsx hxv => hv ⟨hsx, hxv.trans hvu⟩ hxv⟩
  exact (ht.2 hcov (hvu.trans hut)).trans hvu
