/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Northcott

/-!
# Northcott functions under comparison

A function `h : α → β` is Northcott (Mathlib's `Northcott`) when each sublevel set
`{a | h a ≤ b}` is finite. This file records how the property moves between two functions that
are compared up to an additive constant, and that it is preserved by pointwise minima.

* `Northcott.of_le_add`: if `h ≤ g + C` and `h` is Northcott, then so is `g`, because each
  sublevel set of `g` lies in a sublevel set of `h`.
* `northcott_iff_of_abs_sub_le`: two functions at uniformly bounded distance are Northcott
  together.
* `northcott_iff_finite_setOf_lt`: into a linear order without maximum, Northcott functions are
  equally characterized by finiteness of the strict sublevel sets `{a | h a < b}`.
* `Northcott.inf`: the pointwise minimum of two Northcott functions into a linear order is
  Northcott.

Heights attached to the same object are typically only defined up to a bounded function, and these
lemmas are what make finiteness of bounded-height sets independent of that choice.

## References

* A. J. de Jong, *Notes on Heights*, §17,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

variable {α β : Type*}

namespace Northcott

/-- A monotone change of scale and finitely many exceptional points are allowed
when transferring the Northcott property. -/
theorem of_le_comp_outside_finite {γ : Type*} [Preorder β] [Preorder γ]
    {h : α → β} {g : α → γ} [Northcott h] {φ : γ → β} (hφ : Monotone φ)
    {S : Set α} (hS : S.Finite) (hcmp : ∀ a ∉ S, h a ≤ φ (g a)) : Northcott g where
  finite_le b := by
    refine (hS.union (finite_le (h := h) (φ b))).subset fun a ha ↦ ?_
    by_cases hs : a ∈ S
    · exact .inl hs
    · exact .inr ((hcmp a hs).trans (hφ ha))

/-- **Northcott transfers along a lower comparison.** If `h a ≤ g a + C` for every `a` and `h` is
Northcott, then `g` is Northcott: the sublevel set `{g ≤ b}` lies inside `{h ≤ b + C}`.
The comparison cannot be reversed: `0 ≤ n` on `ℕ`, yet the zero function is not Northcott. -/
theorem of_le_add [Preorder β] [Add β] [AddRightMono β] {h g : α → β} [Northcott h] (C : β)
    (hle : ∀ a, h a ≤ g a + C) : Northcott g := by
  exact of_le_comp_outside_finite (h := h) (φ := fun b ↦ b + C)
    (fun _ _ hab ↦ add_le_add_left hab C) Set.finite_empty (fun a _ ↦ hle a)

/-- The pointwise minimum of two Northcott functions into a linear order is Northcott: its
sublevel set at `b` is the union of the sublevel sets of `h` and `g` at `b`. -/
theorem inf [LinearOrder β] (h g : α → β) [Northcott h] [Northcott g] : Northcott (h ⊓ g) where
  finite_le b := ((finite_le (h := h) b).union (finite_le (h := g) b)).subset fun _ ha ↦
    inf_le_iff.1 ha

end Northcott

namespace TauCeti

/-- Into a linear order without maximum, a function is Northcott exactly when its strict sublevel
sets `{a | h a < b}` are finite. This is `northcott_iff_tendsto` with the limit unfolded. -/
theorem northcott_iff_finite_setOf_lt [LinearOrder β] [NoMaxOrder β] (h : α → β) :
    Northcott h ↔ ∀ b, {a | h a < b}.Finite := by
  simp_rw [northcott_iff_tendsto, Filter.tendsto_atTop, Filter.eventually_cofinite, not_le]

/-- **Functions at bounded distance are Northcott together.** If `|h a - g a| ≤ C` for every
`a`, then `h` is Northcott exactly when `g` is. -/
theorem northcott_iff_of_abs_sub_le [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {h g : α → β} (C : β) (hC : ∀ a, |h a - g a| ≤ C) : Northcott h ↔ Northcott g := by
  refine ⟨fun _ ↦ Northcott.of_le_add (h := h) C fun a ↦ ?_,
    fun _ ↦ Northcott.of_le_add (h := g) C fun a ↦ ?_⟩
  · exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (hC a)).1
  · exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (hC a)).2

end TauCeti

end
