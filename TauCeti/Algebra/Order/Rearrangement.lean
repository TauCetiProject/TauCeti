/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Monovary
import Mathlib.Algebra.Order.Rearrangement

/-!
# Rearrangement inequalities

The rearrangement inequality says that `o ⬝ᵥ b ≤ o ⬝ᵥ (b ∘ w)` for every permutation `w` when `o`
is antivariant against `b`. For integer vectors with `o` strictly reversing the order of `b`, the
gain is at least `|b i - b (w i)|` for every index `i`.

## Main results

* `TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd` gives binary rearrangement
  without additive cancellation, in particular for extended nonnegative reals.
* `Monovary.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd`
  applies binary rearrangement to two functions that vary together.
  Pairing values at the same point gives at least as large a sum of products as swapping them.
* `TauCeti.dotProduct_add_abs_sub_le_comp_perm`: rearrangement with a gain; if `o` strictly
  reverses the order of `b`, then `o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ (b ∘ w)`.

## References

* grh-lean, `Lib/DiscreteSeries/Character/FormalDegree.lean` (`dotProduct_add_gain_le_comp_perm`),
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Character/FormalDegree.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- Binary rearrangement for a canonically ordered semiring. Unlike Mathlib's
`mul_add_mul_le_mul_add_mul`, this does not require addition to reflect order. -/
theorem mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd {R : Type*}
    [NonUnitalNonAssocSemiring R] [LE R] [CanonicallyOrderedAdd R]
    {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  obtain ⟨e, rfl⟩ := exists_add_of_le hab
  obtain ⟨f, rfl⟩ := exists_add_of_le hcd
  rw [mul_add, add_right_comm, mul_add, add_mul a e f, ← add_assoc, ← add_assoc]
  exact le_self_add

open Equiv Matrix

variable {ι : Type*} [Fintype ι]

/-- **Rearrangement with a gain**: if `o` strictly antivaries with `b`, then permuting `b` by `w`
raises `o ⬝ᵥ b` by at least `|b i - b (w i)|`, for every `i`. -/
theorem dotProduct_add_abs_sub_le_comp_perm (o b : ι → ℤ)
    (ho : ∀ i j : ι, b j < b i → o i < o j) (w : Perm ι) (i : ι) :
    o ⬝ᵥ b + |b i - b (w i)| ≤ o ⬝ᵥ (b ∘ w) := by
  classical
  -- Moving `o i` by `± 1` keeps `o` antivarying with `b`, so the rearrangement inequality applies
  -- to the moved vector; the extra terms give `± (b i - b (w i))`.
  have rearr (c : ℤ) (hc : c = 1 ∨ c = -1) :
      (o + Pi.single i c) ⬝ᵥ b ≤ (o + Pi.single i c) ⬝ᵥ (b ∘ w) := by
    simpa only [dotProduct, Function.comp_apply] using
      Antivary.sum_mul_le_sum_mul_comp_perm fun x y hxy ↦ by grind [ho y x hxy, Pi.add_apply]
  have up : o ⬝ᵥ b + b i ≤ o ⬝ᵥ (b ∘ w) + b (w i) := by simpa using rearr 1 (.inl rfl)
  have down : o ⬝ᵥ b + -b i ≤ o ⬝ᵥ (b ∘ w) + -b (w i) := by simpa using rearr (-1) (.inr rfl)
  grind

end TauCeti

/-- The rearrangement inequality `f x g y + f y g x ≤ f x g x + f y g y` for functions with values
in a linearly and canonically ordered semiring that monovary. -/
theorem Monovary.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd {α R : Type*}
    [NonUnitalNonAssocSemiring R]
    [LinearOrder R] [CanonicallyOrderedAdd R] {f g : α → R} (h : Monovary f g) (x y : α) :
    f x * g y + f y * g x ≤ f x * g x + f y * g y := by
  rcases lt_trichotomy (g x) (g y) with hxy | hxy | hxy
  · exact TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (h hxy) hxy.le
  · rw [hxy]
  · rw [add_comm, add_comm (f x * g x)]
    exact TauCeti.mul_add_mul_le_mul_add_mul_of_canonicallyOrderedAdd (h hxy) hxy.le
