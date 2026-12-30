/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Group.Abs

/-!
# Addition and finite suprema and infima

In `WithBot α`, for a linearly ordered `α` with monotone addition, adding an element `a` is a
monotone map sending `⊥` to `⊥`, so it commutes with `Finset.sup`, the supremum of the empty family
being `⊥` on both sides. This is the distributivity of the max-plus product over the max-plus sum,
used to compute products of max-plus matrices.

Mathlib's `Finset.sup_add` and `Finset.add_sup` state the same distributivity in a canonically
ordered additive monoid and for nonempty finite sets, and Mathlib's `Finset.sup'_mul` and
`Finset.sup'_add` state it for nonempty finite suprema in a linearly ordered group. The infimum
versions `Finset.inf'_mul`, `Finset.inf'_add`, `Finset.mul_inf'` and `Finset.add_inf'` are proved
here, for any linear order in which multiplication (addition) on that side is monotone.

The infimum of a function over a larger finite set is close to the infimum over a smaller one if
each value on the larger set is almost bounded below by a value on the smaller set. For a sequence,
this bounds the variation of its running minimum by that of the sequence.

A function taking exactly the two values `a` and `b` on a finite set has oscillation, the difference
of its supremum and its infimum, equal to `|a - b|`.

## Main results

* `WithBot.finset_sup_add`: `s.sup f + a = s.sup fun i ↦ f i + a`.
* `WithBot.add_finset_sup`: `a + s.sup f = s.sup fun i ↦ a + f i`.
* `Finset.inf'_add`: `s.inf' hs f + a = s.inf' hs fun i ↦ f i + a`.
* `Finset.add_inf'`: `a + s.inf' hs f = s.inf' hs fun i ↦ a + f i`.
* `Finset.abs_inf'_sub_inf'_le`: `|t.inf' _ f - s.inf' _ f| ≤ c` for `s ⊆ t`, if for every `i ∈ t`
  there is `j ∈ s` with `f j ≤ f i + c`.
* `Finset.abs_sub_inf'_range_sub_le`: the height of a sequence above its running minimum moves by at
  most twice as much as the sequence.
* `Finset.sup'_sub_inf'_eq_abs_of_image_eq_pair`: `s.sup' hs f - s.inf' hs f = |a - b|` if the
  values of `f` on `s` are exactly `a` and `b`.
-/

public section

namespace Finset

variable {ι M : Type*} [Mul M] [LinearOrder M]

/-- Multiplying on the right by a constant distributes over a nonempty finite infimum, when right
multiplication is monotone. -/
@[to_additive /-- Adding a constant on the right distributes over a nonempty finite infimum, when
right addition is monotone. -/]
theorem inf'_mul [MulRightMono M] (s : Finset ι) (f : ι → M) (a : M) (hs : s.Nonempty) :
    s.inf' hs f * a = s.inf' hs fun i ↦ f i * a :=
  apply_inf'_eq_inf'_comp hs (· * a) fun _ _ ↦ min_mul _ _ a

/-- Multiplying on the left by a constant distributes over a nonempty finite infimum, when left
multiplication is monotone. -/
@[to_additive /-- Adding a constant on the left distributes over a nonempty finite infimum, when
left addition is monotone. -/]
theorem mul_inf' [MulLeftMono M] (s : Finset ι) (f : ι → M) (a : M) (hs : s.Nonempty) :
    a * s.inf' hs f = s.inf' hs fun i ↦ a * f i :=
  apply_inf'_eq_inf'_comp hs (a * ·) fun _ _ ↦ mul_min a _ _

/-- Let `s ⊆ t` be finite sets, `s` nonempty. If every value of `f` on `t` is at least some value
of `f` on `s` minus `c`, then the infima of `f` over `s` and `t` differ by at most `c`. -/
theorem abs_inf'_sub_inf'_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t) {f : ι → α} {c : α}
    (h : ∀ i ∈ t, ∃ j ∈ s, f j ≤ f i + c) :
    |t.inf' (hs.mono hst) f - s.inf' hs f| ≤ c := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inf'_mono f hst hs)), sub_le_comm]
  refine le_inf' _ _ fun i hi ↦ ?_
  obtain ⟨j, hj, hji⟩ := h i hi
  exact sub_le_iff_le_add.2 ((inf'_le f hj).trans hji)

/-- If a sequence `f` stays within `c` of `f i` from time `i` to time `j`, then its height above its
running minimum, `f k - min (f 0) … (f k)`, differs by at most `2 c` at the times `i` and `j`. -/
theorem abs_sub_inf'_range_sub_le {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {f : ℕ → α} {i j : ℕ} (hij : i ≤ j) {c : α}
    (h : ∀ l, i ≤ l → l ≤ j → |f l - f i| ≤ c) :
    |(f j - (range (j + 1)).inf' nonempty_range_add_one f) -
      (f i - (range (i + 1)).inf' nonempty_range_add_one f)| ≤ 2 • c := by
  have hinf := abs_inf'_sub_inf'_le (nonempty_range_add_one (n := i))
    (range_subset_range.2 (Nat.add_le_add_right hij 1)) (f := f) (c := c) fun l hl ↦ by
      rcases le_total l i with hli | hil
      · exact ⟨l, mem_range_succ_iff.2 hli,
          le_add_of_nonneg_right ((abs_nonneg _).trans (h i le_rfl hij))⟩
      · exact ⟨i, self_mem_range_succ i, sub_le_iff_le_add.1
          (sub_le_of_abs_sub_le_left (h l hil (mem_range_succ_iff.1 hl)))⟩
  rw [sub_sub_sub_comm, two_nsmul]
  exact (abs_sub _ _).trans (add_le_add (h j hij le_rfl) hinf)

/-- If the values of `f` on `s` are exactly `a` and `b`, the quotient of the supremum and the
infimum of `f` over `s` is `|a / b|ₘ`. -/
@[to_additive /-- If the values of `f` on `s` are exactly `a` and `b`, the difference of the
supremum and the infimum of `f` over `s` is `|a - b|`. -/]
theorem sup'_div_inf'_eq_mabs_of_image_eq_pair {G : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] {s : Finset ι} (hs : s.Nonempty) {f : ι → G} {a b : G}
    (h : s.image f = {a, b}) : s.sup' hs f / s.inf' hs f = |a / b|ₘ := by
  have hsup : s.sup' hs f = max a b := by
    simpa [h] using (sup'_image (hs.image f) id).symm
  have hinf : s.inf' hs f = min a b := by
    simpa [h] using (inf'_image (hs.image f) id).symm
  rw [hsup, hinf, max_div_min_eq_mabs']

end Finset

namespace WithBot

variable {ι α : Type*} [Add α] [LinearOrder α]

/-- Adding an element on the right distributes over a finite supremum in `WithBot α`. -/
theorem finset_sup_add [AddRightMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    s.sup f + a = s.sup fun i ↦ f i + a :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (· + a) (fun _ _ h ↦ add_le_add_left h a)
    (bot_add a)

/-- Adding an element on the left distributes over a finite supremum in `WithBot α`. -/
theorem add_finset_sup [AddLeftMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    a + s.sup f = s.sup fun i ↦ a + f i :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (a + ·) (fun _ _ h ↦ add_le_add_right h a)
    (add_bot a)

end WithBot
