/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Bool.Alternating
public import TauCeti.GroupTheory.Coxeter.Basic

/-!
# Products of Boolean-indexed alternating words

An alternating word in two monoid elements indexed by Booleans can be read using the parity API
for `Bool.altBool`. Its factors are multiplied in descending step order, so a new step acts on
the left.
-/

public section

namespace TauCeti

open Bool (altBool altBool_eq_iff_even altBool_eq_not_iff_odd)
open CoxeterSystem (alternatingWord alternatingWord_succ alternatingWord_succ')

/-- Reversing a Boolean alternating word makes its leftmost colour the rightmost colour. -/
lemma reverse_alternatingWord_altBool (x : Bool) (n : ℕ) :
    (alternatingWord (!x) x n).reverse =
      alternatingWord (!(altBool x (n - 1))) (altBool x (n - 1)) n := by
  cases n with
  | zero => simp [alternatingWord]
  | succ n =>
    rw [reverse_alternatingWord, Nat.add_sub_cancel]
    rcases Nat.even_or_odd n with h | h
    · simp [Nat.even_add_one, h, (altBool_eq_iff_even x n).mpr h]
    · simp [Nat.even_add_one, Nat.not_even_iff_odd.mpr h, (altBool_eq_not_iff_odd x n).mpr h]

variable {G : Type*}

/-- The product of `n` alternating factors selected by `f`, starting with `f x` on the right. -/
def alternatingWordProd [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) : G :=
  ((alternatingWord (!x) x n).map f).prod

/-- The product is evaluated by mapping the generators over the alternating word. -/
lemma alternatingWordProd_eq_prod [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) :
    alternatingWordProd f x n = ((alternatingWord (!x) x n).map f).prod := (rfl)

@[simp] lemma alternatingWordProd_zero [Monoid G] (f : Bool → G) (x : Bool) :
    alternatingWordProd f x 0 = 1 := by
  simp [alternatingWordProd, alternatingWord]

/-- Extending an alternating word by one factor multiplies its product on the left by the
factor at the next colour, `altBool x n`. -/
lemma alternatingWordProd_succ [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) :
    alternatingWordProd f x (n + 1) = f (altBool x n) * alternatingWordProd f x n := by
  simp only [alternatingWordProd, alternatingWord_succ', List.map_cons, List.prod_cons]
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left h, (altBool_eq_iff_even x n).mpr h]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), (altBool_eq_not_iff_odd x n).mpr h]

/-- Removing the first factor leaves the product starting with the opposite colour. -/
lemma alternatingWordProd_succ_left [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) :
    alternatingWordProd f x (n + 1) = alternatingWordProd f (!x) n * f x := by
  simp [alternatingWordProd, alternatingWord_succ, List.concat_eq_append, List.prod_append]

/-- Split an alternating product after its rightmost `m` factors. -/
lemma alternatingWordProd_add [Monoid G] (f : Bool → G) (x : Bool) (m n : ℕ) :
    alternatingWordProd f x (m + n) =
      alternatingWordProd f (altBool x m) n * alternatingWordProd f x m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, alternatingWordProd_succ, ih, Bool.altBool_add,
      alternatingWordProd_succ, mul_assoc]

/-- Exchanging the generators complements the starting colour. -/
lemma alternatingWordProd_comp_not [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) :
    alternatingWordProd (f ∘ Bool.not) x n = alternatingWordProd f (!x) n := by
  simp only [alternatingWordProd, map_alternatingWord, Function.comp_apply, Bool.not_not]

/-- A word of even length is a power of its first pair of factors. -/
lemma alternatingWordProd_two_mul [Monoid G] (f : Bool → G) (x : Bool) (n : ℕ) :
    alternatingWordProd f x (2 * n) = (f (!x) * f x) ^ n := by
  simp [alternatingWordProd, prod_map_alternatingWord]

/-- If each generator is self-inverse, the inverse product starts at the last colour. -/
lemma alternatingWordProd_inv [Group G] (f : Bool → G) (hf : ∀ x, (f x)⁻¹ = f x)
    (x : Bool) (n : ℕ) :
    (alternatingWordProd f x n)⁻¹ = alternatingWordProd f (altBool x (n - 1)) n := by
  simp only [alternatingWordProd, List.prod_inv_reverse, List.map_map, Function.comp_def, hf,
    ← List.map_reverse, reverse_alternatingWord_altBool]

end TauCeti
