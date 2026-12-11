/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.PartitionNumber

/-!
# Fooling sets

A fooling set of `f : X → Y → Bool` with value `b` is a finite set `S` of pairs at which `f`
takes the value `b`, such that for two distinct pairs `(x, y)` and `(x', y')` of `S` at least one
of the crossed pairs `(x, y')` and `(x', y)` has a value other than `b`. A monochromatic
rectangle containing two pairs of `S` contains both crossed pairs, so it contains at most one
pair of `S`. Hence every partition of `X × Y` into monochromatic rectangles has at least `|S|`
parts, and one more when `f` also takes the value `!b`. With the partition bound
`χ(f) ≤ 2 ^ D(f)` this gives the lower bound `D(f) ≥ log₂ |S|` on the communication complexity,
which is how the exact values of equality and disjointness are proved.

## Main definitions

* `TauCeti.CommunicationComplexity.IsFoolingSet f b S`: `S` is a fooling set of `f` with
  value `b`.

## Main statements

* `TauCeti.CommunicationComplexity.IsFoolingSet.eq_of_mem_of_mem`: a monochromatic rectangle
  contains at most one pair of a fooling set.
* `TauCeti.CommunicationComplexity.IsFoolingSet.injOn_part`: in a partition into monochromatic
  rectangles, distinct pairs of a fooling set lie in distinct parts.
* `TauCeti.CommunicationComplexity.card_le_partitionNumber_of_isFoolingSet`: a fooling set has
  at most `χ(f)` pairs.
* `TauCeti.CommunicationComplexity.card_add_one_le_partitionNumber_of_isFoolingSet`: if `f` also
  takes the value `!b`, a fooling set with value `b` has at most `χ(f) - 1` pairs.
* `TauCeti.CommunicationComplexity.card_lt_two_pow_commComplexity_of_isFoolingSet`: in that
  case `|S| < 2 ^ D(f)`.
* `TauCeti.CommunicationComplexity.commComplexity_eq_add_one_of_isFoolingSet`: if moreover
  `|X| ≤ 2 ^ n ≤ |S|`, then `D(f) = n + 1`.

## References

* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, Definition 12.3 and Lemma 12.4, p. 12.3, and Lemma 12.8, p. 12.4.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

variable {X Y : Type*}

/-- A fooling set of `f` with value `b`: `f = b` at every pair of `S`, and for two distinct pairs
`(x, y)`, `(x', y')` of `S`, `f x y' ≠ b` or `f x' y ≠ b`. -/
def IsFoolingSet (f : X → Y → Bool) (b : Bool) (S : Finset (X × Y)) : Prop :=
  (∀ q ∈ S, f q.1 q.2 = b) ∧
    ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → f q.1 q'.2 ≠ b ∨ f q'.1 q.2 ≠ b

/-- The unfolding of `IsFoolingSet`. -/
theorem isFoolingSet_iff {f : X → Y → Bool} {b : Bool} {S : Finset (X × Y)} :
    IsFoolingSet f b S ↔ (∀ q ∈ S, f q.1 q.2 = b) ∧
      ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → f q.1 q'.2 ≠ b ∨ f q'.1 q.2 ≠ b :=
  Iff.rfl

namespace IsFoolingSet

variable {f : X → Y → Bool} {b : Bool} {S : Finset (X × Y)}

/-- `f` takes the value `b` at every pair of a fooling set with value `b`. -/
theorem apply_eq (hS : IsFoolingSet f b S) {q : X × Y} (hq : q ∈ S) : f q.1 q.2 = b :=
  hS.1 q hq

/-- A subset of a fooling set is a fooling set with the same value. -/
theorem subset {T : Finset (X × Y)} (hS : IsFoolingSet f b S) (hT : T ⊆ S) :
    IsFoolingSet f b T :=
  ⟨fun q hq => hS.1 q (hT hq), fun q hq q' hq' => hS.2 q (hT hq) q' (hT hq')⟩

/-- A monochromatic rectangle of `f` contains at most one pair of a fooling set of `f`. -/
theorem eq_of_mem_of_mem (hS : IsFoolingSet f b S) {R : Finset (X × Y)}
    (hR : IsMonoRectangle f R) {q q' : X × Y} (hq : q ∈ S) (hq' : q' ∈ S) (hqR : q ∈ R)
    (hq'R : q' ∈ R) : q = q' := by
  obtain ⟨⟨A, B, rfl⟩, c, hc⟩ := isMonoRectangle_iff.1 hR
  -- the value of `f` on the rectangle is the value `b` of the fooling set
  obtain rfl : c = b := (hc q hqR).symm.trans (hS.apply_eq hq)
  rw [mem_product] at hqR hq'R
  by_contra hne
  -- both crossed pairs lie in `A ×ˢ B`, where `f` takes the value `c`
  rcases hS.2 q hq q' hq' hne with h | h
  · exact h (hc (q.1, q'.2) (mem_product.2 ⟨hqR.1, hq'R.2⟩))
  · exact h (hc (q'.1, q.2) (mem_product.2 ⟨hq'R.1, hqR.2⟩))

end IsFoolingSet

section Finite

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] {f : X → Y → Bool}
  {b : Bool} {S : Finset (X × Y)}

/-- In a partition of `X × Y` into monochromatic rectangles of `f`, distinct pairs of a fooling
set of `f` lie in distinct parts. -/
theorem IsFoolingSet.injOn_part (hS : IsFoolingSet f b S)
    {P : Finpartition (univ : Finset (X × Y))} (hP : ∀ R ∈ P.parts, IsMonoRectangle f R) :
    Set.InjOn P.part S := fun q hq q' hq' h =>
  hS.eq_of_mem_of_mem (hP _ (P.part_mem.2 (mem_univ q))) hq hq' (P.mem_part (mem_univ q))
    (h ▸ P.mem_part (mem_univ q'))

/-- The fooling-set bound: a fooling set of `f` has at most `χ(f)` pairs. -/
theorem card_le_partitionNumber_of_isFoolingSet (hS : IsFoolingSet f b S) :
    #S ≤ partitionNumber f := by
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  rw [← hcard]
  exact card_le_card_of_injOn P.part (fun q _ => P.part_mem.2 (mem_univ q)) (hS.injOn_part hP)

/-- If `f` takes the value `!b` somewhere, a fooling set of `f` with value `b` has at most
`χ(f) - 1` pairs: the part containing a pair with value `!b` contains no pair of `S`. -/
theorem card_add_one_le_partitionNumber_of_isFoolingSet (hS : IsFoolingSet f b S)
    (hb : ∃ x y, f x y = !b) : #S + 1 ≤ partitionNumber f := by
  obtain ⟨x₀, y₀, hb⟩ := hb
  obtain ⟨P, hcard, hP⟩ := exists_finpartition_card_eq_partitionNumber f
  have hR₀ : P.part (x₀, y₀) ∈ P.parts := P.part_mem.2 (mem_univ _)
  -- the parts of the pairs of `S` are distinct parts other than the part of `(x₀, y₀)`
  have hle : #S ≤ #(P.parts.erase (P.part (x₀, y₀))) := by
    refine card_le_card_of_injOn P.part (fun q hq => ?_) (hS.injOn_part hP)
    -- the part of a pair of `S` is not the part of `(x₀, y₀)`, where `f` takes another value
    refine mem_erase.2 ⟨fun h => ?_, P.part_mem.2 (mem_univ q)⟩
    obtain ⟨-, c, hc⟩ := isMonoRectangle_iff.1 (hP _ hR₀)
    have h₀ := hc _ (P.mem_part (mem_univ (x₀, y₀)))
    have h₁ := hc q (h ▸ P.mem_part (mem_univ q))
    rw [hS.apply_eq hq] at h₁
    rw [hb, ← h₁] at h₀
    exact Bool.not_ne_self b h₀
  rw [card_erase_of_mem hR₀] at hle
  have hpos := card_pos.2 ⟨_, hR₀⟩
  omega

end Finite

/-- For finite `X` and `Y`, if `f` takes the value `!b` somewhere, a fooling set of `f` with
value `b` has fewer than `2 ^ D(f)` pairs, so `D(f) > log₂ |S|`. -/
theorem card_lt_two_pow_commComplexity_of_isFoolingSet [Finite X] [Finite Y] {f : X → Y → Bool}
    {b : Bool} {S : Finset (X × Y)} (hS : IsFoolingSet f b S) (hb : ∃ x y, f x y = !b) :
    #S < 2 ^ commComplexity f := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact (card_add_one_le_partitionNumber_of_isFoolingSet hS hb).trans
    (partitionNumber_le_two_pow_commComplexity f)

/-- If `X` has at most `2 ^ n` elements, `S` is a fooling set of `f` with value `b` of at least
`2 ^ n` pairs, and `f` also takes the value `!b`, then `D(f) = n + 1`: Alice sends her input and
Bob the value, and no protocol does better. -/
theorem commComplexity_eq_add_one_of_isFoolingSet [Fintype X] [Finite Y] {f : X → Y → Bool}
    {b : Bool} {S : Finset (X × Y)} {n : ℕ} (hX : Fintype.card X ≤ 2 ^ n)
    (hS : IsFoolingSet f b S) (hcard : 2 ^ n ≤ #S) (hb : ∃ x y, f x y = !b) :
    commComplexity f = n + 1 :=
  le_antisymm (commComplexity_le_add_one_of_card_le_two_pow f hX) <|
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 <|
      hcard.trans_lt (card_lt_two_pow_commComplexity_of_isFoolingSet hS hb)

end TauCeti.CommunicationComplexity
