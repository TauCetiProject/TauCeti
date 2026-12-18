/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import TauCeti.Combinatorics.CommunicationComplexity.Basic

/-!
# Transcripts of a protocol and the rectangle property

The transcript of a deterministic protocol on the inputs `(x, y)` is the list of bits sent, in
order. At every node the bit depends on the input of one player only. Hence, if `(x, y)` and
`(x', y')` have the same transcript, then so do `(x, y')` and `(x', y)`: for every list `t`, the
set of pairs with transcript `t` is a rectangle, the product of a set of inputs of Alice and a
set of inputs of Bob. Two pairs with the same transcript reach the same leaf, so they have the
same output.

## Main definitions

* `TauCeti.CommunicationComplexity.Protocol.transcript`: the list of bits sent on a pair of
  inputs.

## Main statements

* `TauCeti.CommunicationComplexity.Protocol.transcript_eq_of_transcript_eq`: the rectangle
  property.
* `TauCeti.CommunicationComplexity.Protocol.transcript_eq_transcript_iff`: `(x, y)` has the
  transcript of `(x₀, y₀)` exactly when `(x, y₀)` and `(x₀, y)` have it.
* `TauCeti.CommunicationComplexity.Protocol.eval_eq_of_transcript_eq`: pairs with the same
  transcript have the same output.
* `TauCeti.CommunicationComplexity.Protocol.card_image_transcript_le`: a protocol of depth `d`
  has at most `2 ^ d` transcripts.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, proof of Theorem 2.1, p. 15.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, p. 12.2.
-/

public section

namespace TauCeti.CommunicationComplexity.Protocol

variable {X Y Z : Type*}

/-- The transcript of a protocol on `x` and `y`: the list of bits sent, in order. -/
def transcript : Protocol X Y Z → X → Y → List Bool
  | leaf _, _, _ => []
  | alice a p₀ p₁, x, y => a x :: (if a x then p₁.transcript x y else p₀.transcript x y)
  | bob b p₀ p₁, x, y => b y :: (if b y then p₁.transcript x y else p₀.transcript x y)

/-- At a leaf no bit is sent. -/
@[simp]
theorem transcript_leaf (z : Z) (x : X) (y : Y) :
    (leaf z : Protocol X Y Z).transcript x y = [] := by
  rw [transcript]

/-- At an Alice node Alice sends the bit `a x`, and the transcript continues with that of the
subtree chosen by this bit. -/
@[simp]
theorem transcript_alice (a : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (alice a p₀ p₁).transcript x y =
      a x :: (if a x then p₁.transcript x y else p₀.transcript x y) := by
  rw [transcript]

/-- At a Bob node Bob sends the bit `b y`, and the transcript continues with that of the
subtree chosen by this bit. -/
@[simp]
theorem transcript_bob (b : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (bob b p₀ p₁).transcript x y =
      b y :: (if b y then p₁.transcript x y else p₀.transcript x y) := by
  rw [transcript]

/-- The rectangle property: if the inputs `(x, y)` and `(x', y')` produce the same
transcript, so does `(x, y')`. Hence the inputs with a given transcript form a set `A ×ˢ B`. -/
theorem transcript_eq_of_transcript_eq (p : Protocol X Y Z) {x x' : X} {y y' : Y}
    (h : p.transcript x y = p.transcript x' y') : p.transcript x y' = p.transcript x y := by
  induction p with
  | leaf z => simp
  | alice a p₀ p₁ ih₀ ih₁ | bob a p₀ p₁ ih₀ ih₁ =>
    simp only [transcript_alice, transcript_bob, List.cons.injEq] at h
    simp only [transcript_alice, transcript_bob]
    obtain ⟨ha, h⟩ := h
    -- the first bits agree; continue in the subtree that they choose
    simp only [← ha] at h ⊢
    congr 1
    split_ifs at h ⊢
    exacts [ih₁ h, ih₀ h]

/-- The pair `(x, y)` has the transcript of `(x₀, y₀)` exactly when `(x, y₀)` and `(x₀, y)`
have it. So the pairs with a given transcript form the product of the inputs of Alice and the
inputs of Bob that occur in such a pair. -/
theorem transcript_eq_transcript_iff (p : Protocol X Y Z) {x x₀ : X} {y y₀ : Y} :
    p.transcript x y = p.transcript x₀ y₀ ↔
      p.transcript x y₀ = p.transcript x₀ y₀ ∧ p.transcript x₀ y = p.transcript x₀ y₀ := by
  refine ⟨fun h => ⟨(p.transcript_eq_of_transcript_eq h).trans h,
    p.transcript_eq_of_transcript_eq h.symm⟩, fun ⟨hx, hy⟩ => ?_⟩
  exact (p.transcript_eq_of_transcript_eq (hx.trans hy.symm)).trans hx

/-- Two pairs of inputs with the same transcript reach the same leaf, so they have the same
output. -/
theorem eval_eq_of_transcript_eq (p : Protocol X Y Z) {x x' : X} {y y' : Y}
    (h : p.transcript x y = p.transcript x' y') : p.eval x y = p.eval x' y' := by
  induction p with
  | leaf z => simp
  | alice a p₀ p₁ ih₀ ih₁ | bob a p₀ p₁ ih₀ ih₁ =>
    simp only [transcript_alice, transcript_bob, eval_alice, eval_bob, List.cons.injEq] at h ⊢
    obtain ⟨ha, h⟩ := h
    -- the first bits agree; continue in the subtree that they choose
    simp only [← ha] at h ⊢
    split_ifs at h ⊢
    exacts [ih₁ h, ih₀ h]

/-- A protocol of depth `d` has at most `2 ^ d` transcripts: on every finite set `s` of pairs of
inputs, the transcripts take at most `2 ^ d` values. -/
theorem card_image_transcript_le (p : Protocol X Y Z) (s : Finset (X × Y)) :
    (s.image fun q => p.transcript q.1 q.2).card ≤ 2 ^ p.depth := by
  induction p with
  | leaf z =>
    rw [depth_leaf, Nat.pow_zero]
    refine Finset.card_le_one.2 fun t ht t' ht' => ?_
    simp only [transcript_leaf, Finset.mem_image] at ht ht'
    obtain ⟨_, _, rfl⟩ := ht
    obtain ⟨_, _, rfl⟩ := ht'
    rfl
  | alice a p₀ p₁ ih₀ ih₁ | bob a p₀ p₁ ih₀ ih₁ =>
    -- every transcript is `false` followed by one of `p₀` or `true` followed by one of `p₁`
    calc _ ≤ ((s.image fun q => p₀.transcript q.1 q.2).image (List.cons false) ∪
          (s.image fun q => p₁.transcript q.1 q.2).image (List.cons true)).card := by
          refine Finset.card_le_card fun t ht => ?_
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ht
          simp only [transcript_alice, transcript_bob]
          split_ifs with hb
          · exact Finset.mem_union_right _ <| hb ▸ Finset.mem_image_of_mem _
              (Finset.mem_image_of_mem (fun q => p₁.transcript q.1 q.2) hq)
          · exact Finset.mem_union_left _ <| (Bool.of_not_eq_true hb) ▸ Finset.mem_image_of_mem _
              (Finset.mem_image_of_mem (fun q => p₀.transcript q.1 q.2) hq)
      _ ≤ 2 ^ p₀.depth + 2 ^ p₁.depth := (Finset.card_union_le _ _).trans <|
          Nat.add_le_add (Finset.card_image_le.trans ih₀) (Finset.card_image_le.trans ih₁)
      _ ≤ 2 ^ (max p₀.depth p₁.depth + 1) := by
          rw [Nat.pow_succ, Nat.mul_two]
          exact Nat.add_le_add (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
            (Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _))
      _ = _ := by simp

end TauCeti.CommunicationComplexity.Protocol
