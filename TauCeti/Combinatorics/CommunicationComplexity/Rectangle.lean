/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.CommunicationComplexity.Transcript

/-!
# The leaves of a protocol partition the inputs into monochromatic rectangles

A monochromatic rectangle of `f : X → Y → Bool` is a finite set of pairs of the form `A ×ˢ B` on
which `f` takes a single value. For finite `X` and `Y`, the pairs of inputs with a given
transcript of a protocol `p` form a monochromatic rectangle of the output of `p`, and a protocol
of depth `d` has at most `2 ^ d` transcripts. So the nonempty sets of pairs with a given
transcript form a partition of `X × Y` into at most `2 ^ d` monochromatic rectangles.

## Main definitions

* `TauCeti.CommunicationComplexity.IsMonoRectangle f R`: the finite set `R` of pairs is a
  product `A ×ˢ B` on which `f` is constant.

## Main statements

* `TauCeti.CommunicationComplexity.isMonoRectangle_iff`: the unfolding of `IsMonoRectangle`.
* `TauCeti.CommunicationComplexity.isMonoRectangle_singleton`: a single pair is a monochromatic
  rectangle.
* `TauCeti.CommunicationComplexity.isMonoRectangle_product_iff`: `A ×ˢ B` is a monochromatic
  rectangle of `f` exactly when `f` is constant on it.
* `TauCeti.CommunicationComplexity.Protocol.exists_finpartition_isMonoRectangle`: for finite `X`
  and `Y`, the output of a protocol of depth `d` has a partition of `X × Y` into at most `2 ^ d`
  nonempty monochromatic rectangles.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, proof of Theorem 2.1, p. 15.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, discussion before Theorem 12.7, pp. 12.3 to 12.4.
-/

public section

namespace TauCeti.CommunicationComplexity

open Finset

variable {X Y : Type*}

/-- A set of input pairs is a monochromatic rectangle of `f` when it is a product
`A ×ˢ B` on which `f` takes a single value. The empty set is one; the parts of a
`Finpartition` are nonempty. -/
def IsMonoRectangle (f : X → Y → Bool) (R : Finset (X × Y)) : Prop :=
  (∃ (A : Finset X) (B : Finset Y), R = A ×ˢ B) ∧ ∃ b : Bool, ∀ q ∈ R, f q.1 q.2 = b

/-- `R` is a monochromatic rectangle of `f` exactly when it is a product `A ×ˢ B` and `f` takes
a single value on it. -/
theorem isMonoRectangle_iff {f : X → Y → Bool} {R : Finset (X × Y)} :
    IsMonoRectangle f R ↔
      (∃ (A : Finset X) (B : Finset Y), R = A ×ˢ B) ∧ ∃ b : Bool, ∀ q ∈ R, f q.1 q.2 = b :=
  Iff.rfl

/-- The product `A ×ˢ B` is a monochromatic rectangle of `f` exactly when `f` takes a single
value on it. -/
theorem isMonoRectangle_product_iff {f : X → Y → Bool} {A : Finset X} {B : Finset Y} :
    IsMonoRectangle f (A ×ˢ B) ↔ ∃ b, ∀ x ∈ A, ∀ y ∈ B, f x y = b := by
  rw [isMonoRectangle_iff]
  exact ⟨fun ⟨_, b, hb⟩ => ⟨b, fun x hx y hy => hb (x, y) (mem_product.2 ⟨hx, hy⟩)⟩,
    fun ⟨b, hb⟩ =>
      ⟨⟨A, B, rfl⟩, b, fun _ hq => hb _ (mem_product.1 hq).1 _ (mem_product.1 hq).2⟩⟩

/-- A single pair is a monochromatic rectangle of every function. -/
theorem isMonoRectangle_singleton (f : X → Y → Bool) (q : X × Y) : IsMonoRectangle f {q} :=
  ⟨⟨{q.1}, {q.2}, by rw [singleton_product_singleton]⟩, f q.1 q.2,
    fun _ hr => by rw [mem_singleton.1 hr]⟩

/-- The leaves of a protocol of depth `d` with outputs in `Bool` partition `X × Y` into at
most `2 ^ d` nonempty rectangles on each of which the output is constant. -/
theorem Protocol.exists_finpartition_isMonoRectangle [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (p : Protocol X Y Bool) :
    ∃ P : Finpartition (univ : Finset (X × Y)),
      P.parts.card ≤ 2 ^ p.depth ∧ ∀ R ∈ P.parts, IsMonoRectangle (fun x y => p.eval x y) R := by
  -- `t q` is `p.transcript q.1 q.2` by definition; the proof below unfolds `t` by this
  let t : X × Y → List Bool := fun q => p.transcript q.1 q.2
  -- the relation `Setoid.ker t` is the equality of transcripts
  let _ : DecidableRel (Setoid.ker t) := fun a b => decEq (t a) (t b)
  -- the parts are the classes of pairs with the same transcript
  refine ⟨Finpartition.ofSetoid (Setoid.ker t), ?_, ?_⟩
  · rw [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts]
    -- the class of `a` depends only on the transcript `t a`
    calc _ ≤ ((univ.image t).image fun s => univ.filter fun b => s = t b).card := by
          refine card_le_card fun R hR => ?_
          obtain ⟨a, -, rfl⟩ := mem_image.1 hR
          exact mem_image.2
            ⟨t a, mem_image_of_mem t (mem_univ a), filter_congr fun _ _ => Setoid.ker_def⟩
      _ ≤ 2 ^ p.depth := card_image_le.trans (p.card_image_transcript_le univ)
  · simp only [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, mem_image, mem_univ,
      true_and]
    rintro _ ⟨a, rfl⟩
    -- the class of `a` is the product of `A` and `B` below, by the rectangle property
    have hR : univ.filter (fun q => Setoid.ker t a q) =
        univ.filter (fun x => t (x, a.2) = t a) ×ˢ univ.filter (fun y => t (a.1, y) = t a) := by
      ext ⟨x, y⟩
      rw [mem_filter, mem_product, mem_filter, mem_filter, Setoid.ker_def]
      simp only [mem_univ, true_and]
      exact eq_comm.trans p.transcript_eq_transcript_iff
    rw [hR, isMonoRectangle_product_iff]
    exact ⟨p.eval a.1 a.2, fun x hx y hy => p.eval_eq_of_transcript_eq
      (p.transcript_eq_transcript_iff.2 ⟨(mem_filter.1 hx).2, (mem_filter.1 hy).2⟩)⟩

end TauCeti.CommunicationComplexity
