/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CommunicationComplexity.Rectangle
import Mathlib.Order.Lattice.Nat

/-!
# The partition number and the partition bound

For finite `X` and `Y`, the partition number `χ(f)` of `f : X → Y → Bool` is the least number of
parts of a partition of `X × Y` into monochromatic rectangles of `f`. The partition into single
pairs is such a partition, so the least number is attained and `χ(f) ≤ |X| · |Y|`. The leaves of
a protocol of depth `D(f)` that computes `f` give such a partition with at most `2 ^ D(f)`
parts, so `χ(f) ≤ 2 ^ D(f)`, that is `D(f) ≥ log₂ χ(f)`.

## Main definitions

* `TauCeti.CommunicationComplexity.partitionNumber f`: the partition number `χ(f)`.

## Main statements

* `Finpartition.partitionNumber_le_card_parts`: a partition into monochromatic rectangles has at
  least `χ(f)` parts.
* `TauCeti.CommunicationComplexity.exists_finpartition_card_eq_partitionNumber`: some partition
  into monochromatic rectangles has exactly `χ(f)` parts.
* `TauCeti.CommunicationComplexity.partitionNumber_le_card_mul_card`: `χ(f) ≤ |X| · |Y|`.
* `TauCeti.CommunicationComplexity.partitionNumber_le_two_pow_commComplexity`: the partition
  bound `χ(f) ≤ 2 ^ D(f)`.

## References

* Troy Lee and Adi Shraibman, *Lower Bounds in Communication Complexity*, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, Definition 2.2, p. 14, and Theorem 2.1, p. 15.
* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, Chapter 12, Definition 12.6 and Theorem 12.7, p. 12.4.
-/

public section

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

namespace TauCeti.CommunicationComplexity

/-- The partition number `χ(f)`: the least number of parts of a partition of `X × Y` into
nonempty monochromatic rectangles. The partition into singletons shows that the set is
nonempty. -/
noncomputable def partitionNumber (f : X → Y → Bool) : ℕ :=
  sInf {k | ∃ P : Finpartition (univ : Finset (X × Y)),
    P.parts.card = k ∧ ∀ R ∈ P.parts, IsMonoRectangle f R}

end TauCeti.CommunicationComplexity

namespace Finpartition

open TauCeti.CommunicationComplexity

/-- A partition of `X × Y` into monochromatic rectangles of `f` has at least `χ(f)` parts. -/
theorem partitionNumber_le_card_parts {f : X → Y → Bool}
    (P : Finpartition (univ : Finset (X × Y))) (hP : ∀ R ∈ P.parts, IsMonoRectangle f R) :
    partitionNumber f ≤ P.parts.card :=
  Nat.sInf_le ⟨P, rfl, hP⟩

end Finpartition

namespace TauCeti.CommunicationComplexity

/-- The parts of the partition of `X × Y` into single pairs are monochromatic rectangles. -/
private theorem isMonoRectangle_of_mem_parts_bot (f : X → Y → Bool) {R : Finset (X × Y)}
    (hR : R ∈ (⊥ : Finpartition (univ : Finset (X × Y))).parts) : IsMonoRectangle f R := by
  obtain ⟨q, -, rfl⟩ := Finpartition.mem_bot_iff.1 hR
  exact isMonoRectangle_singleton f q

/-- Some partition of `X × Y` into monochromatic rectangles of `f` has exactly `χ(f)` parts. -/
theorem exists_finpartition_card_eq_partitionNumber (f : X → Y → Bool) :
    ∃ P : Finpartition (univ : Finset (X × Y)),
      P.parts.card = partitionNumber f ∧ ∀ R ∈ P.parts, IsMonoRectangle f R :=
  Nat.sInf_mem (s := {k | ∃ P : Finpartition (univ : Finset (X × Y)),
    P.parts.card = k ∧ ∀ R ∈ P.parts, IsMonoRectangle f R})
    ⟨_, ⊥, rfl, fun _ => isMonoRectangle_of_mem_parts_bot f⟩

/-- The partition number is at most `|X| · |Y|`, the number of parts of the partition into
single pairs. -/
theorem partitionNumber_le_card_mul_card (f : X → Y → Bool) :
    partitionNumber f ≤ Fintype.card X * Fintype.card Y := by
  rw [← Fintype.card_prod, ← card_univ, ← Finpartition.card_bot]
  exact Finpartition.partitionNumber_le_card_parts ⊥ fun _ => isMonoRectangle_of_mem_parts_bot f

/-- The partition bound: `χ(f) ≤ 2 ^ D(f)`, that is `D(f) ≥ log₂ χ(f)`. -/
theorem partitionNumber_le_two_pow_commComplexity (f : X → Y → Bool) :
    partitionNumber f ≤ 2 ^ commComplexity f := by
  obtain ⟨p₀, hp₀, -⟩ := Protocol.exists_eval_eq_and_depth_le_clog (Y := Y) f
  obtain ⟨p, hp, hd⟩ := Protocol.exists_eval_eq_and_depth_eq_commComplexity ⟨p₀, hp₀⟩
  obtain ⟨P, hcard, hP⟩ := p.exists_finpartition_isMonoRectangle
  -- the output of `p` is `f`, so the parts are monochromatic rectangles of `f`
  have hf : (fun x y => p.eval x y) = f := funext₂ hp
  rw [hf] at hP
  exact (P.partitionNumber_le_card_parts hP).trans (hd ▸ hcard)

end TauCeti.CommunicationComplexity
