/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic

import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Perfect sets in an association scheme

For a class function `rel : X → X → Fin (d + 1)` and a set `I` of classes, a set `Y` of points is
`I`-perfect (`TauCeti.Scheme.IsPerfectSet`) when every point lies in a class of `I` with exactly
one point of `Y`; that is, the `I`-spheres `{x | rel y x ∈ I}` about the points `y ∈ Y` partition
`X`. On an association scheme the `I`-sphere about every point has `∑_(i ∈ I) v_i` points, which
gives the sphere-packing identity.

## Main definitions

* `TauCeti.Scheme.IsPerfectSet`: `Y` is `I`-perfect for `rel`.

## Main results

* `TauCeti.Scheme.IsPerfectSet.card_mul_sum_valency`: on an association scheme an `I`-perfect
  set `Y` has `|Y| ∑_(i ∈ I) v_i = |X|`.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §2.5, p. 56.

The definition and the counting argument are adapted from `IsPerfect` and
`IsPerfect.card_mul_sum_valency` in
`ASGT/AssociationSchemesAndDistanceRegularGraphs/PerfectCodes.lean` of lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Finset

namespace TauCeti.Scheme

variable {X : Type*} {d : ℕ}

/-- A set `Y` of points is **`I`-perfect** for the class function `rel` when every point `x` is
in a class of `I` with exactly one point of `Y`, that is, there is exactly one `y ∈ Y` with
`rel y x ∈ I`. -/
def IsPerfectSet (rel : X → X → Fin (d + 1)) (I : Finset (Fin (d + 1))) (Y : Finset X) : Prop :=
  ∀ x, ∃! y, y ∈ Y ∧ rel y x ∈ I

/-- Unfolds `IsPerfectSet`: every point is in a class of `I` with exactly one point of `Y`. -/
theorem isPerfectSet_iff {rel : X → X → Fin (d + 1)} {I : Finset (Fin (d + 1))}
    {Y : Finset X} : IsPerfectSet rel I Y ↔ ∀ x, ∃! y, y ∈ Y ∧ rel y x ∈ I :=
  Iff.rfl

/-- **Sphere packing in an association scheme.** If `Y` is an `I`-perfect set of an association
scheme with valencies `v_i`, then `|Y| ∑_(i ∈ I) v_i = |X|`. -/
theorem IsPerfectSet.card_mul_sum_valency [Fintype X] {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {I : Finset (Fin (d + 1))} {Y : Finset X}
    (hY : IsPerfectSet rel I Y) :
    (#Y : ℝ) * ∑ i ∈ I, valency rel i = Fintype.card X := by
  -- The `I`-sphere about every point has `∑_(i ∈ I) v_i` points.
  have hsphere (y : X) : (#{x | rel y x ∈ I} : ℝ) = ∑ i ∈ I, valency rel i := by
    rw [card_eq_sum_card_fiberwise (s := {x | rel y x ∈ I}) (f := rel y) (t := I)
      fun x hx ↦ (mem_filter.1 hx).2,
      Nat.cast_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [h.valency_eq_card i y, filter_filter]
    congr 2
    exact filter_congr fun x _ ↦ ⟨And.right, fun hx ↦ ⟨hx ▸ hi, hx⟩⟩
  rw [← card_univ, ← sum_card_filter_eq_card_of_existsUnique (s := Y) (t := univ)
      (r := fun y x ↦ rel y x ∈ I) fun x _ ↦ hY x, Nat.cast_sum,
    sum_congr rfl fun y _ ↦ hsphere y, sum_const, nsmul_eq_mul]

end TauCeti.Scheme
