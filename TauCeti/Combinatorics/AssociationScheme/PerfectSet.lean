/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Matrix.DotProduct

/-!
# Perfect sets in an association scheme

For a class function `rel : X → X → Fin (d + 1)` and a set `I` of classes, a set `Y` of points is
`I`-perfect (`TauCeti.IsPerfectSet`) when every point lies in a class of `I` with exactly
one point of `Y`; that is, the `I`-spheres `{x | rel y x ∈ I}` about the points `y ∈ Y` partition
`X`. On an association scheme the `I`-sphere about every point has `∑_(i ∈ I) v_i` points, which
gives the sphere-packing identity.

## Main definitions

* `TauCeti.IsPerfectSet`: `Y` is `I`-perfect for `rel`.

## Main results

* `TauCeti.IsPerfectSet.card_mul_sum_valency`: on an association scheme an `I`-perfect
  set `Y` has `|Y| ∑_(i ∈ I) v_i = |X|`.
* `TauCeti.isPerfectSet_iff_vecMul_sum_adjMat`: `Y` is `I`-perfect exactly when
  `χᵀ ∑_(i ∈ I) A_i = 𝟙ᵀ` for its characteristic vector `χ` and the adjacency matrices `A_i`.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §2.5, p. 56.

The definition and the counting argument are adapted from `IsPerfect` and
`IsPerfect.card_mul_sum_valency` in
`ASGT/AssociationSchemesAndDistanceRegularGraphs/PerfectCodes.lean` of lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Finset Matrix

namespace TauCeti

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
    rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ ↦ (h.valency_eq_card i y).symm
  obtain ⟨y₀⟩ := h.nonempty
  have hcount := card_mul_eq_card_mul (s := Y) (t := univ) (fun y x ↦ rel y x ∈ I)
    (m := #{x | rel y₀ x ∈ I})
    (fun y _ ↦ Nat.cast_inj.mp ((hsphere y).trans (hsphere y₀).symm))
    fun x _ ↦ card_eq_one_iff_existsUnique.2 (by
      simpa only [mem_bipartiteBelow] using hY x)
  simpa only [Nat.cast_mul, Nat.cast_one, hsphere, card_univ, mul_one] using
    congrArg (Nat.cast : ℕ → ℝ) hcount

/-- Perfection in terms of the adjacency matrices `A_i` of the classes: for any class function,
`Y` is `I`-perfect if and only if `χᵀ ∑_(i ∈ I) A_i = 𝟙ᵀ`, where `χ` is the characteristic vector
of `Y` and `𝟙` is the all-ones vector. -/
theorem isPerfectSet_iff_vecMul_sum_adjMat [Fintype X] [DecidableEq X]
    {rel : X → X → Fin (d + 1)} {I : Finset (Fin (d + 1))} {Y : Finset X} :
    IsPerfectSet rel I Y ↔
      (fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ᵥ* (∑ i ∈ I, adjMat rel i) = 1 := by
  -- The entry at `x` counts the points of `Y` that are in a class of `I` with `x`.
  have hentry (x : X) : ((fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ᵥ* (∑ i ∈ I, adjMat rel i)) x =
      #{y ∈ Y | rel y x ∈ I} := by
    have hsum : ∑ i ∈ I, adjMat rel i =
        Matrix.of fun y x ↦ if rel y x ∈ I then (1 : ℝ) else 0 := by
      rw [← sum_smul_adjMat rel (fun i ↦ if i ∈ I then 1 else 0)]
      simp [ite_smul]
    rw [hsum, Matrix.vecMul_apply]
    have hχ : (fun y ↦ if y ∈ Y then (1 : ℝ) else 0) = (Y : Set X).indicator 1 := by
      ext y
      simp [Set.indicator]
    rw [hχ, Matrix.indicator_one_dotProduct]
    simp only [Matrix.col_apply, Matrix.of_apply]
    exact sum_boole _ _
  simp only [isPerfectSet_iff, funext_iff, hentry, Pi.one_apply, Nat.cast_eq_one,
    card_eq_one_iff_existsUnique, mem_filter]

/-- For a symmetric class function, perfection is equivalent to the sum of the adjacency matrices
in `I` sending the characteristic column of `Y` to the all-ones vector. -/
theorem isPerfectSet_iff_sum_adjMat_mulVec [Fintype X] [DecidableEq X]
    {rel : X → X → Fin (d + 1)} (hcomm : ∀ x y, rel x y = rel y x)
    {I : Finset (Fin (d + 1))} {Y : Finset X} :
    IsPerfectSet rel I Y ↔
      (∑ i ∈ I, adjMat rel i) *ᵥ (fun x ↦ if x ∈ Y then (1 : ℝ) else 0) = 1 := by
  rw [isPerfectSet_iff_vecMul_sum_adjMat, ← mulVec_transpose, transpose_sum]
  have htranspose (i : Fin (d + 1)) : (adjMat rel i)ᵀ = adjMat rel i := by
    ext x y
    rw [transpose_apply, adjMat_apply, adjMat_apply, hcomm]
  simp_rw [htranspose]

end TauCeti
