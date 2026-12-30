/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Filtration.Concentrated
import Mathlib.Data.ENat.BigOperators
import TauCeti.CategoryTheory.Filtration.Additive

/-!
# The length of a finitely filtered object

Let `F` be a decreasing filtration, indexed by integers, of an object `X` of an abelian category,
and suppose that the graded pieces `gr^p` vanish for `p` outside a finite set `s`. If `F` is
exhaustive and separated, then `length X = ∑ p ∈ s, length (gr^p)` in `ℕ∞`
(`CategoryTheory.FilteredObject.length_eq_sum_length_gr`). So `X` has finite length exactly when
all graded pieces have (`CategoryTheory.FilteredObject.length_ne_top_iff`).

The corresponding formula for the finrank of modules, for finitely generated graded pieces over a
ring with rank-nullity and the strong rank condition, is
`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C] (F : FilteredObject C ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr p).obj F))

include hzero

/-- **Length of a finitely filtered object.** If the graded pieces `gr^p` of an exhaustive separated
filtration vanish for `p ∉ s`, the length of the underlying object is the sum of the lengths of the
graded pieces. -/
theorem length_eq_sum_length_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    length F.X = ∑ p ∈ s, length ((gr p).obj F) :=
  F.apply_eq_sum_apply_gr s hzero length (fun _ ↦ length_eq_zero_iff.2)
    (fun _ ↦ length_eq_add_of_shortExact) hE hS

/-- An object with an exhaustive separated filtration whose graded pieces vanish outside a finite
set has finite length exactly when all graded pieces have finite length. -/
theorem length_ne_top_iff (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    length F.X ≠ ⊤ ↔ ∀ p, length ((gr p).obj F) ≠ ⊤ := by
  rw [F.length_eq_sum_length_gr s hzero hE hS, ENat.sum_ne_top]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ h p⟩
  by_cases hp : p ∈ s
  · exact h p hp
  · rw [length_eq_zero_iff.2 (hzero p hp)]
    exact ENat.zero_ne_top

end CategoryTheory.FilteredObject
