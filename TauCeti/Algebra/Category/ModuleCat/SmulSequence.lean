/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Sequences of scalar multiplications of modules

A sequence of scalars gives a diagram of copies of a fixed module. Its transition maps are
scalar multiplication by products of consecutive terms. These diagrams present module
localizations as sequential colimits when, at every starting index, each denominator divides
some finite product of consecutive scalars beginning at that index.
-/

public section

open CategoryTheory Finset

universe v

namespace ModuleCat

variable {R : Type*} [CommRing R]

/-- The sequence of copies of `M` with transition `n → n + 1` given by scalar multiplication
by `a n`. This specializes Mathlib's `CategoryTheory.Functor.ofSequence`. The underlying module
of every stage is definitionally `M`. -/
abbrev smulSequence (M : ModuleCat.{v} R) (a : ℕ → R) : ℕ ⥤ ModuleCat.{v} R :=
  Functor.ofSequence (X := fun _ ↦ M) fun n ↦ ofHom (a n • LinearMap.id)

/-- The transition `i → j` multiplies by the product over the intervening interval. -/
@[simp↓]
theorem smulSequence_map_apply (M : ModuleCat.{v} R) (a : ℕ → R) {i j : ℕ} (h : i ≤ j)
    (x : M) : (M.smulSequence a).map (homOfLE h) x = (∏ k ∈ Ico i j, a k) • x := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [← homOfLE_comp hij (Nat.le_succ j)]
    simpa only [Functor.map_comp, comp_apply, ih, Functor.ofSequence_map_homOfLE_succ,
      hom_ofHom, LinearMap.smul_apply, LinearMap.id_apply, prod_Ico_succ_top hij, mul_smul]
      using smul_comm (a j) (∏ k ∈ Ico i j, a k) x

end ModuleCat
