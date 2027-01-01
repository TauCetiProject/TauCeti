/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Exceptional sequences in an abelian category

An exceptional sequence consists of objects with division endomorphism rings and
vanishing positive self-extensions. All extensions from a later term to an earlier
term vanish, including morphisms in degree zero. We use the strict relation on
the indices so that a finite sequence can be indexed by any finite linear order.

## References

* H. Krause, [Highest weight categories and recollements](https://arxiv.org/abs/1506.01485v3),
  Definition 5.1.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti

universe t u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C] {I : Type w}

/-- An exceptional sequence in the sense of Krause. Only pairs ordered by the strict
relation enter the vanishing condition between terms. -/
structure IsExceptionalSequence [LT I] (E : I → C) : Prop where
  /-- The endomorphism ring of each object is nontrivial. -/
  not_isZero (i : I) : ¬ IsZero (E i)
  /-- Every nonzero endomorphism is invertible. -/
  isIso_of_ne_zero (i : I) (f : E i ⟶ E i) : f ≠ 0 → IsIso f
  /-- Each object has no positive self-extensions. -/
  self_ext_eq_zero (i : I) {n : ℕ} (x : Ext.{t} (E i) (E i) (n + 1)) : x = 0
  /-- Extensions from a later term to an earlier term vanish in all degrees. -/
  ext_eq_zero {i j : I} (hji : j < i) {n : ℕ} (x : Ext.{t} (E i) (E j) n) : x = 0

namespace IsExceptionalSequence

variable {E : I → C} {i j : I}

/-- There are no nonzero maps from a later term to an earlier term. -/
theorem hom_eq_zero [LT I] (h : IsExceptionalSequence.{t} E) (hji : j < i)
    (f : E i ⟶ E j) : f = 0 :=
  (Ext.mk₀_eq_zero_iff f).mp (h.ext_eq_zero hji (Ext.mk₀ f))

/-- In positive degrees the vanishing also holds on the diagonal. -/
theorem positive_ext_eq_zero_of_le [PartialOrder I] (h : IsExceptionalSequence.{t} E)
    (hji : j ≤ i) {n : ℕ} (x : Ext.{t} (E i) (E j) (n + 1)) : x = 0 := by
  obtain hlt | rfl := hji.lt_or_eq
  · exact h.ext_eq_zero hlt x
  · exact h.self_ext_eq_zero _ x

end IsExceptionalSequence

end TauCeti
