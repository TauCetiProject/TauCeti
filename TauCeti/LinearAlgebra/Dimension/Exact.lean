/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.LinearAlgebra.Exact

/-!
# The middle term of an exact pair with finite ends

For an exact pair `A → B → C` of modules, the middle term `B` is finitely generated when `A` is
finitely generated and `C` is Noetherian (`Module.Finite.of_exact_of_isNoetherian`). Unlike
`Module.Finite.of_exact`, the second map need not be surjective. Over a ring with
`StrongRankCondition` and `HasRankNullity`, for instance a division ring, the rank of `B` is then at
most the sum of the ranks of `A` and `C` (`Function.Exact.finrank_le_finrank_add_finrank`).
-/

public section

open Module

universe v

variable {R A C : Type*} {B : Type v} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- If `A → B → C` is exact, with `A` finitely generated and `C` Noetherian, then `B` is finitely
generated. -/
theorem Module.Finite.of_exact_of_isNoetherian (h : Function.Exact f g) [Module.Finite R A]
    [IsNoetherian R C] : Module.Finite R B := by
  have : Module.Finite R (LinearMap.ker g) := h.linearMap_ker_eq ▸ inferInstance
  have : Module.Finite R (B ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

/-- In an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `A` and `C` finitely generated, the rank of `B` is at most the sum of the
ranks of `A` and `C`. -/
theorem Function.Exact.finrank_le_finrank_add_finrank [StrongRankCondition R]
    [HasRankNullity.{v} R] (h : Function.Exact f g) [Module.Finite R A] [Module.Finite R C] :
    finrank R B ≤ finrank R A + finrank R C := by
  rw [h.finrank_eq_finrank_range_add_finrank_range]
  exact add_le_add f.finrank_range_le (Submodule.finrank_le _)
