/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Exact

/-!
# The rank of the middle term of an exact pair

For an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, for instance a division ring, with `A` and `C` finitely generated, the rank of
`B` is at most the sum of the ranks of `A` and `C`
(`Function.Exact.finrank_le_finrank_add_finrank`). For the cardinal rank this needs no finiteness
(`Function.Exact.rank_le_rank_add_rank`).
The second map need not be surjective. More generally, the range of a map `W → B` has rank at most
that of its image in `C` plus the rank of `A` (`Function.Exact.finrank_range_le`). When `A` and `C`
are Noetherian, `B` is Noetherian too (`isNoetherian_of_range_eq_ker`), hence finitely generated.
-/

public section

open Module

universe v

variable {R A C : Type*} {B : Type v} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- In an exact pair `A → B → C` of modules over a ring with `HasRankNullity`, the rank of `B`, as a
cardinal, is at most the sum of the ranks of `A` and `C`. No module has to be finitely generated. -/
theorem Function.Exact.rank_le_rank_add_rank [HasRankNullity.{v} R] {A B C : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) :
    Module.rank R B ≤ Module.rank R A + Module.rank R C := by
  rw [← g.rank_range_add_rank_ker, h.linearMap_ker_eq, add_comm]
  exact add_le_add (rank_range_le f) (Submodule.rank_le _)

/-- In an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `A` and `C` finitely generated, the rank of `B` is at most the sum of the
ranks of `A` and `C`. -/
theorem Function.Exact.finrank_le_finrank_add_finrank [StrongRankCondition R]
    [HasRankNullity.{v} R] (h : Function.Exact f g) [Module.Finite R A] [Module.Finite R C] :
    finrank R B ≤ finrank R A + finrank R C := by
  rw [h.finrank_eq_finrank_range_add_finrank_range]
  exact add_le_add f.finrank_range_le (Submodule.finrank_le _)

/-- For an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, and a map `u : W → B`, with `A` and `W` finitely generated, the rank of the range
of `u` is at most that of the range of the composite `W → B → C` plus the rank of `A`: the kernel
of `range u → C` lies in the image of `A`. -/
theorem Function.Exact.finrank_range_le [StrongRankCondition R] [HasRankNullity.{v} R]
    {W : Type*} [AddCommGroup W] [Module R W] (h : Function.Exact f g) [Module.Finite R A]
    [Module.Finite R W] (u : W →ₗ[R] B) :
    finrank R (LinearMap.range u) ≤ finrank R (LinearMap.range (g ∘ₗ u)) + finrank R A := by
  rw [← g.finrank_map_add_finrank_inf_ker (LinearMap.range u), ← LinearMap.range_comp,
    h.linearMap_ker_eq]
  exact Nat.add_le_add_left ((Submodule.finrank_mono inf_le_right).trans f.finrank_range_le) _
