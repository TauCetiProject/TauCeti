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
import TauCeti.LinearAlgebra.Exact

/-!
# The rank of the middle term of an exact pair

For an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, for instance a division ring, with `A` and `C` finitely generated, the rank of
`B` is at most the sum of the ranks of `A` and `C`
(`Function.Exact.finrank_le_finrank_add_finrank`).
The second map need not be surjective. More generally, the range of a map `W → B` has rank at most
that of its image in `C` plus the rank of `A` (`Function.Exact.finrank_range_le`, over a division
ring). When `A` and `C` are Noetherian, `B` is Noetherian too (`isNoetherian_of_range_eq_ker`),
hence finitely generated.
-/

public section

open Module

universe v

variable {R A C : Type*} {B : Type v} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}

/-- In an exact pair `A → B → C` of modules over a ring with `StrongRankCondition` and
`HasRankNullity`, with `A` and `C` finitely generated, the rank of `B` is at most the sum of the
ranks of `A` and `C`. -/
theorem Function.Exact.finrank_le_finrank_add_finrank [StrongRankCondition R]
    [HasRankNullity.{v} R] (h : Function.Exact f g) [Module.Finite R A] [Module.Finite R C] :
    finrank R B ≤ finrank R A + finrank R C := by
  rw [h.finrank_eq_finrank_range_add_finrank_range]
  exact add_le_add f.finrank_range_le (Submodule.finrank_le _)

/-- For an exact pair `A → B → C` of vector spaces and a map `u : W → B`, with `A` and `W`
finite-dimensional, the dimension of the range of `u` is at most that of the range of the composite
`W → B → C` plus the dimension of `A`: the kernel of `range u → C` lies in the image of `A`. -/
theorem Function.Exact.finrank_range_le {K A B C W : Type*} [DivisionRing K] [AddCommGroup A]
    [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup W]
    [Module K W] {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : Function.Exact f g) [Module.Finite K A]
    [Module.Finite K W] (u : W →ₗ[K] B) :
    finrank K (LinearMap.range u) ≤ finrank K (LinearMap.range (g ∘ₗ u)) + finrank K A := by
  rw [← (g.domRestrict (LinearMap.range u)).finrank_range_add_finrank_ker,
    LinearMap.range_domRestrict, ← LinearMap.range_comp]
  refine Nat.add_le_add_left ?_ _
  rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq]
  refine (Submodule.finrank_mono ?_).trans f.finrank_range_le
  rw [Submodule.map_comap_subtype, h.linearMap_ker_eq]
  exact inf_le_right
