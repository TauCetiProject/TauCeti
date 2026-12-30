/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.CategoryTheory.Filtration.Concentrated
public import TauCeti.CategoryTheory.Filtration.Finite
import TauCeti.CategoryTheory.Filtration.Additive

/-!
# Dimensions of filtered modules

Let `R` be a ring with the strong rank condition and the rank-nullity property
(`HasRankNullity`), such as a division ring or a commutative domain. If an exhaustive separated
filtration of an `R`-module has finitely generated graded pieces that vanish outside a finite set
`s`, then the module is finitely generated and its finrank is the sum of those of the graded
pieces (`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`). Over a division
ring this is the dimension count for a finitely filtered vector space.
-/

public section

open CategoryTheory Limits Opposite Module

universe v u

namespace CategoryTheory.FilteredObject

variable {R : Type u} [Ring R] [HasRankNullity.{v} R]
  (F : FilteredObject (ModuleCat.{v} R) ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr (C := ModuleCat.{v} R) p).obj F))

include hzero

/-- **Dimension of a finitely filtered module.** Over a ring with the strong rank condition and
the rank-nullity property, an exhaustive separated filtration of a module whose graded pieces
`gr^p` are finitely generated and vanish for `p ∉ s` has a finitely generated underlying module,
whose finrank is the sum of the finranks of the graded pieces. -/
theorem finite_and_finrank_eq_sum_finrank_gr [StrongRankCondition R]
    (hfin : ∀ p ∈ s, Module.Finite R ((gr (C := ModuleCat.{v} R) p).obj F))
    (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    Module.Finite R F.X ∧
      finrank R F.X = ∑ p ∈ s, finrank R ((gr (C := ModuleCat.{v} R) p).obj F) := by
  obtain ⟨_, _, -, -, htop, hbot⟩ := F.exists_step_eq_top_and_step_eq_bot s hzero hE hS
  have hgr (p : ℤ) : ModuleCat.isFG R ((gr (C := ModuleCat.{v} R) p).obj F) :=
    (ModuleCat.isFG_iff _).2 <|
      if hp : p ∈ s then hfin p hp else ModuleCat.finite_of_isZero (hzero p hp)
  have hX : Module.Finite R F.X :=
    (ModuleCat.isFG_iff _).1 ((IsFinite.mk htop hbot).prop_of_gr (ModuleCat.isFG R) hgr)
  refine ⟨hX, Nat.cast_injective (R := Cardinal.{v}) ?_⟩
  rw [finrank_eq_rank, F.apply_eq_sum_apply_gr s hzero (fun M : ModuleCat.{v} R ↦ Module.rank R M)
    (fun M hM ↦ have := ModuleCat.subsingleton_of_isZero hM; rank_subsingleton' _ _)
    (fun _ h ↦ h.moduleCat_rank_eq_add) hE hS, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have := hfin q hq
  exact (finrank_eq_rank _ _).symm

end CategoryTheory.FilteredObject
