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

/-- If the step `F^b` is zero and every element of `s` is less than `b`, each step `F^p` with
`p ≤ b` has rank the sum of the ranks of the graded pieces `gr^q` with `q ≥ p`. -/
private lemma rank_step {b : ℤ} (hb : F.step (op b) = ⊥) (hsb : ∀ q ∈ s, q < b) (p : ℤ)
    (hpb : p ≤ b) :
    Module.rank R (F.filtration.obj (op p)) =
      ∑ q ∈ s, if p ≤ q then Module.rank R ((gr (C := ModuleCat.{v} R) q).obj F) else 0 := by
  induction p, hpb using Int.leInductionDown with
  | base =>
    have := ModuleCat.subsingleton_of_isZero ((F.step_eq_bot_iff _).1 hb)
    rw [rank_subsingleton']
    refine (Finset.sum_eq_zero fun q hq ↦ ?_).symm
    have := hsb q hq
    simp only [show ¬b ≤ q by lia, ↓reduceIte]
  | pred p _ ih =>
    have hadd := (F.shortExact_grShortComplex (p - 1)).moduleCat_rank_eq_add
    rw [grShortComplex_obj_X₁, grShortComplex_obj_X₂, grShortComplex_obj_X₃, ← gr_obj,
      sub_add_cancel, ih] at hadd
    have hgr : Module.rank R ((gr (C := ModuleCat.{v} R) (p - 1)).obj F) =
        ∑ q ∈ s, if q = p - 1 then Module.rank R ((gr (C := ModuleCat.{v} R) q).obj F) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs with hp
      · rfl
      · have := ModuleCat.subsingleton_of_isZero (hzero _ hp)
        exact rank_subsingleton' _ _
    rw [hadd, hgr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> first | lia | simp

/-- **Dimension of a finitely filtered module.** Over a ring with the strong rank condition and
the rank-nullity property, an exhaustive separated filtration of a module whose graded pieces
`gr^p` are finitely generated and vanish for `p ∉ s` has a finitely generated underlying module,
whose finrank is the sum of the finranks of the graded pieces. -/
theorem finite_and_finrank_eq_sum_finrank_gr [StrongRankCondition R]
    (hfin : ∀ p ∈ s, Module.Finite R ((gr (C := ModuleCat.{v} R) p).obj F))
    (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    Module.Finite R F.X ∧
      finrank R F.X = ∑ p ∈ s, finrank R ((gr (C := ModuleCat.{v} R) p).obj F) := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  -- a lower bound of `s` at most `b + 1`
  set a := min a₀ (b + 1)
  have ha : a ∈ lowerBounds (s : Set ℤ) := fun q hq ↦ (min_le_left _ _).trans (ha₀ hq)
  have htop : F.step (op a) = ⊤ := hE.step_eq_top_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := ha hps; lia
  have hbot : F.step (op (b + 1)) = ⊥ := hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := hb hps; lia
  have hgr (p : ℤ) : ModuleCat.isFG R ((gr (C := ModuleCat.{v} R) p).obj F) :=
    (ModuleCat.isFG_iff _).2 <|
      if hp : p ∈ s then hfin p hp else ModuleCat.finite_of_isZero (hzero p hp)
  have hX : Module.Finite R F.X :=
    (ModuleCat.isFG_iff _).1 ((IsFinite.mk htop hbot).prop_of_gr (ModuleCat.isFG R) hgr)
  refine ⟨hX, Nat.cast_injective (R := Cardinal.{v}) ?_⟩
  have := (F.step_eq_top_iff _).1 htop
  rw [finrank_eq_rank, ← (asIso (F.stepι (op a))).toLinearEquiv.rank_eq,
    F.rank_step s hzero hbot (fun q hq ↦ by have := hb hq; lia) a (min_le_right _ _),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have := hfin q hq
  simp only [ha hq, ↓reduceIte, finrank_eq_rank]

end CategoryTheory.FilteredObject
