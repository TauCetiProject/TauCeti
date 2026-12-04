/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Exact
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.CategoryTheory.Filtration.Concentrated
public import TauCeti.CategoryTheory.Filtration.Finite

/-!
# Dimensions of filtered vector spaces

Let `K` be a division ring. If an exhaustive separated filtration of a vector space has
finite-dimensional graded pieces that vanish outside a finite set `s`, then the space is
finite-dimensional and its dimension is the sum of those of the graded pieces
(`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`).
-/

public section

open CategoryTheory Limits Opposite Module

universe v u

namespace CategoryTheory.FilteredObject

variable {K : Type u} [DivisionRing K]
  (F : FilteredObject (ModuleCat.{v} K) ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr (C := ModuleCat.{v} K) p).obj F))

include hzero

/-- If the step `F^b` is zero and every element of `s` is less than `b`, each step `F^p` with
`p ≤ b` has rank the sum of the ranks of the graded pieces `gr^q` with `q ≥ p`. -/
private lemma rank_step {b : ℤ} (hb : F.step (op b) = ⊥) (hsb : ∀ q ∈ s, q < b) (p : ℤ)
    (hpb : p ≤ b) :
    Module.rank K (F.filtration.obj (op p)) =
      ∑ q ∈ s, if p ≤ q then Module.rank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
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
    have hgr : Module.rank K ((gr (C := ModuleCat.{v} K) (p - 1)).obj F) =
        ∑ q ∈ s, if q = p - 1 then Module.rank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs with hp
      · rfl
      · have := ModuleCat.subsingleton_of_isZero (hzero _ hp)
        exact rank_subsingleton' _ _
    rw [hadd, hgr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> first | lia | simp

/-- **Dimension of a finitely filtered vector space.** An exhaustive separated filtration of a
vector space whose graded pieces `gr^p` are finite-dimensional and vanish for `p ∉ s` has a
finite-dimensional underlying space, of dimension the sum of the dimensions of the graded
pieces. -/
theorem finite_and_finrank_eq_sum_finrank_gr
    (hfin : ∀ p ∈ s, Module.Finite K ((gr (C := ModuleCat.{v} K) p).obj F))
    (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    Module.Finite K F.X ∧
      finrank K F.X = ∑ p ∈ s, finrank K ((gr (C := ModuleCat.{v} K) p).obj F) := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  -- a lower bound of `s` at most `b + 1`
  set a := min a₀ (b + 1)
  have ha : a ∈ lowerBounds (s : Set ℤ) := fun q hq ↦ (min_le_left _ _).trans (ha₀ hq)
  have htop : F.step (op a) = ⊤ := hE.step_eq_top_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := ha hps; lia
  have hbot : F.step (op (b + 1)) = ⊥ := hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := hb hps; lia
  have hgr (p : ℤ) : ModuleCat.isFG K ((gr (C := ModuleCat.{v} K) p).obj F) :=
    (ModuleCat.isFG_iff _).2 <|
      if hp : p ∈ s then hfin p hp else ModuleCat.finite_of_isZero (hzero p hp)
  have hX : Module.Finite K F.X :=
    (ModuleCat.isFG_iff _).1 ((IsFinite.mk htop hbot).prop_of_gr (ModuleCat.isFG K) hgr)
  refine ⟨hX, Nat.cast_injective (R := Cardinal.{v}) ?_⟩
  have := (F.step_eq_top_iff _).1 htop
  rw [finrank_eq_rank, ← (asIso (F.stepι (op a))).toLinearEquiv.rank_eq,
    F.rank_step s hzero hbot (fun q hq ↦ by have := hb hq; lia) a (min_le_right _ _),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have := hfin q hq
  simp only [ha hq, ↓reduceIte, finrank_eq_rank]

end CategoryTheory.FilteredObject
