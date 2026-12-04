/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.CategoryTheory.Filtration.Concentrated

/-!
# Dimensions of filtered vector spaces

Let `K` be a division ring. An exhaustive separated filtration of a vector space whose graded
pieces are finite-dimensional and vanish outside a finite set `s` is finite, the space is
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
  (hfin : ∀ p ∈ s, Module.Finite K ((gr (C := ModuleCat.{v} K) p).obj F))

include hzero hfin

/-- The steps `F^p` below a zero step are finite-dimensional, of dimension the sum of the
dimensions of the graded pieces `gr^q` with `q ≥ p`. -/
private lemma finite_and_finrank_step {b : ℤ} (hb : F.step (op b) = ⊥) (p : ℤ) (hpb : p ≤ b) :
    Module.Finite K (F.filtration.obj (op p)) ∧
      finrank K (F.filtration.obj (op p)) =
        ∑ q ∈ s, if p ≤ q then finrank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
  have hgr (q : ℤ) : Module.Finite K ((gr (C := ModuleCat.{v} K) q).obj F) :=
    if hq : q ∈ s then hfin q hq else ModuleCat.finite_of_isZero (hzero q hq)
  induction p, hpb using Int.leInductionDown with
  | base =>
    have hz := (F.step_eq_bot_iff _).1 hb
    have := ModuleCat.subsingleton_of_isZero hz
    refine ⟨inferInstance, ?_⟩
    rw [finrank_zero_of_subsingleton]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
    by_cases hbq : b ≤ q
    · simp only [hbq, ↓reduceIte]
      exact ModuleCat.finrank_eq_zero_of_isZero
        (@IsZero.of_epi _ _ _ _ _ ((grShortComplex q).obj F).g
          (F.shortExact_grShortComplex q).epi_g
          ((F.step_eq_bot_iff _).1 (F.step_eq_bot_of_le hbq hb)))
    · simp only [hbq, ↓reduceIte]
  | pred p _ ih =>
    obtain ⟨hfin', hrank⟩ := ih
    have hS := F.shortExact_grShortComplex (p - 1)
    have h₁ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₁ := by
      -- `X₁` is `F^{p-1+1}` by definition
      change Module.Finite K (F.filtration.obj (op (p - 1 + 1)))
      rwa [sub_add_cancel]
    have h₃ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₃ := hgr (p - 1)
    have h₂ : Module.Finite K ((grShortComplex (p - 1)).obj F).X₂ := by
      rw [← Module.rank_lt_aleph0_iff, hS.moduleCat_rank_eq_add]
      exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 K _) (Module.rank_lt_aleph0 K _)
    -- `X₂` is `F^{p-1}` by definition
    refine ⟨h₂, ?_⟩
    have hadd := hS.moduleCat_finrank_eq_add
    have hX₁ : finrank K ((grShortComplex (p - 1)).obj F).X₁ =
        finrank K (F.filtration.obj (op p)) := by
      -- `X₁` is `F^{p-1+1}` by definition
      change finrank K (F.filtration.obj (op (p - 1 + 1))) = _
      rw [sub_add_cancel]
    -- `X₂` is `F^{p-1}` by definition
    change finrank K ((grShortComplex (p - 1)).obj F).X₂ = _
    rw [hadd, hX₁, hrank]
    -- `X₃` is `gr^{p-1}` by definition
    change _ + finrank K ((gr (C := ModuleCat.{v} K) (p - 1)).obj F) = _
    have hgr' : finrank K ((gr (C := ModuleCat.{v} K) (p - 1)).obj F) =
        ∑ q ∈ s, if q = p - 1 then finrank K ((gr (C := ModuleCat.{v} K) q).obj F) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs with hp
      · rfl
      · exact ModuleCat.finrank_eq_zero_of_isZero (hzero _ hp)
    rw [hgr', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> lia

/-- **Dimension of a finitely filtered vector space.** An exhaustive separated filtration of a
vector space whose graded pieces `gr^p` are finite-dimensional and vanish for `p ∉ s` has a
finite-dimensional underlying space, of dimension the sum of the dimensions of the graded
pieces. -/
theorem finite_and_finrank_eq_sum_finrank_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    Module.Finite K F.X ∧
      finrank K F.X = ∑ p ∈ s, finrank K ((gr (C := ModuleCat.{v} K) p).obj F) := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  -- a lower bound of `s` at most `b + 1`
  set a := min a₀ (b + 1)
  have ha : a ∈ lowerBounds (s : Set ℤ) := fun q hq ↦ (min_le_left _ _).trans (ha₀ hq)
  have hle : a ≤ b + 1 := min_le_right _ _
  have htop : F.step (op a) = ⊤ := hE.step_eq_top_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := ha hps; lia
  have hbot : F.step (op (b + 1)) = ⊥ := hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := hb hps; lia
  obtain ⟨hfa, hra⟩ := F.finite_and_finrank_step s hzero hfin hbot a hle
  have := (F.step_eq_top_iff _).1 htop
  let e := (asIso (F.stepι (op a))).toLinearEquiv
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, hra]
  exact Finset.sum_congr rfl fun q hq ↦ by simp only [ha hq, ↓reduceIte]

end CategoryTheory.FilteredObject
