/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.CategoryTheory.Filtration.Concentrated
import Mathlib.Data.Set.Finite.Lattice

/-!
# Additive invariants of finitely filtered objects

Let `F` be a decreasing filtration, indexed by integers, of an object `X` of an abelian category,
and suppose that the graded pieces `gr^p` vanish for `p` outside a finite set `s`. If `F` is
exhaustive and separated, it starts at `X` and ends at zero
(`CategoryTheory.FilteredObject.exists_step_eq_top_and_step_eq_bot`).

Let `φ` be a function on the objects with values in a commutative monoid that is additive on short
exact sequences and zero on zero objects, such as the length, or the rank of modules over a ring
with rank-nullity. Then `φ X = ∑ p ∈ s, φ (gr^p)`
(`CategoryTheory.FilteredObject.apply_eq_sum_apply_gr`).
-/

public section

open CategoryTheory Limits Opposite
open scoped ZeroObject

universe v u

namespace CategoryTheory.FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C] (F : FilteredObject C ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr p).obj F))

include hzero

/-- An exhaustive separated filtration whose graded pieces vanish outside a finite set `s` is the
whole object at some step `a` and zero at some step `b`, with `s` contained in `[a, b)`. -/
theorem exists_step_eq_top_and_step_eq_bot (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    ∃ a b, a ≤ b ∧ (∀ q ∈ s, a ≤ q ∧ q < b) ∧ F.step (op a) = ⊤ ∧ F.step (op b) = ⊥ := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  have ha (q : ℤ) (hq : q ∈ s) : min a₀ (b + 1) ≤ q := (min_le_left _ _).trans (ha₀ hq)
  refine ⟨min a₀ (b + 1), b + 1, min_le_right _ _,
    fun q hq ↦ ⟨ha q hq, Int.lt_add_one_of_le (hb hq)⟩,
    hE.step_eq_top_of_forall_isZero_gr fun p hp ↦ hzero p fun hps ↦ ?_,
    hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦ hzero p fun hps ↦ ?_⟩
  · have := ha p hps
    lia
  · have := hb hps
    lia

variable {N : Type*} [AddCommMonoid N] (φ : C → N) (hφ₀ : ∀ X, IsZero X → φ X = 0)
  (hφ : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃)

include hφ₀ hφ

/-- If the step `F^b` is zero and every element of `s` is less than `b`, the value of `φ` on each
step `F^p` with `p ≤ b` is the sum of its values on the graded pieces `gr^q` with `q ≥ p`. -/
private lemma apply_step {b : ℤ} (hb : F.step (op b) = ⊥) (hsb : ∀ q ∈ s, q < b) (p : ℤ)
    (hpb : p ≤ b) :
    φ (F.filtration.obj (op p)) = ∑ q ∈ s with p ≤ q, φ ((gr q).obj F) := by
  induction p, hpb using Int.leInductionDown with
  | base =>
    rw [hφ₀ _ ((F.step_eq_bot_iff _).1 hb), Finset.sum_eq_zero]
    intro q hq
    have := hsb q (Finset.mem_filter.1 hq).1
    have := (Finset.mem_filter.1 hq).2
    lia
  | pred p _ ih =>
    have hadd := hφ _ (F.shortExact_grShortComplex (p - 1))
    rw [grShortComplex_obj_X₁, grShortComplex_obj_X₂, grShortComplex_obj_X₃, ← gr_obj,
      sub_add_cancel, ih] at hadd
    rw [hadd]
    by_cases hp : p - 1 ∈ s
    · have hs : s.filter (p - 1 ≤ ·) = insert (p - 1) (s.filter (p ≤ ·)) := by
        ext q
        grind
      rw [hs, Finset.sum_insert (by grind), add_comm]
    · rw [hφ₀ _ (hzero _ hp), add_zero]
      refine Finset.sum_congr (Finset.filter_congr fun q hq ↦ ?_) fun _ _ ↦ rfl
      have : q ≠ p - 1 := fun h ↦ hp (h ▸ hq)
      lia

/-- **Additive invariants of a finitely filtered object.** Let `φ` be zero on zero objects and
additive on short exact sequences. If the graded pieces `gr^p` of an exhaustive separated filtration
vanish for `p ∉ s`, the value of `φ` on the underlying object is the sum of its values on the graded
pieces. -/
theorem apply_eq_sum_apply_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    φ F.X = ∑ p ∈ s, φ ((gr p).obj F) := by
  obtain ⟨a, b, hab, hs, htop, hbot⟩ := F.exists_step_eq_top_and_step_eq_bot s hzero hE hS
  have := (F.step_eq_top_iff _).1 htop
  -- `φ` is invariant under isomorphisms, as the sequence `F^a ⟶ X ⟶ 0` is exact
  have hX : φ F.X = φ (F.filtration.obj (op a)) := by
    have h : (ShortComplex.mk (F.stepι (op a)) (0 : F.X ⟶ 0) comp_zero).ShortExact :=
      .mk' ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance) inferInstance
        ((isZero_zero C).epi _)
    simpa [hφ₀ _ (isZero_zero C)] using hφ _ h
  rw [hX, F.apply_step s hzero φ hφ₀ hφ hbot (fun q hq ↦ (hs q hq).2) a hab,
    Finset.filter_true_of_mem fun q hq ↦ (hs q hq).1]

end CategoryTheory.FilteredObject
