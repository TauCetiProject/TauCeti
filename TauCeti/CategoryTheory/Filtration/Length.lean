/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Length
public import TauCeti.CategoryTheory.Filtration.Concentrated
public import TauCeti.CategoryTheory.Filtration.Finite
import Mathlib.Data.ENat.BigOperators

/-!
# The length of a finitely filtered object

Let `F` be a decreasing filtration, indexed by integers, of an object `X` of an abelian category,
and suppose that the graded pieces `gr^p` vanish for `p` outside a finite set `s`. If `F` is
exhaustive and separated, then `length X = ∑ p ∈ s, length (gr^p)` in `ℕ∞`
(`CategoryTheory.FilteredObject.length_eq_sum_length_gr`). So `X` has finite length exactly when
all graded pieces have (`CategoryTheory.FilteredObject.length_ne_top_iff`).

For modules over a ring with rank-nullity, the same count for ranks is
`CategoryTheory.FilteredObject.finite_and_finrank_eq_sum_finrank_gr`.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C] (F : FilteredObject C ℤᵒᵖ) (s : Finset ℤ)
  (hzero : ∀ p ∉ s, IsZero ((gr p).obj F))

include hzero

/-- If the step `F^b` is zero and every element of `s` is less than `b`, the length of each step
`F^p` with `p ≤ b` is the sum of the lengths of the graded pieces `gr^q` with `q ≥ p`. -/
private lemma length_step {b : ℤ} (hb : F.step (op b) = ⊥) (hsb : ∀ q ∈ s, q < b) (p : ℤ)
    (hpb : p ≤ b) :
    length (F.filtration.obj (op p)) = ∑ q ∈ s with p ≤ q, length ((gr q).obj F) := by
  induction p, hpb using Int.leInductionDown with
  | base =>
    rw [length_eq_zero_iff.2 ((F.step_eq_bot_iff _).1 hb), Finset.sum_eq_zero]
    intro q hq
    have := hsb q (Finset.mem_filter.1 hq).1
    have := (Finset.mem_filter.1 hq).2
    lia
  | pred p _ ih =>
    have hadd := length_eq_add_of_shortExact (F.shortExact_grShortComplex (p - 1))
    rw [grShortComplex_obj_X₁, grShortComplex_obj_X₂, grShortComplex_obj_X₃, ← gr_obj,
      sub_add_cancel, ih] at hadd
    rw [hadd]
    by_cases hp : p - 1 ∈ s
    · have hs : s.filter (p - 1 ≤ ·) = insert (p - 1) (s.filter (p ≤ ·)) := by
        ext q
        grind
      rw [hs, Finset.sum_insert (by simp), add_comm]
    · rw [length_eq_zero_iff.2 (hzero _ hp), add_zero]
      refine Finset.sum_congr (Finset.filter_congr fun q hq ↦ ?_) fun _ _ ↦ rfl
      have : q ≠ p - 1 := fun h ↦ hp (h ▸ hq)
      lia

/-- **Length of a finitely filtered object.** If the graded pieces `gr^p` of an exhaustive separated
filtration vanish for `p ∉ s`, the length of the underlying object is the sum of the lengths of the
graded pieces. -/
theorem length_eq_sum_length_gr (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    length F.X = ∑ p ∈ s, length ((gr p).obj F) := by
  obtain ⟨a₀, ha₀⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  -- a lower bound of `s` at most `b + 1`
  set a := min a₀ (b + 1)
  have ha : a ∈ lowerBounds (s : Set ℤ) := fun q hq ↦ (min_le_left _ _).trans (ha₀ hq)
  have htop : F.step (op a) = ⊤ := hE.step_eq_top_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := ha hps; lia
  have hbot : F.step (op (b + 1)) = ⊥ := hS.step_eq_bot_of_forall_isZero_gr fun p hp ↦
    hzero p fun hps ↦ by have := hb hps; lia
  have := (F.step_eq_top_iff _).1 htop
  rw [← (asIso (F.stepι (op a))).length_eq,
    F.length_step s hzero hbot (fun q hq ↦ by have := hb hq; lia) a (min_le_right _ _),
    Finset.filter_true_of_mem fun q hq ↦ ha hq]

/-- An object with an exhaustive separated filtration whose graded pieces vanish outside a finite
set has finite length exactly when all graded pieces have finite length. -/
theorem length_ne_top_iff (hE : F.IsExhaustive) (hS : F.IsSeparated) :
    length F.X ≠ ⊤ ↔ ∀ p, length ((gr p).obj F) ≠ ⊤ := by
  rw [F.length_eq_sum_length_gr s hzero hE hS, ENat.sum_ne_top]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ h p⟩
  by_cases hp : p ∈ s
  · exact h p hp
  · rw [length_eq_zero_iff.2 (hzero p hp)]
    exact ENat.zero_ne_top

end CategoryTheory.FilteredObject
