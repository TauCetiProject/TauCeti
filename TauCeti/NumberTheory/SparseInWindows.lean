/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sets of integers that are sparse in short windows

A set `B` of integers is *sparse in short windows*, `Set.SparseInWindows B`, if for some `β > 0`
and `M`, every window `[x, x + x ^ β]` with `x` large enough contains at most `M` elements of `B`.
Such sets are closed under subsets and finite unions, contain all sets that are bounded above, and
have infinite complement. So finitely many sparse conditions on an integer can be avoided at once.

This is the form in which Hilbert's irreducibility theorem over `ℚ` combines the bounds for
finitely many polynomials and finitely many Puiseux branches.

## Main definitions

* `Set.SparseInWindows`: sparsity in short windows.

## Main results

* `Set.sparseInWindows_iff`: the definition, spelled out.
* `Set.SparseInWindows.mono`, `Set.sparseInWindows_union`, `Set.sparseInWindows_biUnion_finset`:
  closure under subsets and finite unions.
* `BddAbove.sparseInWindows`, `Set.Finite.sparseInWindows`: sets that are bounded above, and in
  particular finite sets, are sparse.
* `Set.SparseInWindows.infinite_compl`: the complement of a sparse set is infinite.
-/

public section

open Filter

namespace Set

/-- A set `B` of integers is *sparse in short windows* if for some `β > 0` and `M`, every window
`[x, x + x ^ β]` with `x` large enough contains at most `M` elements of `B`. -/
def SparseInWindows (B : Set ℤ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ, ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ,
    (∀ t ∈ s, x ≤ t ∧ (t : ℝ) ≤ x + x ^ β ∧ t ∈ B) → s.card ≤ M

/-- The definition of `Set.SparseInWindows`, spelled out. -/
theorem sparseInWindows_iff {B : Set ℤ} :
    SparseInWindows B ↔ ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ, ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ,
      (∀ t ∈ s, x ≤ t ∧ (t : ℝ) ≤ x + x ^ β ∧ t ∈ B) → s.card ≤ M :=
  Iff.rfl

/-- A subset of a set that is sparse in short windows is sparse in short windows. -/
theorem SparseInWindows.mono {B B' : Set ℤ} (h : SparseInWindows B') (hB : B ⊆ B') :
    SparseInWindows B := by
  obtain ⟨β, hβ, M, h⟩ := h
  exact ⟨β, hβ, M, h.mono fun x hx s hs ↦ hx s fun t ht ↦
    ⟨(hs t ht).1, (hs t ht).2.1, hB (hs t ht).2.2⟩⟩

/-- The union of two sets that are sparse in short windows is sparse in short windows. -/
theorem SparseInWindows.union {B₁ B₂ : Set ℤ} (h₁ : SparseInWindows B₁)
    (h₂ : SparseInWindows B₂) : SparseInWindows (B₁ ∪ B₂) := by
  classical
  obtain ⟨β₁, hβ₁, M₁, h₁⟩ := h₁
  obtain ⟨β₂, hβ₂, M₂, h₂⟩ := h₂
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with x hx₁ hx₂ hx s hs
  have hw {β : ℝ} (hβ : min β₁ β₂ ≤ β) {t : ℤ} (ht : t ∈ s) : (t : ℝ) ≤ x + x ^ β := by
    have := Real.rpow_le_rpow_of_exponent_le hx hβ
    linarith [(hs t ht).2.1]
  calc s.card ≤ (s.filter (· ∈ B₁)).card + (s.filter (· ∈ B₂)).card := by
        refine (Finset.card_le_card fun t ht ↦ ?_).trans (Finset.card_union_le _ _)
        rcases (hs t ht).2.2 with h | h <;> simp [ht, h]
    _ ≤ M₁ + M₂ := by
        refine add_le_add (hx₁ _ fun t ht ↦ ?_) (hx₂ _ fun t ht ↦ ?_) <;>
          obtain ⟨hts, htB⟩ := Finset.mem_filter.mp ht
        · exact ⟨(hs t hts).1, hw (min_le_left _ _) hts, htB⟩
        · exact ⟨(hs t hts).1, hw (min_le_right _ _) hts, htB⟩

/-- A union of two sets is sparse in short windows exactly when both sets are. -/
@[simp]
theorem sparseInWindows_union {B₁ B₂ : Set ℤ} :
    SparseInWindows (B₁ ∪ B₂) ↔ SparseInWindows B₁ ∧ SparseInWindows B₂ :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h ↦ h.1.union h.2⟩

/-- A set of integers that is bounded above is sparse in short windows: windows far to the right
do not meet it. -/
theorem _root_.BddAbove.sparseInWindows {B : Set ℤ} (hB : BddAbove B) : SparseInWindows B := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨1, one_pos, 0, ?_⟩
  filter_upwards [eventually_gt_atTop (b : ℝ)] with x hx s hs
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  exact (hx.trans_le (hs t ht).1).not_ge (by exact_mod_cast hb (hs t ht).2.2)

/-- A finite set of integers is sparse in short windows. -/
theorem Finite.sparseInWindows {B : Set ℤ} (hB : B.Finite) : SparseInWindows B :=
  hB.bddAbove.sparseInWindows

/-- A finite union of sets is sparse in short windows exactly when each of the sets is. -/
@[simp]
theorem sparseInWindows_biUnion_finset {ι : Type*} {s : Finset ι} {B : ι → Set ℤ} :
    SparseInWindows (⋃ i ∈ s, B i) ↔ ∀ i ∈ s, SparseInWindows (B i) := by
  refine ⟨fun h i hi ↦ h.mono (subset_biUnion_of_mem (u := B) hi), fun h ↦ ?_⟩
  rw [← Finset.sup_set_eq_biUnion]
  exact Finset.sup_induction (p := SparseInWindows) finite_empty.sparseInWindows
    (fun _ h₁ _ h₂ ↦ h₁.union h₂) h

/-- The set of all integers is not sparse in short windows. -/
@[simp]
theorem not_sparseInWindows_univ : ¬ SparseInWindows univ := by
  rintro ⟨β, hβ, M, h⟩
  obtain ⟨x, hx, hxM⟩ :=
    (h.and ((tendsto_rpow_atTop hβ).eventually_ge_atTop ((M : ℝ) + 1))).exists
  have hcard := hx (Finset.Icc ⌈x⌉ (⌈x⌉ + M)) fun t ht ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    refine ⟨(Int.le_ceil x).trans (by exact_mod_cast h1), ?_, mem_univ t⟩
    have h2' : (t : ℝ) ≤ ⌈x⌉ + M := by exact_mod_cast h2
    linarith [Int.ceil_lt_add_one x]
  rw [Int.card_Icc] at hcard
  omega

/-- The complement of a set that is sparse in short windows is infinite. -/
theorem SparseInWindows.infinite_compl {B : Set ℤ} (h : SparseInWindows B) : Bᶜ.Infinite :=
  fun hB ↦ not_sparseInWindows_univ (by simpa using h.union hB.sparseInWindows)

end Set
