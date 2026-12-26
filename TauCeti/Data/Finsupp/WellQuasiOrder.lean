/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.WellQuasiOrder
import TauCeti.Data.Finsupp.LowerSet
import Mathlib.Order.WellFoundedSet
import TauCeti.Data.List.Forall2

/-!
# Inclusion of lower sets of exponent vectors

In finitely many variables the lower sets of natural exponent vectors are well-quasi-ordered
by inclusion. Their complements are the exponent sets of monomial ideals, so the reverse
inclusion order on monomial ideals is well-quasi-ordered as well.

A lower set is a finite union of translates of coordinate subspaces. Its downward closure
is therefore a finite union of boxes whose bounds lie in `WithTop ℕ` (the value `⊤` allows
an unbounded coordinate). Dickson's lemma applies to the bounds and Higman's lemma to
their lists.

## References

* D. Maclagan, *Antichains of monomial ideals are finite*, Proc. Amer. Math. Soc. 129 (2001),
  1609–1615, for the antichain theorem. The proof here uses boxes and Higman's lemma.
-/

public section

open Set

namespace Finsupp

variable {σ : Type*}

/-- The vectors strictly below the indicated bound in every coordinate. -/
private def exponentBox (b : σ → WithTop ℕ) : Set (σ →₀ ℕ) :=
  {u | ∀ i, (u i : WithTop ℕ) < b i}

private theorem exponentBox_mono : Monotone (exponentBox (σ := σ)) :=
  fun _ _ h _ hu i ↦ (hu i).trans_le (h i)

/-- Use a list here so that Higman's lemma can compare the presentations by boxes. -/
private def exponentBoxUnion (l : List (σ → WithTop ℕ)) : Set (σ →₀ ℕ) :=
  {u | ∃ b ∈ l, u ∈ exponentBox b}

private theorem exists_exponentBoxUnion_eq [Finite σ] {s : Set (σ →₀ ℕ)}
    (hs : IsLowerSet s) : ∃ l : List (σ → WithTop ℕ), exponentBoxUnion l = s := by
  classical
  obtain ⟨S, T, hS⟩ := hs.exists_eq_biUnion_image_add_support_subset
  let box (b : σ →₀ ℕ) (i : σ) : WithTop ℕ := if i ∈ T b then ⊤ else ↑(b i + 1)
  refine ⟨S.toList.map box, Set.ext fun u ↦ ?_⟩
  simp only [exponentBoxUnion, mem_ofPred_eq, List.mem_map, Finset.mem_toList,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨b, hb, hu⟩
    have hmem : b + u.filter (· ∈ T b) ∈ s := by
      rw [hS]
      refine mem_iUnion₂.mpr ⟨b, hb, _, ?_, rfl⟩
      intro i hi
      by_contra hn
      exact (mem_support_iff.mp hi) (by simp [hn])
    refine hs (fun i ↦ ?_) hmem
    · by_cases hi : i ∈ T b
      · simp [hi]
      · have hui := hu i
        rw [show box b i = ↑(b i + 1) by simp [box, hi], Nat.cast_lt] at hui
        simpa [filter_apply, hi] using Nat.le_of_lt_succ hui
  · intro hu
    rw [hS] at hu
    obtain ⟨b, hb, d, hd, rfl⟩ := mem_iUnion₂.mp hu
    refine ⟨b, hb, fun i ↦ ?_⟩
    by_cases hi : i ∈ T b
    · simp [box, hi]
    · have hdi : d i = 0 := notMem_support_iff.mp fun h ↦ hi (hd h)
      rw [show box b i = ↑(b i + 1) by simp [box, hi], Nat.cast_lt]
      simp [hdi]

private theorem exponentBoxUnion_mono {l₁ l₂ : List (σ → WithTop ℕ)}
    (h : List.SublistForall₂ (· ≤ ·) l₁ l₂) : exponentBoxUnion l₁ ⊆ exponentBoxUnion l₂ :=
  fun _ ⟨_, hb, hub⟩ ↦
    let ⟨c, hc, hbc⟩ := h.exists_of_mem_left hb
    ⟨c, hc, exponentBox_mono hbc hub⟩

private theorem exists_lt_subset_of_isLowerSet [Finite σ] (s : ℕ → Set (σ →₀ ℕ))
    (hs : ∀ n, IsLowerSet (s n)) : ∃ m n : ℕ, m < n ∧ s m ⊆ s n := by
  classical
  choose l hl using fun n ↦ exists_exponentBoxUnion_eq (hs n)
  have hp : (univ : Set (σ → WithTop ℕ)).IsPWO := isPWO_of_wellQuasiOrderedLE _
  obtain ⟨m, n, hmn, h⟩ := (hp.partiallyWellOrderedOn_sublistForall₂ (· ≤ ·)).exists_lt
    (f := l) (fun _ _ _ ↦ mem_univ _)
  exact ⟨m, n, hmn, (hl m) ▸ (hl n) ▸ exponentBoxUnion_mono h⟩

/-- In finitely many variables, lower sets of exponent vectors are well-quasi-ordered by
inclusion. -/
instance instWellQuasiOrderedLELowerSet [Finite σ] : WellQuasiOrderedLE (LowerSet (σ →₀ ℕ)) where
  wqo f := exists_lt_subset_of_isLowerSet (fun n ↦ (f n : Set (σ →₀ ℕ)))
    fun n ↦ (f n).lower'

end Finsupp
