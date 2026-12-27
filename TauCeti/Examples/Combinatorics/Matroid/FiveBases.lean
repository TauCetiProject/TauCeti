/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Combinatorics.Matroid.MaxWeightBase
import TauCeti.Combinatorics.Matroid.Exchange

/-!
# Five bases on four elements

Removing the pair `{0, 1}` from the six pairs leaves a matroid in which the two heaviest
elements can be parallel. We compute its maximizing bases when these elements tie.
The missing pair also distinguishes one-sided exchange from symmetric exchange.
-/

public section

open Set

namespace TauCeti.Examples.FiveBases

/-- The rank-two matroid on four elements with `0` and `1` parallel. -/
def matroid : Matroid (Fin 4) :=
  Matroid.ofIsBaseOfFinite finite_univ (fun B ↦ B.encard = 2 ∧ B ≠ {0, 1})
    ⟨{0, 2}, encard_pair (by decide), by simp [pair_eq_pair_iff]⟩
    (by
      simpa using exchangeProperty_encard_eq_and_ne
        (n := 2) (S := ({0, 1} : Set (Fin 4))))
    (fun _ _ ↦ subset_univ _)

@[simp] theorem matroid_ground : matroid.E = univ := by simp [matroid]

variable {B : Set (Fin 4)}

/-- Every pair except `{0, 1}` is a base, and these are the only bases. -/
@[simp] theorem isBase_iff_encard_eq_two_and_ne :
    matroid.IsBase B ↔ B.encard = 2 ∧ B ≠ {0, 1} := by
  simp [matroid]

/-- The five bases, listed with the smaller element first. -/
theorem isBase_iff : matroid.IsBase B ↔
    B = {0, 2} ∨ B = {0, 3} ∨ B = {1, 2} ∨ B = {1, 3} ∨ B = {2, 3} := by
  rw [isBase_iff_encard_eq_two_and_ne]
  constructor
  · rw [encard_eq_two]
    rintro ⟨⟨i, j, hij, rfl⟩, hne⟩
    simp only [ne_eq, pair_eq_pair_iff] at hne ⊢
    revert i j
    decide
  · rintro (rfl | rfl | rfl | rfl | rfl) <;>
      simp [encard_pair, pair_eq_pair_iff]

/-- Either element of `{1, 3}` can replace `0` in the base `{0, 2}`. -/
theorem isBase_exchange_zero {f : Fin 4} (hf : f ∈ ({1, 3} : Set (Fin 4))) :
    matroid.IsBase (insert f ({0, 2} \ {0})) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hf
  rcases hf with rfl | rfl <;> simp [encard_pair, pair_eq_pair_iff]

/-- Only `1` admits the reverse exchange, since replacing `3` with `0` in `{1, 3}` would
create the forbidden pair. -/
theorem isBase_reverse_exchange_iff_eq_one {f : Fin 4} :
    matroid.IsBase (insert 0 ({1, 3} \ {f})) ↔ f = 1 := by
  simp only [isBase_iff, Set.ext_iff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  revert f
  decide

/-- If the parallel elements tie and both they and `2` outweigh `3`, the maximizing bases
consist of `2` together with either parallel element. For instance, weights `3, 3, 2, 1`
give two bases of weight five, even though the two heaviest elements weigh six together. -/
theorem isMaxWeightBase_iff_of_tie {R : Type*} [AddCommMonoid R] [Preorder R]
    [AddLeftStrictMono R] {w : Fin 4 → R}
    (htie : w 0 = w 1) (h₀ : w 3 < w 0) (h₂ : w 3 < w 2) :
    matroid.IsMaxWeightBase w B ↔ B = {0, 2} ∨ B = {1, 2} := by
  have h₀₃ : w 0 + w 3 < w 0 + w 2 := by gcongr
  have h₂₃ : w 2 + w 3 < w 0 + w 2 := by rw [add_comm]; gcongr
  have weight_cases (A : Set (Fin 4)) (hA : matroid.IsBase A) :
      ((A = {0, 2} ∨ A = {1, 2}) ∧ ∑ᶠ e ∈ A, w e = w 0 + w 2) ∨
        ∑ᶠ e ∈ A, w e < w 0 + w 2 := by
    rcases isBase_iff.mp hA with rfl | rfl | rfl | rfl | rfl <;>
      rw [finsum_mem_pair (by decide)] <;> simp [← htie, h₀₃, h₂₃]
  constructor
  · intro hB
    have hle := hB.finsum_le (isBase_iff.mpr (Or.inl rfl))
    rw [finsum_mem_pair (by decide)] at hle
    exact ((weight_cases B hB.isBase).resolve_right hle.not_gt).1
  · rintro (rfl | rfl) <;>
      refine ⟨by simp [encard_pair, pair_eq_pair_iff], fun A hA ↦ ?_⟩ <;>
      rw [finsum_mem_pair (by decide)] <;>
      simpa only [← htie] using (weight_cases A hA).elim (fun h ↦ h.2.le) LT.lt.le

end TauCeti.Examples.FiveBases
