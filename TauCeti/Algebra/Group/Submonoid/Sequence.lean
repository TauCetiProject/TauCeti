/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Divisibility by elements of a generated submonoid

If each term of a sequence divides a term in every tail, every element of the generated
submonoid divides a finite product in every tail. The tail condition accounts for repeated
factors in a denominator, even when each term of the sequence occurs only once.
-/

public section

namespace TauCeti

open Finset

/-- If every term divides a term arbitrarily far along the sequence, every element of its
multiplicative closure divides the product along a finite interval starting at any index. -/
theorem exists_dvd_prod_Ico_of_mem_closure_range {M : Type*} [CommMonoid M]
    {a : ℕ → M} (h : ∀ i j, ∃ k ≥ i, a j ∣ a k) {s : M}
    (hs : s ∈ Submonoid.closure (Set.range a)) (i : ℕ) :
    ∃ j ≥ i, s ∣ ∏ k ∈ Ico i j, a k := by
  induction hs using Submonoid.closure_induction generalizing i with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨k, hik, hk⟩ := h i l
    exact ⟨k + 1, hik.trans k.le_succ,
      hk.trans (dvd_prod_of_mem _ (mem_Ico.mpr ⟨hik, k.lt_succ_self⟩))⟩
  | one => exact ⟨i, le_rfl, one_dvd _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨j, hij, hj⟩ := hx i
    obtain ⟨k, hjk, hk⟩ := hy j
    exact ⟨k, hij.trans hjk, prod_Ico_consecutive a hij hjk ▸ mul_dvd_mul hj hk⟩

end TauCeti
