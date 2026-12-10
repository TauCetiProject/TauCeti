/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# The Möbius function of the lattice of finite sets

In the lattice `Finset α` of finite subsets of a type, ordered by inclusion, the Möbius function is
`μ(s, t) = (-1) ^ #(t \ s)` for `s ⊆ t` (`Finset.mu_eq_neg_one_pow_card_sdiff`). The interval
`[s, t]` consists of the sets `s ∪ u` for `u ⊆ t \ s`, and the alternating sum of `(-1) ^ #u` over
the subsets `u` of a nonempty finite set vanishes, so `(s, t) ↦ (-1) ^ #(t \ s)` is a left inverse
of the zeta function.

This is the Möbius function of a boolean algebra; through the invariance of the Möbius function
under isomorphisms of intervals it evaluates `μ` on every interval isomorphic to the lattice of
subsets of a finite set.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.8.3.
-/

public section

open Finset IncidenceAlgebra

namespace Finset

variable {𝕜 α : Type*} [Ring 𝕜] [DecidableEq α] {s t : Finset α}

/-- The Möbius function of the lattice of finite subsets of `α`: for `s ⊆ t`,
`μ(s, t) = (-1) ^ #(t \ s)`. -/
theorem mu_eq_neg_one_pow_card_sdiff (h : s ⊆ t) : mu 𝕜 s t = (-1) ^ #(t \ s) := by
  -- The function `(s, t) ↦ (-1) ^ #(t \ s)` on `s ⊆ t` is a left inverse of `zeta`, hence `mu`.
  let f : IncidenceAlgebra 𝕜 (Finset α) :=
    ⟨fun s t => if s ⊆ t then (-1) ^ #(t \ s) else 0, fun _ _ h => ite_eq_right h⟩
  have hf : f * zeta 𝕜 = 1 := by
    ext s t hst
    -- `u ↦ u \ s` identifies `[s, t]` with the subsets of `t \ s`.
    have hsum : ∑ u ∈ Icc s t, f s u * zeta 𝕜 u t = ∑ u ∈ (t \ s).powerset, (-1 : 𝕜) ^ #u := by
      refine sum_nbij' (· \ s) (s ∪ ·) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
        (fun u hu => ?_) (fun u hu => ?_)
      all_goals simp only [mem_Icc, mem_powerset] at hu ⊢
      · exact sdiff_subset_sdiff hu.2 le_rfl
      · exact ⟨subset_union_left, union_subset hst (hu.trans sdiff_subset)⟩
      · exact union_sdiff_of_subset hu.1
      · exact union_sdiff_cancel_left (disjoint_sdiff.mono_right hu)
      · simp [f, hu.1, hu.2]
    have halt := congrArg (Int.cast : ℤ → 𝕜) (sum_powerset_neg_one_pow_card (x := t \ s))
    push_cast at halt
    rw [IncidenceAlgebra.mul_apply, hsum, halt, IncidenceAlgebra.one_apply]
    exact if_congr (sdiff_eq_empty_iff_subset.trans ⟨hst.antisymm, fun h => h ▸ subset_rfl⟩) rfl rfl
  rw [← left_inv_eq_right_inv hf zeta_mul_mu]
  exact ite_eq_left h

end Finset
