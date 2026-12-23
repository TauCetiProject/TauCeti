/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Data.Nat.Choose.Monotone
import TauCeti.Order.WellFounded.Set

/-!
# Growth of lower sets of exponents

A lower set in finitely many variables is a finite union of translates of coordinate
subspaces. In particular, if every coordinate subspace it contains has at most `n` variables,
its degree-`s` count is eventually bounded by a constant times `n.multichoose s`. For the
standard monomials of a homogeneous ideal this bounds the growth of its Hilbert function.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §9.2,
  Theorem 3 and Proposition 8.
* B. Braams, `lean-POLY`, `POLY/Groebner/MonomialCount.lean` and
  `POLY/Groebner/MonomialGrowth.lean`, for related counts.
-/

public section

open Set Filter Finsupp

namespace IsLowerSet

variable {σ : Type*} [Finite σ] {L : Set (σ →₀ ℕ)}

/-- A lower set of exponents is a finite union of translates of coordinate subspaces.
The free coordinates of each translate may depend on its base point. -/
theorem exists_eq_biUnion_image_add_support_subset (hL : IsLowerSet L) :
    ∃ (S : Finset (σ →₀ ℕ)) (T : (σ →₀ ℕ) → Set σ),
      L = ⋃ b ∈ S, (b + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ T b} := by
  classical
  -- Truncate at a common upper bound of a finite generating set of the complement.
  obtain ⟨F, hF, hcov⟩ := PartiallyWellOrderedOn.exists_finset_subset_forall_exists
    (isPWO_of_wellQuasiOrderedLE Lᶜ)
  let B := F.sup id
  refine ⟨(Finset.Iic B).filter (· ∈ L), fun b ↦ {i | b i = B i}, ?_⟩
  ext c
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_Iic, mem_image, mem_ofPred_eq]
  constructor
  · intro hc
    refine ⟨c ⊓ B, ⟨inf_le_right, hL inf_le_left hc⟩, c - (c ⊓ B), ?_,
      add_tsub_cancel_of_le inf_le_left⟩
    intro i hi
    rw [Finset.mem_coe, mem_support_iff, tsub_apply, inf_apply] at hi
    rw [mem_ofPred_eq, inf_apply]
    omega
  · rintro ⟨b, ⟨-, hb⟩, d, hd, rfl⟩
    -- Increasing saturated coordinates cannot make a new generator divide the exponent.
    by_contra h
    obtain ⟨f, hf, hle⟩ := hcov _ h
    refine hF hf (hL ?_ hb)
    intro i
    by_cases hi : i ∈ d.support
    · rw [hd hi]
      exact (Finset.le_sup (f := id) hf : f ≤ B) i
    · simpa only [add_apply, notMem_support_iff.mp hi, add_zero] using hle i

/-- If every coordinate subspace contained in a lower set has at most `n` variables,
the number of exponents in each sufficiently large degree is at most a fixed multiple
of the corresponding count in `n` variables. For `n = 0` the count eventually vanishes. -/
theorem exists_eventually_ncard_inter_setOf_degree_eq_le_mul_multichoose (hL : IsLowerSet L)
    {n : ℕ} (hn : ∀ T : Set σ, {d : σ →₀ ℕ | ↑d.support ⊆ T} ⊆ L → T.ncard ≤ n) :
    ∃ C : ℕ, ∀ᶠ s in atTop, (L ∩ {c | degree c = s}).ncard ≤ C * n.multichoose s := by
  obtain ⟨S, T, hS⟩ := hL.exists_eq_biUnion_image_add_support_subset
  refine ⟨S.card, ?_⟩
  filter_upwards [eventually_gt_atTop (S.sup degree)] with s hs
  let A (b : σ →₀ ℕ) := (b + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ T b}
  simp only [hS, iUnion_inter]
  refine (S.set_ncard_biUnion_le (fun b ↦ A b ∩ {c | degree c = s})).trans ?_
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul S _ _ fun b hb ↦ ?_
  have hT : (T b).ncard ≤ n := by
    apply hn
    intro d hd
    apply hL (le_add_self (a := d) (b := b))
    rw [hS]
    exact mem_iUnion₂.mpr ⟨b, hb, d, hd, rfl⟩
  have hbs := (Finset.le_sup (f := degree) hb).trans_lt hs
  -- Removing the base point leaves an exponent of degree s - deg b.
  have heq : A b ∩ {c | degree c = s} =
      (b + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ T b ∧ d.degree = s - b.degree} := by
    rw [← image_inter_preimage]
    congr 1
    ext d
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, map_add,
      eq_tsub_iff_add_eq_of_le hbs.le, add_comm b.degree]
  rw [heq, ncard_image_of_injective _ (add_right_injective b),
    ncard_setOf_support_subset_degree_eq, Nat.multichoose_eq, Nat.multichoose_eq]
  refine (Nat.choose_le_choose _ (Nat.sub_le_sub_right (Nat.add_le_add_right hT _) 1)).trans ?_
  cases n with
  | zero => exact (Nat.choose_eq_zero_of_lt (by omega)).le.trans (Nat.zero_le _)
  | succ n =>
    rw [Nat.succ_add_sub_one, Nat.succ_add_sub_one, Nat.add_comm n, Nat.add_comm n s]
    exact Nat.choose_add_le_choose_add (Nat.sub_le _ _) le_rfl

end IsLowerSet
