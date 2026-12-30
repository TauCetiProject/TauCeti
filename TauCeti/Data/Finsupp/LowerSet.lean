/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.ConeDecomposition
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Data.Nat.Choose.Monotone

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
  obtain ⟨Q, hQ, hdisj, -⟩ := hL.exists_pairwiseDisjoint_biUnion_image_add_support_subset
  refine ⟨Q.image Prod.fst, fun b ↦ {i | ∃ C ∈ Q, C.1 = b ∧ i ∈ C.2}, ?_⟩
  rw [Finset.set_biUnion_finset_image]
  refine hQ.trans (iUnion₂_congr fun C hC ↦ ?_)
  -- Disjoint cones have different vertices, so `C.1` determines `C`.
  have hC2 : {i | ∃ D ∈ Q, D.1 = C.1 ∧ i ∈ D.2} = C.2 := by
    ext i
    refine ⟨fun ⟨D, hD, hDC, hi⟩ ↦ ?_, fun hi ↦ ⟨C, hC, rfl, hi⟩⟩
    have hself (E : (σ →₀ ℕ) × Finset σ) :
        E.1 ∈ (E.1 + ·) '' {d : σ →₀ ℕ | ↑d.support ⊆ (E.2 : Set σ)} :=
      mem_image_add_support_subset_iff.2 ⟨le_rfl, fun _ _ ↦ rfl⟩
    exact hdisj.elim_set hD hC C.1 (hDC ▸ hself D) (hself C) ▸ hi
  simp only [hC2]

/-- If every coordinate subspace contained in a lower set has at most `n` variables,
the number of exponents in each sufficiently large degree is at most a fixed multiple
of the corresponding count in `n` variables. For `n = 0` the count eventually vanishes. -/
theorem exists_eventually_ncard_inter_setOf_degree_eq_le_mul_multichoose (hL : IsLowerSet L)
    {n : ℕ} (hn : ∀ T : Set σ, {d : σ →₀ ℕ | ↑d.support ⊆ T} ⊆ L → T.ncard ≤ n) :
    ∃ C : ℕ, ∀ᶠ s in atTop, (L ∩ {c | degree c = s}).ncard ≤ C * n.multichoose s := by
  obtain ⟨S, T, hS⟩ := hL.exists_eq_biUnion_image_add_support_subset
  refine ⟨S.card, ?_⟩
  filter_upwards [eventually_gt_atTop (S.sup degree)] with s hs
  simp only [hS, iUnion_inter]
  refine (S.set_ncard_biUnion_le _).trans ?_
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul S _ _ fun b hb ↦ ?_
  have hT : (T b).ncard ≤ n := by
    apply hn
    intro d hd
    apply hL (le_add_self (a := d) (b := b))
    rw [hS]
    exact mem_iUnion₂.mpr ⟨b, hb, d, hd, rfl⟩
  have hbs := (Finset.le_sup (f := degree) hb).trans_lt hs
  rw [ncard_image_add_support_subset_inter_degree_eq, ite_eq_left hbs.le]
  exact Nat.multichoose_le_multichoose hT (Nat.sub_pos_of_lt hbs) (Nat.sub_le _ _)

end IsLowerSet
