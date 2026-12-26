/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.StronglyStable

/-!
# The Clements–Lindström theorem in at most two variables

In two variables with nondecreasing exponent bounds, a lex segment minimizes the number of
products by variables that stay below the bounds. This is the base case for induction by
compression in one variable.

Write the variables as `X i > X j`. By Bigatti's formula, a lex segment contributes at most
its size from products by `X j`, and at most one more from the pure power of `X i`. When that
power survives, both variables can multiply every member of the competing family. Otherwise,
if the competing family misses a member of the lex segment, we multiply towards that gap
on either side to obtain a distinct surviving product for each member of the family.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007),
  §2, Lemma 2.5 and Theorem 2.20(1).
-/

public section

open Finset Finsupp

namespace TauCeti

variable {σ : Type*} [Fintype σ] {e : σ → ℕ∞} {d : ℕ}
  {A L : Finset (σ →₀ ℕ)} {i j : σ}

section

variable [DecidableEq σ]

/-- Multiplication by one variable preserves all the other bounds. -/
private theorem mem_filter_monomialUpShadow_of_lt {u : σ →₀ ℕ} (hu : u ∈ A)
    (hb : ∀ k, (u k : ℕ∞) < e k) (hi : ((u i + 1 : ℕ) : ℕ∞) < e i) :
    u + single i 1 ∈ A.monomialUpShadow.filter fun v ↦ ∀ k, (v k : ℕ∞) < e k := by
  refine mem_filter.2 ⟨add_single_mem_monomialUpShadow hu i, fun k ↦ ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · simpa using hi
  · simpa [single_eq_of_ne hk] using hb k

/-- A gap in a two-variable degree layer gives an injection into the surviving shadow.
On either side of the gap, increase the exponent that is smaller than at the gap. -/
private theorem card_le_card_filter_monomialUpShadow_of_gap (hij : i ≠ j)
    (hσ : univ = ({i, j} : Finset σ)) (hA : ↑A ⊆ boxMonomials e d)
    {w : σ →₀ ℕ} (hw : w ∈ boxMonomials e d) (hwA : w ∉ A) :
    #A ≤ #{v ∈ A.monomialUpShadow | ∀ k, (v k : ℕ∞) < e k} := by
  obtain ⟨hwd, hwe⟩ := mem_boxMonomials.1 hw
  have side (u : σ →₀ ℕ) (hu : u ∈ A) (hi : ¬ u i < w i) : w i < u i ∧ u j < w j := by
    have hsum : u i + u j = w i + w j := by
      have h := (mem_boxMonomials.1 (hA hu)).1.trans hwd.symm
      simpa [degree_eq_sum, hσ, hij] using h
    have hne : u i ≠ w i := by
      intro heq
      apply hwA
      suffices u = w by rwa [← this]
      ext k
      have hk := mem_univ k
      rw [hσ, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
    omega
  let f (u : σ →₀ ℕ) := u + single (if u i < w i then i else j) 1
  -- The first exponent of the product determines which variable was used.
  have recover (u : σ →₀ ℕ) (hu : u ∈ A) : f u i ≤ w i ↔ u i < w i := by
    dsimp only [f]
    split
    · simp
    · rename_i hi
      simp [single_eq_of_ne hij, hi, (side u hu hi).1.not_ge]
  refine card_le_card_of_injOn f (fun u hu ↦ ?_) (fun u hu v hv huv ↦ ?_)
  · dsimp only [f]
    split
    · rename_i hi
      exact mem_filter_monomialUpShadow_of_lt hu (mem_boxMonomials.1 (hA hu)).2
        ((ENat.natCast_le_natCast.2 hi).trans_lt (hwe i))
    · rename_i hi
      exact mem_filter_monomialUpShadow_of_lt hu (mem_boxMonomials.1 (hA hu)).2
        ((ENat.natCast_le_natCast.2 (side u hu hi).2).trans_lt (hwe j))
  · have h : u i < w i ↔ v i < w i := by rw [← recover u hu, ← recover v hv, huv]
    simpa only [f, h, add_left_inj] using huv

/-- When both variables can multiply every member, the second variable supplies a copy
of the family and the first gives an additional product at the largest first exponent. -/
private theorem card_lt_card_filter_monomialUpShadow_of_lt (hij : i ≠ j)
    (hi : ((d + 1 : ℕ) : ℕ∞) < e i) (hj : ((d + 1 : ℕ) : ℕ∞) < e j)
    (hA : ↑A ⊆ boxMonomials e d) (hne : A.Nonempty) :
    #A < #{v ∈ A.monomialUpShadow | ∀ k, (v k : ℕ∞) < e k} := by
  have hdeg {u : σ →₀ ℕ} (hu : u ∈ A) (k : σ) : u k ≤ d :=
    (le_degree k u).trans_eq (mem_boxMonomials.1 (hA hu)).1
  have mem {u : σ →₀ ℕ} (hu : u ∈ A) {k : σ} (hk : ((d + 1 : ℕ) : ℕ∞) < e k) :=
    mem_filter_monomialUpShadow_of_lt hu (mem_boxMonomials.1 (hA hu)).2
      ((ENat.natCast_le_natCast.2 (Nat.succ_le_succ (hdeg hu k))).trans_lt hk)
  obtain ⟨u, hu, hmax⟩ := A.exists_max_image (fun v ↦ v i) hne
  calc
    #A = #(A.image (· + single j 1)) := (card_image_of_injective _ (add_left_injective _)).symm
    _ < _ := by
      refine card_lt_card ⟨image_subset_iff.2 fun v hv ↦ mem hv hj, fun h ↦ ?_⟩
      obtain ⟨v, hv, heq⟩ := mem_image.1 (h (mem hu hi))
      have := DFunLike.congr_fun heq i
      simp only [add_apply, single_eq_of_ne hij, single_eq_same, add_zero] at this
      exact (hmax v hv).not_gt (by omega)

end

variable [LinearOrder σ]

/-- Only the pure power can contribute at the earlier variable in Bigatti's formula. -/
private theorem card_filter_monomialUpShadow_le_of_pair (hij : i < j)
    (hσ : univ = ({i, j} : Finset σ)) (hL : IsLexSegment e d L) :
    #{v ∈ L.monomialUpShadow | ∀ k, (v k : ℕ∞) < e k} ≤
      (if ((d + 1 : ℕ) : ℕ∞) < e i then 1 else 0) + #L := by
  rw [hL.isStronglyStable.card_filter_monomialUpShadow, hσ, sum_pair hij.ne]
  refine Nat.add_le_add ?_ (card_filter_le _ _)
  have pure {u : σ →₀ ℕ} (hu : u ∈ L) (hs : ∀ k ∈ u.support, k ≤ i) :
      u = single i d := by
    have hsupp : u.support ⊆ {i} := by
      intro k hk
      have h := mem_univ k
      rw [hσ, mem_insert, mem_singleton] at h
      exact mem_singleton.2 (h.resolve_right fun heq ↦ hij.not_ge (heq ▸ hs k hk))
    obtain ⟨m, rfl⟩ := support_subset_singleton'.1 hsupp
    rw [← (mem_boxMonomials.1 (hL.subset_boxMonomials hu)).1, degree_single]
  split
  · refine card_le_one_iff.2 fun hu hv ↦ ?_
    rw [mem_filter] at hu hv
    exact (pure hu.1 hu.2.1).trans (pure hv.1 hv.2.1).symm
  · rename_i hi
    refine Nat.le_zero.2 (card_filter_eq_zero_iff.2 fun u hu h ↦ hi ?_)
    simpa [pure hu h.1] using h.2

/-- **Clements–Lindström in at most two variables.** With nondecreasing exponent bounds,
a lex segment has at most as many products below the bounds as any family of at least its
size in the same degree layer. -/
theorem IsLexSegment.card_filter_monomialUpShadow_le_of_card_le_two
    (hL : IsLexSegment e d L) (hσ : Fintype.card σ ≤ 2) (he : Monotone e)
    (hA : ↑A ⊆ boxMonomials e d) (hcard : #L ≤ #A) :
    #{v ∈ L.monomialUpShadow | ∀ k, (v k : ℕ∞) < e k} ≤
      #{v ∈ A.monomialUpShadow | ∀ k, (v k : ℕ∞) < e k} := by
  by_cases h : L ⊆ A
  · exact card_le_card (filter_subset_filter _ (monomialUpShadow_monotone h))
  obtain ⟨w, hw, hwA⟩ := not_subset.1 h
  have hne := card_pos.1 ((card_pos.2 ⟨w, hw⟩).trans_le hcard)
  have hw' := hL.subset_boxMonomials hw
  have : Nontrivial σ := by
    by_contra! hsub
    obtain ⟨u, hu⟩ := hne
    apply hwA
    suffices u = w by rwa [← this]
    ext k
    let _ : Unique σ := ⟨⟨k⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have heq := (mem_boxMonomials.1 (hA hu)).1.trans (mem_boxMonomials.1 hw').1.symm
    rw [unique_single_degree u, unique_single_degree w, heq]
  obtain ⟨i, j, hij⟩ := exists_pair_lt σ
  have hpair : univ = ({i, j} : Finset σ) :=
    (eq_of_subset_of_card_le (subset_univ _) (by simpa [hij.ne] using hσ)).symm
  refine (card_filter_monomialUpShadow_le_of_pair hij hpair hL).trans ?_
  split
  · rename_i hi
    have := card_lt_card_filter_monomialUpShadow_of_lt hij.ne hi
      (hi.trans_le (he hij.le)) hA hne
    omega
  · rw [zero_add]
    exact hcard.trans (card_le_card_filter_monomialUpShadow_of_gap hij.ne hpair hA hw' hwA)

end TauCeti
