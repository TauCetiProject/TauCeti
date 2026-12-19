/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Set.Monotone

/-!
# Cutting a word into a weakly decreasing and a strictly increasing part

For a word `u : Fin k → σ` over a linear order and a cut position `i ≤ k`, say that `u` is cut at
`i` when it is weakly decreasing on its first `i` positions and strictly increasing on the others.
If `k > 0`, every word cut at some position is cut at exactly two consecutive positions: at `i` and
`i + 1` when its letter at `i` is at most the letter at `i - 1`, and at `i - 1` and `i` otherwise.
So for any weights `g u`, the alternating sum over `i = 0, …, k` of `(-1)^i` times the total weight
of the words cut at `i` vanishes
(`TauCeti.sum_range_neg_one_pow_smul_sum_antitoneOn_strictMonoOn`).

With `g u` the monomial `∏_j x_(u j)^(a_j)` this is the cancellation behind the antipode of the
quasisymmetric functions: the words cut at `i` index the monomials of the product
of the sum of the monomial quasisymmetric functions over the coarsenings of `(a_(i-1), …, a_0)`
with the monomial quasisymmetric function of `(a_i, …, a_(k-1))`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Theorem 5.1.11.
-/

public section

namespace TauCeti

open Finset

variable {σ : Type*} [LinearOrder σ]

/-- A word `u : Fin k → σ` is weakly decreasing on its first `j` positions and strictly increasing
from position `j - 1` on, for a position `0 < j ≤ k`: it is cut both at `j - 1` and at `j`. -/
private def IsDoubleCut (k j : ℕ) (u : Fin k → σ) : Prop :=
  0 < j ∧ j ≤ k ∧ AntitoneOn u {t : Fin k | (t : ℕ) < j} ∧
    StrictMonoOn u {t : Fin k | j ≤ (t : ℕ) + 1}

/-- The words `u : Fin k → σ` that are weakly decreasing on the first `i` positions and strictly
increasing on the others are the disjoint union of those that are moreover strictly increasing
from position `i - 1` on, for `0 < i`, and those that are moreover weakly decreasing on the first
`i + 1` positions, for `i + 1 ≤ k`. -/
private theorem alternating_split {k : ℕ} (hk : 0 < k) {i : ℕ} (hi : i ≤ k) (u : Fin k → σ) :
    ((AntitoneOn u {j : Fin k | (j : ℕ) < i} ∧ StrictMonoOn u {j : Fin k | i ≤ (j : ℕ)}) ↔
      IsDoubleCut k i u ∨ IsDoubleCut k (i + 1) u) ∧
    ¬ (IsDoubleCut k i u ∧ IsDoubleCut k (i + 1) u) := by
  unfold IsDoubleCut
  have hsub : {j : Fin k | i ≤ (j : ℕ)} ⊆ {j | i ≤ (j : ℕ) + 1} :=
    Set.ofPred_subset_ofPred.mpr fun _ _ => by omega
  have hsub' : {j : Fin k | (j : ℕ) < i} ⊆ {j | (j : ℕ) < i + 1} :=
    Set.ofPred_subset_ofPred.mpr fun _ _ => by omega
  have heq : {j : Fin k | i + 1 ≤ (j : ℕ) + 1} = {j : Fin k | i ≤ (j : ℕ)} := by
    ext j
    simp only [Set.mem_ofPred_eq, Nat.add_le_add_iff_right]
  refine ⟨⟨fun ⟨ha, hs⟩ => ?_, ?_⟩, ?_⟩
  · -- Compare the letters at the positions `i - 1` and `i`, when both exist.
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · refine Or.inr ⟨Nat.one_pos, hk, fun a (ha' : (a : ℕ) < 1) b (hb' : (b : ℕ) < 1) _ => ?_,
        heq ▸ hs⟩
      rw [Fin.ext (a := a) (b := b) (by omega)]
    rcases hi.eq_or_lt with rfl | hik
    · exact Or.inl ⟨hi0, le_rfl, ha, fun a (ha' : i ≤ (a : ℕ) + 1) b (hb' : i ≤ (b : ℕ) + 1) hab =>
        absurd (Fin.lt_def.mp hab) (by omega)⟩
    by_cases hlt : u ⟨i - 1, by omega⟩ < u ⟨i, hik⟩
    · refine Or.inl ⟨hi0, hi, ha, fun a (ha' : i ≤ (a : ℕ) + 1) b (hb' : i ≤ (b : ℕ) + 1) hab =>
        ?_⟩
      have hab := Fin.lt_def.mp hab
      rcases (by omega : i ≤ (a : ℕ) ∨ (a : ℕ) = i - 1) with ha'' | ha''
      · exact hs ha'' (by omega : i ≤ (b : ℕ)) (Fin.lt_def.mpr hab)
      rw [Fin.ext (a := a) (b := ⟨i - 1, by omega⟩) ha'']
      rcases (by omega : (b : ℕ) = i ∨ i < (b : ℕ)) with hb'' | hb''
      · rwa [Fin.ext (a := b) (b := ⟨i, hik⟩) hb'']
      · exact hlt.trans (hs (by omega : i ≤ i) (by omega : i ≤ (b : ℕ)) (Fin.lt_def.mpr hb''))
    · refine Or.inr ⟨Nat.succ_pos i, by omega,
        fun a (ha' : (a : ℕ) < i + 1) b (hb' : (b : ℕ) < i + 1) hab => ?_, heq ▸ hs⟩
      have hab := Fin.le_def.mp hab
      rcases (by omega : (b : ℕ) < i ∨ (b : ℕ) = i) with hb'' | hb''
      · exact ha (by omega : (a : ℕ) < i) hb'' (Fin.le_def.mpr hab)
      rw [Fin.ext (a := b) (b := ⟨i, hik⟩) hb'']
      rcases (by omega : (a : ℕ) = i ∨ (a : ℕ) < i) with ha'' | ha''
      · rw [Fin.ext (a := a) (b := ⟨i, hik⟩) ha'']
      · exact (not_lt.mp hlt).trans (ha (ha'' : (a : ℕ) < i)
          (by omega : i - 1 < i) (Fin.le_def.mpr (by simp only; omega)))
  · rintro (⟨-, -, ha, hs⟩ | ⟨-, -, ha, hs⟩)
    · exact ⟨ha, hs.mono hsub⟩
    · exact ⟨ha.mono hsub', heq ▸ hs⟩
  · -- Both would force the letter at `i - 1` to be below and not below the letter at `i`.
    rintro ⟨⟨hi0, -, -, hs⟩, ⟨-, hik, ha, -⟩⟩
    have h₁ := ha (a := ⟨i - 1, by omega⟩) (by omega : i - 1 < i + 1)
      (b := ⟨i, by omega⟩) (by omega : i < i + 1) (Fin.le_def.mpr (by simp only; omega))
    have h₂ := hs (a := ⟨i - 1, by omega⟩) (by omega : i ≤ i - 1 + 1)
      (b := ⟨i, by omega⟩) (by omega : i ≤ i + 1) (Fin.lt_def.mpr (by simp only; omega))
    exact absurd h₂ (not_lt.mpr h₁)

open Classical in
/-- **The alternating sum over the cut positions vanishes**: for `k > 0` and any weights
`g u` of the words `u : Fin k → σ`, the sum over `i = 0, …, k` of `(-1)^i` times the total weight
of the words weakly decreasing on the first `i` positions and strictly increasing on the others is
`0`. Each such word is counted for exactly two consecutive values of `i`. -/
theorem sum_range_neg_one_pow_smul_sum_antitoneOn_strictMonoOn [Fintype σ] {M : Type*}
    [AddCommGroup M] {k : ℕ} (hk : 0 < k) (g : (Fin k → σ) → M) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i •
      ∑ u : Fin k → σ with AntitoneOn u {j : Fin k | (j : ℕ) < i} ∧
        StrictMonoOn u {j : Fin k | i ≤ (j : ℕ)}, g u = 0 := by
  -- The total weight `G j` of the words weakly decreasing on the first `j` positions and strictly
  -- increasing from position `j - 1` on, for `0 < j ≤ k`; the sum telescopes in the `G j`.
  set G : ℕ → M := fun j => ∑ u : Fin k → σ with IsDoubleCut k j u, g u with hG
  have hsplit (i : ℕ) (hi : i ≤ k) :
      ∑ u : Fin k → σ with AntitoneOn u {j : Fin k | (j : ℕ) < i} ∧
        StrictMonoOn u {j : Fin k | i ≤ (j : ℕ)}, g u = G i + G (i + 1) := by
    simp only [hG, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨hiff, hdisj⟩ := alternating_split hk hi u
    by_cases h₁ : IsDoubleCut k i u
    · have h₂ : ¬ IsDoubleCut k (i + 1) u := fun h₂ => hdisj ⟨h₁, h₂⟩
      rw [ite_eq_left (hiff.mpr (Or.inl h₁)), ite_eq_left h₁, ite_eq_right h₂, add_zero]
    · rw [ite_eq_right h₁, zero_add]
      exact if_congr (hiff.trans (or_iff_right h₁)) rfl rfl
  calc _ = ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ i • G i - (-1 : ℤ) ^ (i + 1) • G (i + 1)) :=
        sum_congr rfl fun i hi => by
          rw [hsplit i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
          simp only [smul_add, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
    _ = 0 := by
        rw [sum_range_sub']
        simp [hG, IsDoubleCut, show ¬ k + 1 ≤ k by omega]

end TauCeti
