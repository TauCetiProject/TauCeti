/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
public import TauCeti.Order.Peck.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Order.Chain.Basic

/-!
# Peck orders from disjoint saturated chains

Let all grades of a finite graded preorder be at most `R`. If disjoint saturated chains
cover each pair of opposite grades, the preorder is Peck with rank bound `R`.
To count a family meeting every strict chain in at most `k` points, we keep track of
the maximum number of its points on a strict chain below each vertex, and the remaining
capacity above it. The outer matchings move these bounds inwards to the central chains.

## References

* R. P. Stanley, *Weyl groups, the hard Lefschetz theorem, and the Sperner property*,
  SIAM J. Algebraic Discrete Methods 1 (1980), 168–184, Lemma 1.1 for the strong Sperner argument.
-/

open Finset

namespace TauCeti

variable {α : Type*} [Preorder α] [GradeOrder ℕ α] [Fintype α] {k R : ℕ}

private abbrev level (α : Type*) [Preorder α] [GradeOrder ℕ α] [Fintype α] (i : ℕ) : Finset α :=
  {x : α | grade ℕ x = i}

-- The paths are indexed by the upper level, so their last vertices exhaust it.
private theorem end_level {i : ℕ} {p : {x : α // grade ℕ x = i} ↪ α}
    (h : univ.map p ⊆ level α i) : univ.map p = level α i := by
  apply eq_of_subset_of_card_le h
  simp [level, Fintype.card_subtype]

variable (chains : ∀ i n : ℕ, i + i + n = R →
  ∃ p : ℕ → {x : α // grade ℕ x = i + n} ↪ α, univ.map (p 0) = level α i ∧
    (∀ t ≤ n, univ.map (p t) ⊆ level α (i + t)) ∧
    ∀ t < n, ∀ x, p t x < p (t + 1) x)

include chains in
private theorem outer_bound (hR : ∀ x : α, grade ℕ x ≤ R) (l w u : α → ℕ)
    (hstep : ∀ x y, x < y → l x + w x ≤ l y ∧ u y + w y ≤ u x)
    (c : ℕ) (hc : c ≤ (R + 1) / 2) :
    ∑ x, w x ≤ (∑ x ∈ level α c, l x) + (∑ x ∈ level α (R - c), u x) +
      ∑ t ∈ range (R + 1 - 2 * c), ∑ x ∈ level α (c + t), w x := by
  induction c with
  | zero =>
    have hmap : ∀ x ∈ (univ : Finset α), grade ℕ x ∈ range (R + 1) :=
      fun x _ ↦ mem_range.mpr (by have := hR x; omega)
    simp [level, sum_fiberwise_of_maps_to hmap]
  | succ c ih =>
    let n := R - 2 * c - 1
    have hn : c + (n + 1) = R - c := by unfold n; omega
    have hn' : c + n = R - (c + 1) := by omega
    obtain ⟨p, h₀, hg, hp⟩ := chains c (n + 1) (by omega)
    have he := (end_level (hg _ le_rfl)).trans (congrArg (level α) hn)
    have transport (v : α → ℕ) (a b j : ℕ) (hb : b ≤ n + 1)
        (ha : univ.map (p a) = level α j) (hv : ∀ x, v (p a x) + w (p a x) ≤ v (p b x)) :
        (∑ x ∈ level α j, v x) + (∑ x ∈ level α j, w x) ≤ ∑ x ∈ level α (c + b), v x := by
      refine le_trans ?_ (sum_le_sum_of_subset (hg b hb))
      rw [← ha, ← sum_add_distrib, sum_map, sum_map]
      exact sum_le_sum fun x _ ↦ hv x
    have hl := transport l 0 1 c (by omega) h₀ fun x ↦ (hstep _ _ (hp 0 (by omega) x)).1
    have hu := transport u (n + 1) n (R - c) (by omega) he fun x ↦
      (hstep _ _ (hp n (by omega) x)).2
    rw [hn'] at hu
    specialize ih (by omega)
    have hlen : R + 1 - 2 * c = n + 1 + 1 := by omega
    rw [hlen, sum_range_succ, hn, sum_range_succ', Nat.add_zero] at ih
    simp only [← Nat.add_assoc, Nat.add_right_comm c _ 1] at ih
    have hlen' : R + 1 - 2 * (c + 1) = n := by omega
    rw [hlen']
    omega

-- Count the central chains with both endpoint allowances. Each vertex off these
-- chains contributes at most one.
include chains in
private theorem central_bound (l w u : α → ℕ) (hw : ∀ x, w x ≤ 1)
    (hk : ∀ x, l x + w x + u x ≤ k)
    (hstep : ∀ x y, x < y → l x + w x ≤ l y)
    (c n : ℕ) (hn : c + c + n = R) :
    (∑ x ∈ level α c, l x) + (∑ x ∈ level α (c + n), u x) +
        (∑ t ∈ range (n + 1), ∑ x ∈ level α (c + t), w x) + (n + 1) * #(level α c) ≤
      (∑ t ∈ range (n + 1), #(level α (c + t))) + k * #(level α c) := by
  obtain ⟨p, h₀, hg, hp⟩ := chains c n hn
  have he := end_level (hg _ le_rfl)
  have hpath (x) : l (p 0 x) + u (p n x) + (∑ t ∈ range (n + 1), w (p t x)) ≤ k := by
    have h := sum_le_sum (s := range n) fun j hj ↦ hstep _ _ (hp j (mem_range.mp hj) x)
    rw [sum_add_distrib] at h
    have heq := (sum_range_succ' (fun j ↦ l (p j x)) n).symm.trans (sum_range_succ _ _)
    rw [sum_range_succ]
    have := hk (p n x)
    omega
  have ha := sum_le_sum (s := univ) fun x _ ↦ hpath x
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at ha
  rw [sum_comm, mul_comm] at ha
  have hb (t) (ht : t ∈ range (n + 1)) :
      (∑ x ∈ level α (c + t), w x) + #(level α c) ≤
        #(level α (c + t)) + ∑ x, w (p t x) := by
    have hd := hg t (Nat.le_of_lt_succ (mem_range.mp ht))
    classical
    have h := sum_le_card_nsmul (level α (c + t) \ univ.map (p t))
      (fun x ↦ w x) 1 (fun x _ ↦ hw x)
    rw [← sum_sdiff (f := w) hd, ← card_sdiff_add_card_eq_card hd, ← h₀]
    simp only [nsmul_eq_mul, Nat.cast_id, mul_one, card_map, sum_map] at h ⊢
    omega
  have h := sum_le_sum hb
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← h₀, card_map] at h
  simp only [← h₀, ← he, sum_map, card_map]
  omega

include chains in
private theorem card_level_symm {i : ℕ} (hi : i ≤ R) :
    #(level α (R - i)) = #(level α i) := by
  have hlow (i) (hi : i ≤ R / 2) : #(level α (R - i)) = #(level α i) := by
    obtain ⟨p, h₀, -, -⟩ := chains i (R - 2 * i) (by omega)
    have hd : i + (R - 2 * i) = R - i := by omega
    rw [← hd, ← h₀, card_map, card_univ, Fintype.card_subtype]
  by_cases h : i ≤ R / 2
  · exact hlow i h
  simpa only [Nat.sub_sub_self hi] using (hlow (R - i) (by omega)).symm

include chains in
private theorem strong_sperner (hR : ∀ x : α, grade ℕ x ≤ R) {s : Finset α}
    (hs : ∀ t ⊆ s, IsChain (· < ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #(level α ((R + 1 - j) / 2)) := by
  have central {k : ℕ} := sum_range_center_eq_sum_Icc_of_symmetric (fun i ↦ #(level α i))
    (R := R) (k := k) (fun _ hi ↦ card_level_symm chains hi)
  by_cases hk : R + 1 ≤ k
  · have hmap : Set.MapsTo (grade ℕ) (univ : Finset α) (range (R + 1)) :=
      fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le (hR x))
    refine (card_le_card (subset_univ s)).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset (Icc_subset_Icc le_rfl hk))
    rw [← central le_rfl, card_eq_sum_card_fiberwise hmap]
    simp [level]
  classical
  let w (x : α) := if x ∈ s then 1 else 0
  have hw (x) : w x ≤ 1 := by unfold w; split <;> simp
  have hsum : ∑ x, w x = #s := (card_eq_sum_ite (subset_univ s)).symm
  obtain ⟨l, u, htotal, hstep⟩ := exists_chain_weights hs
  by_cases hzero : k = 0
  · have hz (x) : w x = 0 := by
      have : l x + w x + u x = 0 := (htotal x).trans hzero
      omega
    simp [← hsum, hz]
  let c := (R + 1 - k) / 2
  let n := R - 2 * c
  have hc : c ≤ (R + 1) / 2 := by unfold c; omega
  have hn : c + c + n = R := by unfold n c; omega
  have ho := outer_bound chains hR l w u hstep c hc
  have hm := central_bound chains l w u hw (fun x ↦ (htotal x).le)
    (fun x y h ↦ (hstep x y h).1) c n hn
  have he : R + 1 - 2 * c = n + 1 := by omega
  have hd : R - c = c + n := by omega
  rw [hsum, he, hd] at ho
  have hi := central (k := n + 1) (by omega)
  have hc' : (R + 1 - (n + 1)) / 2 = c := by omega
  rw [hc'] at hi
  rw [hi] at hm
  -- If there is one extra central grade, its size cancels the extra term on the left.
  have hlen : n + 1 = k ∨ n + 1 = k + 1 := by unfold c at hn; omega
  rcases hlen with h | h
  · rw [h] at hm ho
    omega
  · rw [h, sum_Icc_succ_top (by omega), Nat.add_mul, one_mul] at hm
    rw [h] at ho
    have hlast : (R + 1 - (k + 1)) / 2 = c := by omega
    rw [hlast] at hm
    omega

include chains in
private theorem isPeck_of_level_matchings (hR : ∀ x : α, grade ℕ x ≤ R) : IsPeck α R := by
  refine ⟨hR, fun hi ↦ card_level_symm chains hi, ?_, fun _ hs ↦
    strong_sperner chains hR fun t ht hc ↦ hs t ht (hc.mono_rel fun _ _ h ↦ h.le)⟩
  intro i _ j hj hij
  simp only [Set.mem_Iic] at hj
  obtain ⟨p, h₀, hg, -⟩ := chains i (R - 2 * i) (by omega)
  have h := card_le_card (hg (j - i) (by omega))
  rw [Nat.add_sub_of_le hij, card_map] at h
  unfold level at h₀
  dsimp only
  rw [← h₀, card_map]
  exact h

/-- A finite graded preorder with all grades at most `R` is Peck of rank bound `R` if
disjoint saturated chains cover each pair of opposite grades. The chains are indexed by
the upper grade, so their distinct endpoints exhaust it. The family may depend on the pair. -/
public theorem isPeck_of_disjoint_chains (hR : ∀ x : α, grade ℕ x ≤ R)
    (h : ∀ i n : ℕ, i + i + n = R →
      ∃ p : ℕ → {y : α // grade ℕ y = i + n} ↪ α,
        univ.map (p 0) = ({x : α | grade ℕ x = i} : Finset α) ∧
        ∀ t < n, ∀ y, p t y ⋖ p (t + 1) y) : IsPeck α R := by
  refine isPeck_of_level_matchings ?_ hR
  intro i n hn
  obtain ⟨p, h₀, hp⟩ := h i n hn
  have hg (t) (ht : t ≤ n) : univ.map (p t) ⊆ level α (i + t) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    have hx₀ := mem_map_of_mem (p 0) hx
    rw [h₀] at hx₀
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [grade_eq_add_of_forall_covBy (p := fun j ↦ p j x) (n := t)
      (fun j hj ↦ hp j (hj.trans_le ht) x), (mem_filter.mp hx₀).2]
  exact ⟨p, h₀, hg, fun t ht x ↦ (hp t ht x).lt⟩

end TauCeti
