/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

/-!
# Variation of a continuous real angle

The difference between the endpoint values of a continuous real angle is bounded by π times
one more than the number of interior zeros of its cosine. This controls the variation of an
argument by the zeros of the real part.

## References

* Axiom Math, [`ZetaZerosV2`, `ArgumentVariation.lean`](https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/ArgumentVariation.lean#L148-L224)
  (prior formalization of the sign-change count).
-/

public section

open Set

namespace TauCeti

private theorem exists_cos_zero_of_pi_lt_sub {u v : ℝ} (h : Real.pi < v - u) :
    ∃ w ∈ Ioo u v, Real.cos w = 0 := by
  let n : ℤ := ⌊(u - Real.pi / 2) / Real.pi⌋ + 1
  have hn : (↑n : ℝ) ≤ (u - Real.pi / 2) / Real.pi + 1 := by
    dsimp [n]
    push_cast
    linarith [Int.floor_le ((u - Real.pi / 2) / Real.pi)]
  have hlt : (u - Real.pi / 2) / Real.pi < (↑n : ℝ) := by
    simp [n]
  refine ⟨(n : ℝ) * Real.pi + Real.pi / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [(div_lt_iff₀ Real.pi_pos).mp hlt]
  · have hn' : (↑n : ℝ) - 1 ≤ (u - Real.pi / 2) / Real.pi := by linarith
    linarith [(le_div_iff₀ Real.pi_pos).mp hn']
  · rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

private theorem abs_sub_le_pi_of_cos_ne_zero {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b)) (hnz : ∀ t ∈ Ioo a b, Real.cos (θ t) ≠ 0) :
    |θ b - θ a| ≤ Real.pi := by
  by_contra! h
  have hminmax : Real.pi < max (θ a) (θ b) - min (θ a) (θ b) := by
    rwa [max_sub_min_eq_abs]
  obtain ⟨w, hw, hzero⟩ := exists_cos_zero_of_pi_lt_sub hminmax
  have hw' : w ∈ uIoo (θ a) (θ b) := hw
  obtain ⟨t, ht, htw⟩ := intermediate_value_uIcc (uIcc_of_le hab ▸ hθ) ⟨hw.1.le, hw.2.le⟩
  rw [uIcc_of_le hab] at ht
  have hta : a < t := ht.1.lt_of_ne fun e ↦ left_notMem_uIoo (by simpa only [← htw, e] using hw')
  have htb : t < b := ht.2.lt_of_ne fun e ↦ right_notMem_uIoo (by simpa only [← htw, e] using hw')
  exact hnz t ⟨hta, htb⟩ (htw ▸ hzero)

private theorem ncard_setOf_cos_eq_zero_split {θ : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Ioo a b)
    (hz : Real.cos (θ c) = 0)
    (hfin : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.Finite) :
    {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}.ncard +
      {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}.ncard + 1 =
        {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard := by
  set A := {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}
  set B := {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}
  set S := {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}
  have ha : A ⊆ S := fun _ h ↦ ⟨⟨h.1.1, h.1.2.trans hc.2⟩, h.2⟩
  have hb : B ⊆ S := fun _ h ↦ ⟨⟨hc.1.trans h.1.1, h.1.2⟩, h.2⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr fun x h₁ h₂ ↦ (h₁.1.2.asymm h₂.1.1)
  have hcs : c ∉ A ∪ B := by simp [A, B]
  have hsplit : S = insert c (A ∪ B) := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact mem_insert_of_mem _ (Or.inl ⟨⟨hx.1.1, hlt⟩, hx.2⟩)
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (Or.inr ⟨⟨hgt, hx.1.2⟩, hx.2⟩)
    · rintro (rfl | hx)
      · exact ⟨hc, hz⟩
      · exact hx.elim (fun h ↦ ha h) (fun h ↦ hb h)
  rw [hsplit, Set.ncard_insert_of_notMem hcs ((hfin.subset ha).union (hfin.subset hb)),
    Set.ncard_union_eq hd (hfin.subset ha) (hfin.subset hb)]

/-- The variation between the endpoints of a continuous real angle is at most π times one
more than the number of zeros of its cosine in the interior. -/
theorem abs_sub_le_ncard_add_one_mul_pi {θ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hθ : ContinuousOn θ (Icc a b))
    (hfin : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.Finite) :
    |θ b - θ a| ≤ ({x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard + 1) * Real.pi := by
  generalize he : {x | x ∈ Ioo a b ∧ Real.cos (θ x) = 0}.ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : ∃ c ∈ Ioo a b, Real.cos (θ c) = 0
    · obtain ⟨c, hc, hz⟩ := h
      have hleft : {x | x ∈ Ioo a c ∧ Real.cos (θ x) = 0}.Finite :=
        hfin.subset fun _ ht ↦ ⟨⟨ht.1.1, ht.1.2.trans hc.2⟩, ht.2⟩
      have hright : {x | x ∈ Ioo c b ∧ Real.cos (θ x) = 0}.Finite :=
        hfin.subset fun _ ht ↦ ⟨⟨hc.1.trans ht.1.1, ht.1.2⟩, ht.2⟩
      have hcard := ncard_setOf_cos_eq_zero_split (θ := θ) hc hz hfin
      rw [he] at hcard
      have hL := ih _ (by omega) hc.1.le (hθ.mono (Icc_subset_Icc_right hc.2.le)) hleft rfl
      have hR := ih _ (by omega) hc.2.le (hθ.mono (Icc_subset_Icc_left hc.1.le)) hright rfl
      have hcardR := congrArg (fun m : ℕ ↦ (m : ℝ)) hcard
      push_cast at hcardR
      calc
        |θ b - θ a| ≤ |θ c - θ a| + |θ b - θ c| := by
          calc
            |θ b - θ a| = |(θ c - θ a) + (θ b - θ c)| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by
          refine (add_le_add hL hR).trans_eq ?_
          rw [← add_mul]
          congr 1
          linarith only [hcardR]
    · have hπ := abs_sub_le_pi_of_cos_ne_zero hab hθ fun t ht hz ↦ h ⟨t, ht, hz⟩
      exact hπ.trans (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n])

end TauCeti
