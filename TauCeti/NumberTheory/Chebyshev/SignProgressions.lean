/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.ZMod.Basic

/-!
# Harmonic sums in the two sign classes

The two classes `±1` modulo `2t` occur on opposite sides of each positive multiple of `2t`.
Indexing by intervals of length `t` places at most one eligible integer in each interval.
The resulting bound on the sum of `log p / p` does not use primality.
-/

public section

open Finset

namespace TauCeti

-- The parity of the interval number gives the offset within that interval.
private theorem div_sign_classes {p t : ℕ}
    (hp : (p : ZMod (2 * t)) = 1 ∨ (p : ZMod (2 * t)) = -1) :
    (Even (p / t) ∧ p = t * (p / t) + 1) ∨
      (Odd (p / t) ∧ p = t * (p / t) + (t - 1)) := by
  by_cases hz : t = 0
  · subst t
    have h : (p : ZMod 0) = 1 ∨ (p : ZMod 0) = -1 := by simpa using hp
    have hint : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := h
    simp [show p = 1 by omega]
  by_cases h₁ : t = 1
  · subst t
    have h : (p : ZMod 2) = 1 ∨ (p : ZMod 2) = -1 := by simpa using hp
    rw [ZMod.neg_one_eq_one_iff.mpr (Or.inr rfl)] at h
    exact .inr (by simpa using ZMod.natCast_eq_one_iff_odd.mp (h.elim id id))
  have ht : 2 ≤ t := by omega
  have ht₀ : 0 < t := by omega
  let j := p / (2 * t)
  have he := Nat.div_add_mod p (2 * t)
  rcases hp with hp | hp
  · have hm : p % (2 * t) = 1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 2 * t)] using
        (ZMod.natCast_eq_natCast_iff p 1 (2 * t)).mp (by simpa using hp)
    have heq : p = t * (2 * j) + 1 := calc
      p = (2 * t) * j + 1 := by rw [hm] at he; exact he.symm
      _ = _ := by ring
    have hj : p / t = 2 * j := by
      rw [heq, Nat.mul_add_div ht₀, Nat.div_eq_of_lt (by omega : 1 < t), add_zero]
    exact .inl ⟨even_iff_two_dvd.mpr ⟨j, hj⟩, hj ▸ heq⟩
  · have hneg : ((2 * t - 1 : ℕ) : ZMod (2 * t)) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have hm : p % (2 * t) = 2 * t - 1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 * t - 1 < 2 * t)] using
        (ZMod.natCast_eq_natCast_iff p (2 * t - 1) (2 * t)).mp (hp.trans hneg.symm)
    have heq : p = t * (2 * j + 1) + (t - 1) := calc
      p = (2 * t) * j + (2 * t - 1) := by rw [hm] at he; exact he.symm
      _ = (2 * t) * j + (t + (t - 1)) := by congr 1; omega
      _ = _ := by ring
    have hj : p / t = 2 * j + 1 := by
      rw [heq, Nat.mul_add_div ht₀, Nat.div_eq_of_lt (by omega : t - 1 < t), add_zero]
    exact .inr ⟨⟨j, hj⟩, hj ▸ heq⟩

-- The first interval has only the zero-weight term, so it fits the inverse bound at zero.
private theorem log_div_le_div_index {p t : ℕ} {X : ℝ}
    (hcut : (p : ℝ) ≤ X) (hp : (p : ZMod (2 * t)) = 1 ∨ (p : ZMod (2 * t)) = -1) :
    Real.log p / (p : ℝ) ≤ (Real.log X / t) * ((p / t : ℕ) : ℝ)⁻¹ := by
  rcases eq_or_ne (p / t) 0 with h | h
  · have hp' : p ≤ 1 := by
      rcases div_sign_classes hp with h' | h'
      · simpa only [h, mul_zero, zero_add] using h'.2.le
      · simp [h] at h'
    interval_cases p <;> simp [h]
  · have hp' : 0 < p := by by_contra! h'; simp [show p = 0 by omega] at h
    have ht : t ≠ 0 := by rintro rfl; simp at h
    have hmul := Nat.div_mul_le_self p t
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp'
    have hX := hp₁.trans hcut
    calc
      _ ≤ Real.log X / ((p / t : ℕ) * (t : ℝ)) :=
        div_le_div₀ (Real.log_nonneg hX) (Real.log_le_log (by exact_mod_cast hp') hcut)
          (by positivity) (by exact_mod_cast hmul)
      _ = _ := by rw [mul_comm, div_mul_eq_div_div, div_eq_mul_inv (_ / _)]

/-- Up to `X`, the sum of `log p / p` in the two sign classes modulo `2t` is at most
`log X * (1 + log X) / t`. The integer `1` may be included: its weight is zero. -/
theorem sum_log_div_le_of_natCast_eq_one_or_eq_neg_one {s : Finset ℕ} {t : ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hcut : ∀ p ∈ s, (p : ℝ) ≤ X)
    (hs : ∀ p ∈ s, (p : ZMod (2 * t)) = 1 ∨ (p : ZMod (2 * t)) = -1) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / t := by
  let C := Real.log X / (t : ℝ)
  have hC : 0 ≤ C := div_nonneg (Real.log_nonneg hX) (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun p : ℕ ↦ p / t) (s : Set ℕ) := by
    intro p hp q hq h
    have hp' := div_sign_classes (hs p hp)
    have hq' := div_sign_classes (hs q hq)
    dsimp only at h
    rw [h] at hp'
    rcases hp' with hpe | hpo <;> rcases hq' with hqe | hqo
    · exact hpe.2.trans hqe.2.symm
    · exact ((Nat.not_even_iff_odd.mpr hqo.1) hpe.1).elim
    · exact ((Nat.not_even_iff_odd.mpr hpo.1) hqe.1).elim
    · exact hpo.2.trans hqo.2.symm
  calc
    _ ≤ ∑ j ∈ Icc 0 ⌊X⌋₊, C * (j : ℝ)⁻¹ := by
      refine sum_le_sum_of_injOn (fun p ↦ p / t) hinj (fun p hp ↦ ?_)
        (fun p hp ↦ log_div_le_div_index (hcut p hp) (hs p hp))
        (fun j _ _ ↦ mul_nonneg hC (by positivity))
      obtain ⟨i, hi, he⟩ := mem_image.mp hp
      rw [← he]
      exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.div_le_self i t).trans (Nat.le_floor (hcut i hi))⟩
    _ = C * (harmonic ⌊X⌋₊ : ℝ) := by
      have hI : Ioc 0 ⌊X⌋₊ = Icc 1 ⌊X⌋₊ := by ext j; simp; omega
      rw [← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum,
        Icc_eq_cons_Ioc (Nat.zero_le ⌊X⌋₊), sum_cons, hI]
      simp
    _ ≤ _ := by
      have hh := harmonic_floor_le_one_add_log X hX
      calc
        _ ≤ C * (1 + Real.log X) := mul_le_mul_of_nonneg_left hh hC
        _ = _ := by dsimp [C]; ring

end TauCeti
