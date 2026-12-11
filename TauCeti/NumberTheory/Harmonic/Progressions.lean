/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Harmonic bounds over residue classes

Weighting the reciprocals in the progression `p + δ ≡ 0 (mod m)` by `m` still costs at
most twice the harmonic sum at the original cutoff when `|δ| ≤ 1`. This is useful when a
loss charged at each prime is amplified by the modulus on just a few residue classes.

## Sign classes

Above `1`, a finite set in the residue classes `±1` has at most two terms per
block of length the modulus, when the blocks are indexed by the quotient of `p + 1`.
This bounds the sum of `log p / p` without any prime-counting estimate; at the modulus
`2 ^ (n + 2)` the bound is `log X * (1 + log X) / 2 ^ n`.
-/

public section

open Finset

namespace TauCeti

/-- The sum of `m / p` over a finite subset of `2 ≤ p < B` with `m ∣ p + δ`,
for `-1 ≤ δ ≤ 1`, is at most twice the `B`-th harmonic number. -/
theorem sum_natCast_div_le_two_mul_harmonic_of_dvd_add {S : Finset ℕ} {m B : ℕ} {δ : ℤ}
    (hδ : δ ∈ Set.Icc (-1) 1) (hS : ∀ p ∈ S, 2 ≤ p ∧ p < B ∧ (m : ℤ) ∣ (p : ℤ) + δ) :
    ∑ p ∈ S, (m : ℝ) / p ≤ 2 * (harmonic B : ℝ) := by
  let c (p : ℕ) := ((p : ℤ) + δ).toNat / m
  have hbounds (p : ℕ) (hp : p ∈ S) :
      0 < ((p : ℤ) + δ).toNat ∧ ((p : ℤ) + δ).toNat ≤ B ∧
        ((p : ℤ) + δ).toNat ≤ 2 * p := by
    obtain ⟨hp₂, hpB, _⟩ := hS p hp
    obtain ⟨hlo, hhi⟩ := hδ
    omega
  have hmul (p : ℕ) (hp : p ∈ S) : m * c p = ((p : ℤ) + δ).toNat := by
    have hz : 0 ≤ (p : ℤ) + δ := by have := (hbounds p hp).1; omega
    have hd : m ∣ ((p : ℤ) + δ).toNat := by
      exact_mod_cast (show (m : ℤ) ∣ (↑(((p : ℤ) + δ).toNat) : ℤ) by
        rw [Int.toNat_of_nonneg hz]; exact (hS p hp).2.2)
    exact Nat.mul_div_cancel' hd
  have hcpos (p : ℕ) (hp : p ∈ S) : 0 < c p := by
    apply Nat.pos_of_ne_zero
    intro hc
    exact (hbounds p hp).1.ne' (by simpa [hc] using (hmul p hp).symm)
  rw [cast_harmonic_eq_sum_Ioc, mul_sum]
  refine sum_le_sum_of_injOn c ?_ ?_ ?_ (by intros; positivity)
  · intro p hp q hq heq
    have h := (hmul p hp).symm.trans (congrArg (m * ·) heq) |>.trans (hmul q hq)
    have hp' := (hbounds p hp).1
    omega
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact mem_Ioc.mpr ⟨hcpos p hp, (Nat.le_of_dvd (hbounds p hp).1
      ⟨m, by rw [mul_comm, hmul p hp]⟩).trans (hbounds p hp).2.1⟩
  · intro p hp
    have h : m * c p ≤ 2 * p := (hmul p hp).trans_le (hbounds p hp).2.2
    have hp' : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans_le (hS p hp).1)
    have hc' : 0 < (c p : ℝ) := by exact_mod_cast hcpos p hp
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp' hc']
    exact_mod_cast h

/-- Each block indexed by `(p + 1) / q` contains at most two integers in the sign classes
modulo `q`. For `p ≥ 2` the block index is positive, so a nonnegative block weight `g`
majorizing the individual weights `f` bounds their sum by twice the sum of the block weights. -/
theorem sum_le_two_nsmul_sum_Ioc_of_natCast_eq_one_or_neg_one
    {α : Type*} [AddCommMonoid α] [Preorder α] [AddLeftMono α]
    {s : Finset ℕ} {q X : ℕ} {f g : ℕ → α}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ (p + 1) / q ≤ X ∧ ((p : ZMod q) = 1 ∨ (p : ZMod q) = -1))
    (hg : ∀ j ∈ Ioc 0 X, 0 ≤ g j)
    (hfg : ∀ p ∈ s, 0 < (p + 1) / q → f p ≤ g ((p + 1) / q)) :
    ∑ p ∈ s, f p ≤ 2 • ∑ j ∈ Ioc 0 X, g j := by
  let e (p : ℕ) := ((p + 1) / q, (p + 1) % q)
  have he (p : ℕ) : q * (e p).1 + (e p).2 = p + 1 := Nat.div_add_mod _ _
  have hmem (p : ℕ) (hp : p ∈ s) : e p ∈ Ioc 0 X ×ˢ ({0, 2} : Finset ℕ) := by
    obtain ⟨hp₂, hpX, hpq⟩ := hs p hp
    have hr : (e p).2 = 0 ∨ (e p).2 = 2 := by
      rcases hpq with h | h
      · have hcast : ((p + 1 : ℕ) : ZMod q) = (2 : ℕ) := by
          simp [Nat.cast_succ, h, one_add_one_eq_two]
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
        suffices 2 % q = 0 ∨ 2 % q = 2 by simpa only [e, hmod]
        by_cases hq : 2 < q
        · exact Or.inr (Nat.mod_eq_of_lt hq)
        · interval_cases q <;> decide
      · have hcast : ((p + 1 : ℕ) : ZMod q) = 0 := by simp [Nat.cast_succ, h]
        exact Or.inl (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hcast))
    have hj : 0 < (e p).1 := Nat.pos_of_ne_zero fun hz ↦ by
      have heq := he p
      rw [hz, mul_zero, zero_add] at heq
      omega
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨hj, hpX⟩, by simpa only [mem_insert, mem_singleton]⟩
  calc
    _ ≤ ∑ i ∈ Ioc 0 X ×ˢ ({0, 2} : Finset ℕ), g i.1 := by
      refine sum_le_sum_of_injOn e ?_ ?_ (fun p hp ↦ hfg p hp (mem_Ioc.mp (mem_product.mp
        (hmem p hp)).1).1) (fun i hi _ ↦ hg i.1 (mem_product.mp hi).1)
      · intro a _ b _ hab
        have := congrArg (fun i : ℕ × ℕ ↦ q * i.1 + i.2) hab
        simpa only [he, Nat.add_right_cancel_iff] using this
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        exact hmem p hp
    _ = _ := by
      simp only [sum_product, sum_const, card_insert_of_notMem (by decide : 0 ∉ {2}),
        card_singleton, Nat.reduceAdd, ← smul_sum]

/-- A harmonic subsum above `1` in the two sign classes modulo `q` gains a factor `4/q`
compared to the full harmonic sum up to the cutoff. -/
theorem sum_inv_natCast_le_div_mul_harmonic_of_natCast_eq_one_or_neg_one {s : Finset ℕ} {q X : ℕ}
    (hs : ∀ p ∈ s, 2 ≤ p ∧ p ≤ X ∧ ((p : ZMod q) = 1 ∨ (p : ZMod q) = -1)) :
    ∑ p ∈ s, (p : ℝ)⁻¹ ≤ (4 / q) * (harmonic X : ℝ) := by
  rw [cast_harmonic_eq_sum_Ioc]
  rcases eq_or_ne q 1 with rfl | hq
  · have hsub : s ⊆ Ioc 0 X := fun j hj ↦
      mem_Ioc.mpr ⟨zero_lt_two.trans_le (hs j hj).1, (hs j hj).2.1⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans ?_
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  calc
    _ ≤ 2 • ∑ j ∈ Ioc 0 X, (2 / q) * (j : ℝ)⁻¹ := by
      refine sum_le_two_nsmul_sum_Ioc_of_natCast_eq_one_or_neg_one (q := q) ?_
        (by intros; positivity) ?_
      · intro p hp
        obtain ⟨hp₂, hpX, hsign⟩ := hs p hp
        refine ⟨hp₂, ?_, hsign⟩
        rcases Nat.eq_zero_or_pos q with rfl | hq₀
        · simp
        · -- Since `q ≠ 1`, here `2 ≤ q`, so the quotient `(p + 1) / q` is below `p + 1`.
          have hdouble : p + 1 < (p + 1) * 2 := by omega
          have hmul : p + 1 < (p + 1) * q :=
            hdouble.trans_le (Nat.mul_le_mul_left (p + 1) (by omega))
          exact (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq₀).mpr hmul)).trans hpX
      · intro p hp hj
        have hp₂ := (hs p hp).1
        have hq₀ : 0 < q := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj
        -- For `p ≥ 2`, the block start `q * ((p + 1) / q)` is at most `2 * p`.
        have hsucc : p + 1 ≤ 2 * p := by omega
        have hmul := (Nat.mul_div_le (p + 1) q).trans hsucc
        have hmul' : (q : ℝ) * ((p + 1) / q : ℕ) ≤ 2 * p := by exact_mod_cast hmul
        rw [← div_eq_mul_inv, div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        simpa [mul_comm] using hmul'
    _ = _ := by rw [← mul_sum, nsmul_eq_mul, ← mul_assoc]; ring

/-- The sum of `log p / p` over a finite set whose elements `p ≥ 2` are at most `X` and in the
sign classes modulo `q` is at most `4 / q` times `log X` times the harmonic number of `⌊X⌋₊`,
without any primality assumption. -/
theorem sum_log_div_le_mul_harmonic_of_natCast_eq_one_or_neg_one {s : Finset ℕ} {q : ℕ} {X : ℝ}
    (hs : ∀ p ∈ s, 2 ≤ p → (p : ℝ) ≤ X ∧ ((p : ZMod q) = 1 ∨ (p : ZMod q) = -1)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * ((4 / q) * (harmonic ⌊X⌋₊ : ℝ)) := by
  -- The terms at `0` and `1` vanish.
  rw [← sum_filter_of_ne (p := fun p ↦ 2 ≤ p) fun p _ hp ↦ by
    by_contra! h
    interval_cases p <;> simp at hp]
  by_cases hX : 1 ≤ X
  swap
  · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge hX), harmonic_zero, Rat.cast_zero, mul_zero, mul_zero]
    refine (sum_eq_zero fun p hp ↦ ?_).le
    obtain ⟨hp, hp₂⟩ := mem_filter.mp hp
    have hp₂' : (2 : ℝ) ≤ p := by exact_mod_cast hp₂
    exact absurd ((by norm_num : (1 : ℝ) ≤ 2).trans (hp₂'.trans (hs p hp hp₂).1)) hX
  calc
    _ ≤ ∑ p ∈ s.filter (2 ≤ ·), Real.log X * (p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hp, hp₂⟩ := mem_filter.mp hp
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) (hs p hp hp₂).1)
        (by positivity)
    _ ≤ Real.log X * ((4 / q) * (harmonic ⌊X⌋₊ : ℝ)) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left
        (sum_inv_natCast_le_div_mul_harmonic_of_natCast_eq_one_or_neg_one fun p hp ↦ ?_)
        (Real.log_nonneg hX)
      obtain ⟨hp, hp₂⟩ := mem_filter.mp hp
      exact ⟨hp₂, Nat.le_floor (hs p hp hp₂).1, (hs p hp hp₂).2⟩

/-- The `log p / p` sum over a finite set whose elements `p ≥ 2` are at most `X` and congruent to
`±1` modulo `2 ^ (n + 2)` is at most `log X * (1 + log X) / 2 ^ n`. -/
theorem sum_log_div_le_of_natCast_eq_one_or_neg_one_two_pow {n : ℕ} {s : Finset ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hs : ∀ p ∈ s, 2 ≤ p → (p : ℝ) ≤ X ∧
      ((p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ n := by
  calc
    _ ≤ _ := sum_log_div_le_mul_harmonic_of_natCast_eq_one_or_neg_one hs
    _ ≤ Real.log X * ((4 / (↑(2 ^ (n + 2) : ℕ) : ℝ)) * (1 + Real.log X)) := by
      gcongr
      · exact Real.log_nonneg hX
      · exact harmonic_floor_le_one_add_log X hX
    _ = _ := by push_cast; rw [pow_add]; ring

end TauCeti
