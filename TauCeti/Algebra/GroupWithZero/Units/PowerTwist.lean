/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import TauCeti.Algebra.GroupWithZero.Units.CardPowEq
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# Counting power fibers by their unit twists

An upper bound for the number of nonzero power values of each scalar multiple of a function
also gives a lower bound for the number of points on its power equation. Double counting the
twists works over any finite commutative group with zero whose units are cyclic.
-/

public section

open Finset

namespace TauCeti

variable {α F : Type*} [Fintype α] [CommGroupWithZero F] [IsCyclic Fˣ] [DecidableEq F]

section
variable [Fintype F]

private theorem card_filter_units_pow_eq_one {c : ℕ} (hc : c ∣ Nat.card F - 1) :
    #{t : Fˣ | (t : F) ^ c = 1} = c := by
  classical
  simp only [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  -- The kernel of the power homomorphism is the subtype of units with that power equal to one.
  change Nat.card (powMonoidHom c : Fˣ →* Fˣ).ker = c
  rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_eq_right hc]

/-- Counting over all unit twists counts each nonzero evaluation exactly `c` times when
`c` divides the order of the unit group. -/
theorem sum_card_filter_unit_mul_pow_eq_one (f : α → F) {c : ℕ} (hc : c ∣ Nat.card F - 1) :
    ∑ t : Fˣ, #{x | ((t : F) * f x) ^ c = 1} = c * #{x | f x ≠ 0} := by
  classical
  have hc0 := (Nat.pos_of_dvd_of_pos hc (Nat.sub_pos_of_lt (Finite.one_lt_card (α := F)))).ne'
  have hx (x : α) : (∑ t : Fˣ, if ((t : F) * f x) ^ c = 1 then 1 else 0) =
      if f x ≠ 0 then c else 0 := by
    by_cases h : f x = 0
    · simp [h, zero_pow hc0]
    · rw [ite_eq_left h]
      calc
        _ = ∑ t : Fˣ, if (t : F) ^ c = 1 then 1 else 0 :=
          Fintype.sum_equiv (Equiv.mulRight (Units.mk0 (f x) h)) _ _ fun t ↦ by
            simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0]
            rfl
        _ = c := by rw [sum_boole, Nat.cast_id, card_filter_units_pow_eq_one hc]
  calc
    _ = ∑ x : α, ∑ t : Fˣ, if ((t : F) * f x) ^ c = 1 then 1 else 0 := by
      simp_rw [card_filter]
      exact sum_comm
    _ = ∑ x : α, if f x ≠ 0 then c else 0 := sum_congr rfl fun x _ ↦ hx x
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

end

private theorem count_bounds_of_twist_sum {e r m B n s q : ℕ} (he : 0 < e)
    (hr : r ≤ m) (hq : r + n = q) (hu : e * s ≤ q + B)
    (hl : e * n ≤ e * s + (e - 1) * (q + B)) :
    r + e * s ≤ q + e * (m + B) ∧ q ≤ r + e * s + e * (m + B) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp only [Nat.succ_sub_one] at hl
  subst q
  constructor <;> nlinarith [Nat.mul_le_mul_left e hr]

/-- Upper bounds for the nonzero power values in every unit twist give two-sided bounds for the
number of solutions of `y ^ d = f x`, allowing at most `m` zeros of `f`. -/
theorem card_pow_eq_bounds_of_twist_bounds [Finite F] {d m B : ℕ} (hd : d ≠ 0) (f : α → F)
    (hz : #{x | f x = 0} ≤ m)
    (ht : ∀ t : Fˣ, (Nat.card F - 1).gcd d *
      #{x | ((t : F) * f x) ^ ((Nat.card F - 1) / (Nat.card F - 1).gcd d) = 1} ≤
        Nat.card α + B) :
    Nat.card {z : α × F // z.2 ^ d = f z.1} ≤ Nat.card α + (Nat.card F - 1).gcd d * (m + B) ∧
      Nat.card α ≤ Nat.card {z : α × F // z.2 ^ d = f z.1} + (Nat.card F - 1).gcd d * (m + B) := by
  classical
  let := Fintype.ofFinite F
  let e := (Nat.card F - 1).gcd d
  let c := (Nat.card F - 1) / e
  let S (t : Fˣ) := #{x | ((t : F) * f x) ^ c = 1}
  let K (t : Fˣ) := (t : F) ^ c = 1
  have hq : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ hq
  have hed : e ∣ Nat.card F - 1 := Nat.gcd_dvd_left ..
  have hcd : c ∣ Nat.card F - 1 := Nat.div_dvd_of_dvd hed
  have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd hq hed) he
  have hec : e * c = Nat.card F - 1 := Nat.mul_div_cancel' hed
  have hk : #{t | K t} = c := card_filter_units_pow_eq_one hcd
  have hkn : #{t | ¬ K t} = (e - 1) * c := by
    have h := card_filter_add_card_filter_not (s := univ) K
    rw [hk, card_univ, ← Nat.card_eq_fintype_card, Nat.card_units, ← hec] at h
    have hsplit : (e - 1) * c + c = e * c := by
      rw [← Nat.succ_mul, show (e - 1).succ = e by omega]
    omega
  have hK (t : Fˣ) : K t ↔ (t : F) ^ c = 1 := Iff.rfl
  have hS_sum : ∑ t : Fˣ, S t = c * #{x | f x ≠ 0} := sum_card_filter_unit_mul_pow_eq_one f hcd
  have hsum : ∑ t : Fˣ, e * S t ≤ ∑ t : Fˣ, if K t then e * S 1 else Nat.card α + B := by
    apply sum_le_sum
    intro t _
    by_cases h : K t
    · have hS : S t = S 1 := by simp [S, mul_pow, (hK t).mp h]
      simp [h, hS]
    · rw [ite_eq_right h]
      exact ht t
  rw [← mul_sum, hS_sum,
    sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id,
    hk, hkn] at hsum
  have hbound : e * #{x | f x ≠ 0} ≤ e * S 1 + (e - 1) * (Nat.card α + B) := by
    apply Nat.le_of_mul_le_mul_left (c := c) _ hc
    nlinarith only [hsum]
  have hcard : Nat.card {z : α × F // z.2 ^ d = f z.1} = #{x | f x = 0} + e * S 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa only [S, e, c, Units.val_one, one_mul] using
      card_filter_pow_eq_eq_card_filter_zero_add_mul hd f
  rw [hcard]
  exact count_bounds_of_twist_sum he hz
    (by simpa [Nat.card_eq_fintype_card] using
      card_filter_add_card_filter_not (s := univ) (f · = 0))
    (ht 1) hbound

end TauCeti
