/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import TauCeti.Data.ZMod.Divisibility

/-!
# The number of solutions of a linear congruence

The congruence `a x = b` modulo `n > 0` has `gcd(a, n)` solutions if `gcd(a, n)` divides `b`, and
none otherwise. Solvability is `ZMod.exists_dvd_sub_val_mul_iff_gcd_dvd`; the solutions are a
coset of the kernel of multiplication by `a`.

## Main results

* `ZMod.card_filter_mul_eq`: the number of solutions.
-/

public section

open Finset

namespace ZMod

variable {n : ℕ}

/-- **The number of solutions of a linear congruence.** Modulo `n`, the congruence `a x = b` has
`gcd(a, n)` solutions if `gcd(a, n) ∣ b`, and none otherwise. -/
theorem card_filter_mul_eq [NeZero n] (a b : ZMod n) :
    #{x : ZMod n | a * x = b} = if a.val.gcd n ∣ b.val then a.val.gcd n else 0 := by
  have hsolv : (∃ x, a * x = b) ↔ a.val.gcd n ∣ b.val := by
    rw [← Int.natCast_dvd_natCast, ← Int.gcd_natCast_natCast,
      ← exists_dvd_sub_val_mul_iff_gcd_dvd]
    refine exists_congr fun x ↦ ?_
    rw [← intCast_eq_intCast_iff_dvd_sub]
    simp [mul_comm]
  split_ifs with h
  swap
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ h (hsolv.1 ⟨x, hx⟩))
  obtain ⟨x₀, hx₀⟩ := hsolv.2 h
  -- The solutions are a translate of the kernel of multiplication by `a`.
  have hker : #{x : ZMod n | a * x = b} = Nat.card (AddMonoidHom.mulLeft a).ker := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_nbij' (· - x₀) (· + x₀) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ ↦ by simp)
      fun x _ ↦ by simp
    · simp_all [mul_sub, AddMonoidHom.mem_ker]
    · simp_all [mul_add, AddMonoidHom.mem_ker]
  have hrange : (AddMonoidHom.mulLeft a).range = AddSubgroup.zmultiples a := by
    ext y
    simp only [AddMonoidHom.mem_range, AddMonoidHom.coe_mulLeft, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, by simpa [mul_comm] using hx⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by simpa [mul_comm] using hk⟩⟩
  have hmul := (AddMonoidHom.mulLeft a).ker.card_mul_index
  rw [AddSubgroup.index_ker, hrange, Nat.card_zmultiples, Nat.card_zmod, ← natCast_zmod_val a,
    addOrderOf_coe _ (NeZero.ne n), natCast_zmod_val, Nat.gcd_comm n] at hmul
  have hdn : a.val.gcd n ∣ n := Nat.gcd_dvd_right _ _
  have hpos : 0 < n / a.val.gcd n :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdn) (Nat.gcd_pos_of_pos_right _ (NeZero.pos n))
  rw [hker]
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans (Nat.mul_div_cancel' hdn).symm)

end ZMod
