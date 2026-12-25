/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.GroupTheory.Finiteness
import TauCeti.Data.Rat.ZMultiples

/-!
# Clearing denominators of rational characters

A rational-valued additive character of a finitely generated abelian group, such as a finite product
of copies of `ℤ`, becomes integer valued after multiplication by a positive natural number. This
supplies a discrete grading from a rational one while preserving its strict inequalities.
-/

public section

namespace AddMonoidHom

/-- **Clearing denominators of a rational character.** A positive natural multiple of a
rational-valued character of a finitely generated additive group is the cast of an integer
character. -/
theorem exists_pos_nat_mul_eq_intCast {X : Type*} [AddCommGroup X] [IsAddFG X] (f : X →+ ℚ) :
    ∃ (n : ℕ) (degree : X →+ ℤ), 0 < n ∧ ∀ x, n * f x = (degree x : ℚ) := by
  obtain ⟨s, hs⟩ := AddGroup.isAddFG_iff.mp ‹IsAddFG X›
  -- The values at the generators have a common denominator `n`, so all values lie in `ℤ (1 / n)`.
  obtain ⟨n, hn, h⟩ := Rat.exists_forall_mem_zmultiples_inv_natCast fun x : s ↦ f x
  have hle : AddSubgroup.closure (s : Set X) ≤ (AddSubgroup.zmultiples (n : ℚ)⁻¹).comap f :=
    (AddSubgroup.closure_le _).mpr fun x hx ↦ h ⟨x, hx⟩
  have hint (x : X) : ∃ z : ℤ, (z : ℚ) = n * f x := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (AddSubgroup.mem_comap.mp (hle (hs ▸ AddSubgroup.mem_top x)))
    exact ⟨z, by rw [← hz, zsmul_eq_mul, mul_left_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_one]⟩
  choose degree hdegree using hint
  refine ⟨n, .mk' degree fun x y ↦ Int.cast_injective (α := ℚ) ?_, hn, fun x ↦ (hdegree x).symm⟩
  rw [Int.cast_add, hdegree, hdegree, hdegree, map_add, mul_add]

end AddMonoidHom
