/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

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
  -- Multiply by the product of the denominators of the values at the generators.
  let n : ℕ := ∏ x ∈ s, (f x).den
  have hle : AddSubgroup.closure (s : Set X) ≤
      (Int.castAddHom ℚ).range.comap ((AddMonoidHom.mulLeft (n : ℚ)).comp f) := by
    refine (AddSubgroup.closure_le _).mpr fun x hx ↦ ?_
    obtain ⟨m, hm⟩ : (f x).den ∣ n := Finset.dvd_prod_of_mem (fun x ↦ (f x).den) hx
    refine ⟨m * (f x).num, ?_⟩
    rw [comp_apply, coe_mulLeft, hm, Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, mul_comm ((f x).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  have hint (x : X) : ∃ z : ℤ, (z : ℚ) = n * f x := hle (hs ▸ AddSubgroup.mem_top x)
  choose degree hdegree using hint
  refine ⟨n, .mk' degree fun x y ↦ Int.cast_injective (α := ℚ) ?_,
    Finset.prod_pos fun x _ ↦ (f x).den_pos, fun x ↦ (hdegree x).symm⟩
  rw [Int.cast_add, hdegree, hdegree, hdegree, map_add, mul_add]

end AddMonoidHom
