/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Data.Nat.GCD

/-!
# Representatives modulo a primary component

In a torsion abelian group, the index of the `n`-primary component counts the elements of
order prime to `n`. Indeed, every coset has a unique such representative, even when neither
the primary component nor its quotient is finite.
-/

public section

/-- The quotient map modulo the `n`-primary component of a torsion abelian group is bijective
on the elements with order prime to `n`. -/
theorem IsAddTorsion.mk_primaryComponent_restrict_coprime_bijective {A : Type*} [AddCommGroup A]
    (hA : IsAddTorsion A) (n : ℕ) :
    Function.Bijective fun x : {x : A // (addOrderOf x).Coprime n} ↦
      (x.val : A ⧸ AddCommGroup.primaryComponent A n) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp (QuotientAddGroup.eq_iff_sub_mem.mp h)
    have hxy : addOrderOf (x - y) ∣ addOrderOf x * addOrderOf y := by
      simpa only [sub_eq_add_neg, addOrderOf_neg] using
        (AddCommute.all x (-y)).addOrderOf_add_dvd_mul_addOrderOf
    apply Subtype.ext
    exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((hx.mul_left hy).pow_right k) hxy
        (addOrderOf_dvd_of_nsmul_eq_zero hk)))
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    -- Split the order of x as a primary factor a and a coprime factor c.
    obtain ⟨a, c, hac, ha, hc⟩ := Nat.exists_eq_mul_dvd_pow_coprime (hA x).addOrderOf_pos.ne' n
    have hcx : c • a • x = 0 := by rw [← mul_smul, mul_comm, ← hac, addOrderOf_nsmul_eq_zero]
    have hcop := hc.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero hcx)
    obtain ⟨b, hb⟩ := exists_nsmul_eq_self_of_coprime ((hcop.pow_right _).of_dvd_right ha).symm
    refine ⟨⟨b • a • x, hc.of_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero ?_)⟩,
      QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
    · rw [smul_comm, hcx, smul_zero]
    · refine AddCommGroup.mem_primaryComponent.mpr ⟨addOrderOf x, ?_⟩
      have hax : a • (b • a • x - x) = 0 := by rw [smul_sub, smul_comm a b, hb, sub_self]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_of_nsmul_eq_zero hax).trans ha)
