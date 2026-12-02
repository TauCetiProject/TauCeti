/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The period of a group element along its orbit

For a group `G` acting on `α`, the period of `g : G` at `a` is the least `n > 0` with
`g ^ n • a = a`, or zero if no such `n` exists. It is constant along the orbit of `a` under
the powers of `g` (`MulAction.minimalPeriod_zpow_smul`), and any point `a` is a `g ^ j`-translate
of its `Subgroup.zpowers g`-orbit representative `⟦a⟧.out` (`MulAction.exists_zpow_smul_eq_out`).
Mathlib has `MulAction.period` and its divisibility API
(`MulAction.pow_smul_eq_iff_minimalPeriod_dvd`) but not this invariance.
For a point fixed by `g ^ 2`, `MulAction.zpow_smul_eq_ite_of_sq_smul_eq` reads the translated
point off the parity of the exponent using Mathlib's `MulAction.zpow_smul_eq_iff_period_dvd` and
`MulAction.zpow_mod_period_smul`. The product version
`MulAction.mul_zpow_smul_eq_ite_of_smul_eq` applies when the second factor fixes the point and
its translate by the first factor, whose square fixes the point.
-/

public section

namespace MulAction

/-- **The period of `g` is constant along the orbit of `⟨g⟩`**: translating a point by a power of
`g` does not change the period of `g` there. -/
@[simp]
theorem minimalPeriod_zpow_smul {G α : Type*} [Group G] [MulAction G α] (g : G) (j : ℤ)
    (a : α) : Function.minimalPeriod (g • ·) (g ^ j • a) = Function.minimalPeriod (g • ·) a := by
  have key : ∀ (b : α) (i : ℤ),
      Function.minimalPeriod (g • ·) (g ^ i • b) ∣ Function.minimalPeriod (g • ·) b :=
    fun b i ↦ pow_smul_eq_iff_minimalPeriod_dvd.mp (by
      rw [← mul_smul, ← zpow_natCast, ← zpow_add, add_comm, zpow_add, zpow_natCast, mul_smul,
        pow_smul_eq_iff_minimalPeriod_dvd.mpr dvd_rfl])
  refine Nat.dvd_antisymm (key a j) ?_
  have h := key (g ^ j • a) (-j)
  rwa [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h

/-- Any point `a` is a `g ^ j`-translate of its `Subgroup.zpowers g`-orbit representative
`⟦a⟧.out`. -/
@[to_additive /-- Any point `a` is a `(j • g) +ᵥ ·`-translate of its
`AddSubgroup.zmultiples g`-orbit representative `⟦a⟧.out`. -/]
theorem exists_zpow_smul_eq_out {G α : Type*} [Group G] [MulAction G α] (g : G) (a : α) :
    ∃ j : ℤ, g ^ j • a = (⟦a⟧ : orbitRel.Quotient (Subgroup.zpowers g) α).out := by
  obtain ⟨h, hh⟩ := (orbitRel_apply (G := Subgroup.zpowers g)).mp
    (Quotient.eq.mp (Quotient.out_eq (⟦a⟧ : orbitRel.Quotient (Subgroup.zpowers g) α)))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h.property
  exact ⟨j, by rw [hj]; exact hh⟩

/-- If `g ^ 2` fixes `a`, then an even power of `g` fixes `a` and an odd power of `g` sends
it to `g • a`. -/
theorem zpow_smul_eq_ite_of_sq_smul_eq {G α : Type*} [Group G] [MulAction G α] (g : G)
    {a : α} (ha : g ^ 2 • a = a) (n : ℤ) : g ^ n • a = if Even n then a else g • a := by
  have hperiod : (period g a : ℤ) ∣ 2 :=
    zpow_smul_eq_iff_period_dvd.mp (by simpa only [zpow_ofNat] using ha)
  have hmod : g ^ n • a = g ^ (n % 2) • a := by
    rw [← zpow_mod_period_smul n, ← Int.emod_emod_of_dvd n hperiod, zpow_mod_period_smul]
  rw [hmod]
  by_cases hn : Odd n
  · rw [Int.odd_iff.mp hn, zpow_one, ite_eq_right (Int.not_even_iff_odd.mpr hn)]
  · rw [Int.not_odd_iff.mp hn, zpow_zero, one_smul, ite_eq_left (Int.not_odd_iff_even.mp hn)]

/-- If `σ` fixes both `a` and `c • a` and `c ^ 2` fixes `a`, even powers of `c * σ`
fix `a` and odd powers send it to `c • a`. -/
theorem mul_zpow_smul_eq_ite_of_smul_eq {G α : Type*} [Group G] [MulAction G α]
    {c σ : G} {a : α} (hfix : σ • a = a) (hconj : σ • (c • a) = c • a)
    (hc : c ^ 2 • a = a) (n : ℤ) :
    (c * σ) ^ n • a = if Even n then a else c • a := by
  have hsq : (c * σ) ^ 2 • a = a := by
    simpa only [pow_two, mul_smul, hfix, hconj] using hc
  rw [zpow_smul_eq_ite_of_sq_smul_eq _ hsq, mul_smul, hfix]

end MulAction
