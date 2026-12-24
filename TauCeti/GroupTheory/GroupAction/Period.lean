/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# The period of a group element along its orbit

For a group `G` acting on `α`, the period of `g : G` at `a` is the least `n > 0` with
`g ^ n • a = a`, or zero if no such `n` exists. It is constant along the orbit of `a` under
the powers of `g` (`MulAction.minimalPeriod_zpow_smul`).

If `a` is a point of period `n` of the action of `g`, then an integer power `g ^ m` acts on `a` as
the power reduced modulo `n` (`Function.IsPeriodicPt.zpow_emod_smul`). This is the integer-power
analogue of `Function.IsPeriodicPt.iterate_mod_apply`; unlike in `MulAction.zpow_mod_period_smul`,
`n` is any period of `a`, not necessarily the minimal one.

For a point fixed by `g ^ 2`, `MulAction.zpow_smul_eq_ite_of_sq_smul_eq` reads the translated
point off the parity of the exponent. The product version
`MulAction.mul_zpow_smul_eq_ite_of_smul_eq` applies when the second factor fixes the point and
its translate by the first factor, whose square fixes the point.

Every period is positive at a point with finite orbit (`MulAction.period_pos_of_finite_orbit`). If
`G` acts by automorphisms on a finitely generated group with finite orbits, then every `g : G` has a
power which acts trivially (`MulDistribMulAction.exists_forall_pow_smul_eq`). For such an action the
iterates of the automorphism `MulDistribMulAction.toMulEquiv X g` are given by the powers of `g`
(`MulDistribMulAction.iterate_toMulEquiv_apply`).
-/

public section

/-- If `a` is a point of period `n` of the action of `g`, then `g ^ m` acts on `a` as
`g ^ (m % n)`. -/
@[to_additive /-- If `a` is a point of period `n` of the action of `g`, then `m • g` acts on `a`
as `(m % n) • g`. -/]
theorem Function.IsPeriodicPt.zpow_emod_smul {G α : Type*} [Group G] [MulAction G α] {g : G}
    {n : ℕ} {a : α} (h : IsPeriodicPt (g • ·) n a) (m : ℤ) : g ^ (m % n) • a = g ^ m • a := by
  have hdvd : (MulAction.period g a : ℤ) ∣ n := Int.natCast_dvd_natCast.2 <|
    MulAction.pow_smul_eq_iff_period_dvd.1 (MulAction.isPeriodicPt_smul_iff.1 h)
  rw [← MulAction.zpow_mod_period_smul m, ← MulAction.zpow_mod_period_smul (m % n),
    Int.emod_emod_of_dvd m hdvd]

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

/-- If `g ^ 2` fixes `a`, then an even power of `g` fixes `a` and an odd power of `g` sends
it to `g • a`. -/
theorem zpow_smul_eq_ite_of_sq_smul_eq {G α : Type*} [Group G] [MulAction G α] (g : G)
    {a : α} (ha : g ^ 2 • a = a) (n : ℤ) : g ^ n • a = if Even n then a else g • a := by
  rw [← (isPeriodicPt_smul_iff.2 ha).zpow_emod_smul n, Nat.cast_ofNat]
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

/-- Every group element has a positive period at a point with finite orbit. -/
theorem period_pos_of_finite_orbit {G α : Type*} [Group G] [MulAction G α] {a : α}
    (ha : (orbit G a).Finite) (g : G) : 0 < period g a := by
  rw [period_eq_minimalPeriod]
  exact Function.minimalPeriod_pos_of_mem_periodicPts
    ((mapsTo_smul_orbit g a).mem_periodicPts ha (MulAction.injective g).injOn (mem_orbit_self a))

end MulAction

/-- The iterates of the automorphism by which `g` acts are given by the powers of `g`. -/
@[simp]
theorem MulDistribMulAction.iterate_toMulEquiv_apply {G X : Type*} [Group G] [Monoid X]
    [MulDistribMulAction G X] (g : G) (n : ℕ) (x : X) :
    (toMulEquiv X g)^[n] x = g ^ n • x := by
  rw [← smul_iterate_apply, funext (toMulEquiv_apply X g)]

/-- A point has period `n` under the automorphism by which `g` acts exactly when `g ^ n` fixes
it. -/
theorem MulDistribMulAction.isPeriodicPt_toMulEquiv_iff {G X : Type*} [Group G] [Monoid X]
    [MulDistribMulAction G X] {g : G} {n : ℕ} {x : X} :
    Function.IsPeriodicPt (toMulEquiv X g) n x ↔ g ^ n • x = x := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_toMulEquiv_apply]

/-- **Finite orbits on a finitely generated group.** If `G` acts by automorphisms on a finitely
generated group `X` and the orbits of the elements of `X` are finite, then every element of `G` has
a power, with nonzero exponent, which acts trivially on `X`. -/
theorem MulDistribMulAction.exists_forall_pow_smul_eq {G X : Type*} [Group G] [Group X]
    [Group.FG X] [MulDistribMulAction G X] (h : ∀ x : X, (MulAction.orbit G x).Finite) (g : G) :
    ∃ n ≠ 0, ∀ x : X, g ^ n • x = x := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp ‹Group.FG X›
  obtain ⟨n, hn, hdvd⟩ : ∃ n ≠ 0, ∀ x ∈ S, MulAction.period g x ∣ n :=
    ⟨∏ x ∈ hfin.toFinset, MulAction.period g x, Finset.prod_ne_zero_iff.mpr fun x _ ↦
      (MulAction.period_pos_of_finite_orbit (h x) g).ne', fun x hx ↦
      Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hx)⟩
  have key : toMonoidHom X (g ^ n) = MonoidHom.id X :=
    MonoidHom.eq_of_eqOn_dense hS fun x hx ↦ by
      rw [toMonoidHom_apply, MonoidHom.id_apply,
        MulAction.pow_smul_eq_iff_period_dvd.mpr (hdvd x hx)]
  exact ⟨n, hn, fun x ↦ by rw [← toMonoidHom_apply, key, MonoidHom.id_apply]⟩
