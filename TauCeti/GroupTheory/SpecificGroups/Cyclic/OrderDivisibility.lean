/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# A power of a prime dividing the order of a non-power

In a finite cyclic group of order divisible by `ℓ ^ N`, with `ℓ` prime, an element that is not an
`ℓ ^ (N - k + 1)`-th power has order divisible by `ℓ ^ k`. This is an elementary criterion for the
order of a residue modulo a prime to be divisible by a given number.

## Main results

* `IsCyclic.pow_dvd_orderOf_of_forall_pow_ne`: the criterion in a finite cyclic group.
* `ZMod.pow_dvd_orderOf_of_forall_pow_ne`: the criterion for a residue modulo a prime.
-/

public section

/-- In a finite cyclic group of order divisible by `ℓ ^ N`, with `ℓ` prime, an element that is not
an `ℓ ^ (N - k + 1)`-th power has order divisible by `ℓ ^ k`. -/
theorem IsCyclic.pow_dvd_orderOf_of_forall_pow_ne {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {ℓ N k : ℕ} (hℓ : ℓ.Prime) (hN : ℓ ^ N ∣ Nat.card G) (hk : k ≤ N) {x : G}
    (hx : ∀ y : G, y ^ ℓ ^ (N - k + 1) ≠ x) : ℓ ^ k ∣ orderOf x := by
  let _ : CommGroup G := IsCyclic.commGroup
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp
  by_contra h
  have hs : ℓ ^ (N - k + 1) ∣ Nat.card G := (pow_dvd_pow ℓ (by omega)).trans hN
  obtain ⟨j, m, hm, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos x).ne' ℓ hℓ.ne_one
  have hj : j < k := lt_of_not_ge fun hkj ↦ h (ho ▸ (pow_dvd_pow ℓ hkj).mul_right m)
  have hmul : orderOf x * ℓ ^ (N - k + 1) ∣ Nat.card G := by
    rw [ho, mul_right_comm, ← pow_add]
    exact ((hℓ.coprime_iff_not_dvd.mpr hm).pow_left _).mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow ℓ (by omega)).trans hN)
      ((Dvd.intro_left _ ho.symm).trans (orderOf_dvd_natCard x))
  have hmem : x ∈ (powMonoidHom (ℓ ^ (N - k + 1)) : G →* G).range := by
    rw [IsCyclic.mem_range_powMonoidHom_iff, Nat.gcd_eq_right hs, ← orderOf_dvd_iff_pow_eq_one,
      Nat.dvd_div_iff_mul_dvd hs, mul_comm]
    exact hmul
  obtain ⟨y, hy⟩ := hmem
  exact hx y hy

/-- Let `q` be a prime with `ℓ ^ N ∣ q - 1`, where `ℓ` is prime. A residue modulo `q` that is not
an `ℓ ^ (N - k + 1)`-th power has order divisible by `ℓ ^ k`. -/
theorem ZMod.pow_dvd_orderOf_of_forall_pow_ne {q ℓ N k : ℕ} [Fact q.Prime] (hℓ : ℓ.Prime)
    (hN : ℓ ^ N ∣ q - 1) (hk : k ≤ N) {a : ZMod q}
    (ha : ∀ b : ZMod q, b ^ ℓ ^ (N - k + 1) ≠ a) : ℓ ^ k ∣ orderOf a := by
  have h0 : a ≠ 0 := fun h ↦ ha 0 (by rw [h, zero_pow (pow_ne_zero _ hℓ.ne_zero)])
  have h := IsCyclic.pow_dvd_orderOf_of_forall_pow_ne (G := (ZMod q)ˣ) hℓ
    (by rwa [Nat.card_eq_fintype_card, ZMod.card_units]) hk (x := Units.mk0 a h0)
    fun y hy ↦ ha y (by simpa using congrArg Units.val hy)
  rwa [← orderOf_units, Units.val_mk0] at h
