/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.ZMod.Units
import TauCeti.Data.Nat.Totient
import TauCeti.Data.ZMod.FinEquiv

/-!
# Unit-invariant functions on initial segments of `ZMod n`

A function `G` on `ZMod n` that is invariant under multiplication by units depends only on the gcd
with `n` (`ZMod.apply_natCast_eq_apply_gcd`). If `G` is also nonnegative, then its average over
`1 ≤ a ≤ m` is at most `n / φ(n)` times its average over all residues, for every `m`
(`ZMod.totient_mul_sum_Icc_le`).

The main example is `G a = ‖𝓕 χ a‖ ^ 2` for a Dirichlet character `χ` modulo `n`: together with
Parseval's identity, the inequality bounds the mean square of its Fourier coefficients over short
initial segments, also when `χ` is imprimitive and the coefficients have different sizes.
-/

public section

namespace ZMod

/-- A function on `ZMod n` that is invariant under multiplication by units takes the same value at
a natural number `a` and at `gcd(n, a)`. -/
theorem apply_natCast_eq_apply_gcd {n : ℕ} {α : Type*} {G : ZMod n → α}
    (hG : ∀ (u : (ZMod n)ˣ) (a : ZMod n), G (u * a) = G a) (a : ℕ) :
    G a = G (n.gcd a : ℕ) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hu⟩ := eq_unit_mul_divisor (a : ZMod n)
  have hgcd : n.gcd a = d := by
    -- `a` and `d` have the same divisors among the divisors of `n`
    have key {e : ℕ} (he : e ∣ n) : e ∣ a ↔ e ∣ d := by
      have h := congrArg (castHom he (ZMod e)) hu
      rw [map_mul, map_natCast, map_natCast] at h
      rw [← natCast_eq_zero_iff, ← natCast_eq_zero_iff, h]
      exact (u.isUnit.map (castHom he (ZMod e))).mul_right_eq_zero
    exact Nat.dvd_antisymm
      ((key (Nat.gcd_dvd_left n a)).mp (Nat.gcd_dvd_right n a))
      (Nat.dvd_gcd hd ((key hd).mpr dvd_rfl))
  rw [hgcd, hu, hG]

/-- For a nonnegative function `G` on `ZMod n` that is invariant under multiplication by units,
`φ(n) ∑_{a=1}^m G a ≤ m ∑_{a mod n} G a` for every `m`: on initial segments the average of `G`
exceeds its average over all residues by at most the factor `n / φ(n)`. -/
theorem totient_mul_sum_Icc_le {n : ℕ} [NeZero n] {R : Type*} [CommSemiring R]
    [PartialOrder R] [IsOrderedRing R] {G : ZMod n → R} (hG₀ : ∀ a, 0 ≤ G a)
    (hG : ∀ (u : (ZMod n)ˣ) (a : ZMod n), G (u * a) = G a) (m : ℕ) :
    n.totient * ∑ a ∈ Finset.Icc 1 m, G a ≤ m * ∑ a, G a := by
  have hmaps (s : Finset ℕ) : ∀ a ∈ s, n.gcd a ∈ n.divisors := fun a _ ↦
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n a, NeZero.ne n⟩
  -- Both sums split according to the gcd `d` with `n`, on which `G` depends.
  have hsplit (s : Finset ℕ) :
      ∑ a ∈ s, G a = ∑ d ∈ n.divisors, ({a ∈ s | n.gcd a = d}.card : R) * G d := by
    rw [← Finset.sum_fiberwise_of_maps_to (hmaps s)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun a ha ↦ ?_
    rw [apply_natCast_eq_apply_gcd hG, (Finset.mem_filter.mp ha).2]
  have htotal : ∑ a, G a = ∑ a ∈ Finset.range n, G a := by
    rw [← sum_val_eq_sum_range (fun a ↦ G a)]
    simp only [natCast_zmod_val]
  rw [htotal, hsplit, hsplit, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  rw [← mul_assoc, ← mul_assoc, ← Nat.totient_div_of_dvd hdn]
  refine mul_le_mul_of_nonneg_right ?_ (hG₀ d)
  -- At most `m / d` multiples of `d` lie in `[1, m]`, and `φ(n) ≤ d φ(n / d)`.
  have hcard : {a ∈ Finset.Icc 1 m | n.gcd a = d}.card ≤ m / d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine Finset.card_le_card fun a ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at ha ⊢
    exact ⟨⟨ha.1.1, ha.1.2⟩, ha.2 ▸ Nat.gcd_dvd_right n a⟩
  have htot : n.totient ≤ d * (n / d).totient := by
    rw [← Nat.card_filter_range_coprime_mul, Nat.mul_div_cancel' hdn, Nat.totient]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun a _ h ↦
      h.coprime_dvd_left (Nat.div_dvd_of_dvd hdn))
  have : n.totient * {a ∈ Finset.Icc 1 m | n.gcd a = d}.card ≤ m * (n / d).totient :=
    calc
      _ ≤ d * (n / d).totient * (m / d) := Nat.mul_le_mul htot hcard
      _ = d * (m / d) * (n / d).totient := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le m d)
  simpa only [Nat.cast_mul] using Nat.mono_cast (α := R) this

end ZMod
