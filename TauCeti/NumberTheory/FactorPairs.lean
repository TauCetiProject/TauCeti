/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Divisors
import TauCeti.Data.Nat.GCD

/-!
# Scaling factor pairs

In divisor sums with periodic weights, one often reads off the coefficients at indices
N n. Writing c k = N n and g = gcd(c,N) gives c = g x and k = (N/g) y with x y = n.
The restriction that x be prime to N/g makes this decomposition unique.
-/

public section

open Finset

namespace Nat

variable {M : Type*} [CommMonoid M]

/-- Remove prescribed factors from both coordinates of a factor pair in a product. -/
@[to_additive /-- Remove prescribed factors from both coordinates of a factor pair in a sum. -/]
theorem prod_divisorsAntidiagonal_filter_dvd {d e n : ℕ} (h : d * e ∣ n) (f : ℕ → ℕ → M) :
    (∏ p ∈ n.divisorsAntidiagonal with d ∣ p.1 ∧ e ∣ p.2, f p.1 p.2) =
      ∏ p ∈ (n / (d * e)).divisorsAntidiagonal, f (d * p.1) (e * p.2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := h
  have hde := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
  have hd := Nat.pos_of_mul_pos_right hde
  have he := Nat.pos_of_mul_pos_left hde
  rw [Nat.mul_div_cancel_left _ hde]
  refine (prod_nbij' (fun p ↦ (d * p.1, e * p.2)) (fun p ↦ (p.1 / d, p.2 / e))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun p hp ↦ ?_) fun _ _ ↦ rfl).symm
  · simp only [mem_filter, mem_divisorsAntidiagonal] at hp ⊢
    exact ⟨⟨by rw [mul_mul_mul_comm, hp.1], hn⟩, dvd_mul_right .., dvd_mul_right ..⟩
  · simp only [mem_filter, mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨hxy, -⟩, hx, hy⟩ := hp
    exact ⟨by rw [Nat.div_mul_div_comm hx hy, hxy, Nat.mul_div_cancel_left _ hde],
      right_ne_zero_of_mul hn⟩
  · simp [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ he]
  · obtain ⟨hx, hy⟩ := (mem_filter.mp hp).2
    simp [Nat.mul_div_cancel' hx, Nat.mul_div_cancel' hy]

/-- Group the factor pairs of N n by the gcd of the first factor with N. -/
@[to_additive sum_divisorsAntidiagonal_mul_eq_sum_divisors
  /-- Group the factor pairs of N n by the gcd of the first factor with N. -/]
theorem prod_divisorsAntidiagonal_mul_eq_prod_divisors (N n : ℕ) (f : ℕ → ℕ → M) :
    ∏ p ∈ (N * n).divisorsAntidiagonal, f p.1 p.2 =
      ∏ g ∈ N.divisors, ∏ p ∈ n.divisorsAntidiagonal with p.1.Coprime (N / g),
        f (g * p.1) (N / g * p.2) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  rw [← prod_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦ N.gcd p.1)
    (t := N.divisors) (fun p _ ↦ mem_divisors.mpr ⟨gcd_dvd_left _ _, hN⟩)]
  refine prod_congr rfl fun g hg ↦ ?_
  have hgN := dvd_of_mem_divisors hg
  have hg0 := pos_of_mem_divisors hg
  have hmul := Nat.mul_div_cancel' hgN
  have hs : {p ∈ (N * n).divisorsAntidiagonal | N.gcd p.1 = g} =
      {p ∈ (N * n).divisorsAntidiagonal | g ∣ p.1 ∧ N / g ∣ p.2}.filter
        (fun p ↦ N.gcd p.1 = g) := by
    ext p
    simp only [mem_filter]
    refine ⟨fun ⟨hp, he⟩ ↦ ⟨⟨hp, ?_⟩, he⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [← he, ← dvd_mul_left_iff_div_gcd_dvd hN, (mem_divisorsAntidiagonal.mp hp).1]
    exact ⟨gcd_dvd_right .., dvd_mul_right ..⟩
  have hdiv : g * (N / g) ∣ N * n := hmul.dvd.trans (dvd_mul_right ..)
  rw [hs, prod_filter, prod_divisorsAntidiagonal_filter_dvd hdiv
    (fun x y ↦ if N.gcd x = g then f x y else 1), hmul, Nat.mul_div_cancel_left _ (by omega),
    prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  have he : N.gcd (g * p.1) = g ↔ p.1.Coprime (N / g) := by
    conv_lhs => lhs; lhs; rw [← hmul]
    rw [Nat.gcd_mul_left, Nat.mul_eq_left hg0.ne', Nat.gcd_comm, Nat.Coprime]
  simp only [he]

end Nat
