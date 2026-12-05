/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Basic

/-!
# The p-adic norm of consecutive integers below p squared

In the Taylor coefficients of a second derivative, the denominator is a product of two
consecutive integers. Below `p²` at most one factor of `p` can be lost, since only one of
the two integers can be divisible by `p`.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [SeminormedRing K]
  [NormedAlgebra ℚ_[p] K]

/-- Every positive integer strictly below `p²` has norm at least `‖p‖` in a normed
`ℚ_p`-algebra. -/
theorem norm_natCast_prime_le_of_lt_sq {n : ℕ} (hn : 0 < n) (hlt : n < p ^ 2) :
    ‖(p : K)‖ ≤ ‖(n : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) n,
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hmp : m < p := by
      rwa [pow_two, Nat.mul_lt_mul_left hp.pos] at hlt
    rw [Nat.cast_mul, norm_mul,
      Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime hm hmp hp), mul_one]
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)

/-- A product of positive consecutive integers with larger factor strictly below `p²` has
norm at least `‖p‖`. -/
theorem norm_natCast_prime_le_norm_natCast_mul_succ_of_lt_sq {n : ℕ} (hn : 0 < n)
    (hlt : n + 1 < p ^ 2) : ‖(p : K)‖ ≤ ‖((n * (n + 1) : ℕ) : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) (n * (n + 1)),
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  rw [Nat.cast_mul, norm_mul]
  by_cases hd : p ∣ n
  · have hs : ¬ p ∣ n + 1 := fun hs ↦ hp.not_dvd_one ((Nat.dvd_add_right hd).mp hs)
    rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hs), mul_one]
    exact norm_natCast_prime_le_of_lt_sq (K := ℚ_[p]) hn (by omega)
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), one_mul]
    exact norm_natCast_prime_le_of_lt_sq (K := ℚ_[p]) n.succ_pos hlt

end TauCeti
