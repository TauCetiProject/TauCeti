/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Factorial

/-!
# Norm bounds for Weyl normal-ordering coefficients

For the relation `∂x = x∂ + c` with central `c`, the normal ordering of `∂^m x^n`
has a term `x^(n - k) ∂^(m - k)` with coefficient `(m.choose k) (n.choose k) k! c^k`
for each `k ≤ min m n`. The binomial factors are integral, so growth is controlled by
the factorial and the scale `c`.

`TauCeti.norm_choose_mul_choose_mul_factorial_mul_pow_le` bounds these coefficients linearly in
`k` in a seminormed `ℚ_[p]`-algebra with `‖1‖ = 1` when `‖c‖^(p - 1) ≤ p`. It uses
`Padic.norm_factorial_le_rpow_log_add_one_sub_div` and `norm_mul_le_of_le`. The linear bound lets
exponential decay absorb the normal-ordering coefficients in products of overconvergent series.
-/

public section

namespace TauCeti

/-- In a seminormed `ℚ_[p]`-algebra with `‖1‖ = 1`, the Weyl normal-ordering coefficient
`(m.choose k) (n.choose k) k! c^k` has norm at most `p * (k + 1)` if `‖c‖^(p - 1) ≤ p`.
In particular this scale condition holds for `c = π⁻¹` in a normed field extension of `ℚ_[p]`
with `π^(p - 1) = -p`.
See Kedlaya, *Fourier transforms and p-adic 'Weil II'*, Proposition 4.1.3. -/
theorem norm_choose_mul_choose_mul_factorial_mul_pow_le {p : ℕ} [Fact p.Prime] {K : Type*}
    [SeminormedRing K] [NormOneClass K] [NormedAlgebra ℚ_[p] K]
    {c : K} (hc : ‖c‖ ^ (p - 1) ≤ (p : ℝ)) (m n k : ℕ) :
    ‖(m.choose k : K) * (n.choose k : K) * (k.factorial : K) * c ^ k‖ ≤
      (p : ℝ) * (k + 1) := by
  have hp : 1 < (p : ℝ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hscale : ‖c‖ ^ k ≤ (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by
    have hprime : p.Prime := Fact.out
    have hroot : ‖c‖ ≤ (p : ℝ) ^ (((p : ℝ) - 1)⁻¹) := by
      have h := Real.rpow_le_rpow (by positivity) hc
        (by positivity : 0 ≤ ((↑(p - 1) : ℝ)⁻¹))
      rw [Real.pow_rpow_inv_natCast (norm_nonneg c) (Nat.sub_ne_zero_of_lt hprime.one_lt)] at h
      simpa only [Nat.cast_sub hprime.one_le, Nat.cast_one] using h
    calc
      ‖c‖ ^ k ≤ ((p : ℝ) ^ (((p : ℝ) - 1)⁻¹)) ^ k := by gcongr
      _ = _ := by simp only [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, div_eq_inv_mul]
  have hfactorial :
      ‖(k.factorial : K)‖ ≤
        (p : ℝ) ^ ((Nat.log p k + 1 : ℝ) - (k : ℝ) / ((p : ℝ) - 1)) := by
    rw [norm_natCast_eq_norm_padic (p := p)]
    exact Padic.norm_factorial_le_rpow_log_add_one_sub_div k
  have hbinom : ‖(m.choose k : K) * (n.choose k : K)‖ ≤ 1 := by
    rw [← Nat.cast_mul, norm_natCast_eq_norm_padic (p := p)]
    exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
  calc
    _ ≤ ‖(k.factorial : K)‖ * ‖c‖ ^ k := by
      simpa only [one_mul] using
        norm_mul_le_of_le (norm_mul_le_of_le hbinom (le_refl ‖(k.factorial : K)‖))
          (norm_pow_le c k)
    _ ≤ (p : ℝ) ^ ((Nat.log p k + 1 : ℝ) - (k : ℝ) / ((p : ℝ) - 1)) *
        (p : ℝ) ^ ((k : ℝ) / ((p : ℝ) - 1)) := by gcongr
    _ = (p : ℝ) ^ (Nat.log p k + 1 : ℝ) := by
      rw [← Real.rpow_add hp0, sub_add_cancel]
    _ = (p : ℝ) ^ (Nat.log p k + 1 : ℕ) := by
      rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    _ = (p : ℝ) * (p : ℝ) ^ Nat.log p k := pow_succ' _ _
    _ ≤ _ := by
      gcongr
      exact_mod_cast Nat.pow_log_le_add_one p k

end TauCeti
