/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder

/-!
# Asymptotics of Krikun's formula for triangulations of a polygon

Krikun's formula counts the rooted type I triangulations (loops and multiple edges allowed) of the
`p`-gon with a simple boundary and `n` inner vertices: for `p ≥ 1` and `(n, p) ≠ (0, 1)` their
number `a(n, p)` satisfies
`4 · n! · (2p + n - 1)‼ · a(n, p) = 4ⁿ · (2p + 3n - 5)‼ · p · C(2p, p)`.
This file studies the right-hand side divided by `4 · n! · (2p + n - 1)‼`,
`TauCeti.krikunNumber n p`, as a function of `n`. It proves

* `TauCeti.isEquivalent_krikunNumber`: `krikunNumber n p ∼ C(p) (12√3)ⁿ n^(-5/2)` as `n → ∞`,
  with Krikun's constant `C(p) = 3^(p-2) p (2p)! / (4 √(2π) (p!)²)` (`TauCeti.krikunConstant`);
* `TauCeti.tendsto_krikunNumber_ratio`: for every `k`, with `a = krikunNumber`,
  `(n - k) a(n - k, p) / (n a(n, p₀)) → (C_p / C_{p₀}) (12√3)^(-k)`, where
  `C_p = 2√3 · 3^p · p · C(2p, p)` are Budzinski's constants (`TauCeti.markovConstant`).

The quantity `12√3` is the exponential growth rate of the counts, and `1 / (12√3)` is the critical
weight per inner vertex of the Boltzmann triangulations of the polygon. The ratio limit is the
limit that turns the probabilities that a uniform triangulation of the `p₀`-gon with `n` inner
vertices contains a given finite piece into the weights `(C_p / C_{p₀}) (12√3)^(-k)` of the
corresponding infinite triangulation of the `p₀`-gon.

The proof writes the quotient of the two double factorials, which have equal parity, as
`2^(n-2) Γ(3n/2 + p - 3/2) / Γ(n/2 + p + 1/2)` (`TauCeti.krikunNumber_eq_Gamma`), and applies
Stirling's formula `Γ(x + a) ∼ √(2π) x^(x + a - 1/2) e^(-x)`
(`Real.isEquivalent_Gamma_add_atTop`) to the three Gamma factors.

## References

* M. Krikun, *Explicit enumeration of triangulations with multiple boundaries*, Electron. J.
  Combin. 14 (2007), R61, Theorem 1.
* T. Budzinski, *The hyperbolic Brownian plane*, Probab. Theory Related Fields 171 (2018),
  503–541, (4), (5) and (15), and the proof of Proposition 12.
* N. Curien and J.-F. Le Gall, *First-passage percolation and local modifications of distances in
  random triangulations*, Ann. Sci. Éc. Norm. Supér. (4) 52 (2019), 631–701, (6), (7), (12) and
  (13).
-/

public section

open Filter Asymptotics Real Topology
open scoped Nat

namespace TauCeti

/-- The right-hand side of **Krikun's formula**,
`4ⁿ (2p + 3n - 5)‼ p C(2p, p) / (4 n! (2p + n - 1)‼)`. For `p ≥ 1` and `(n, p) ≠ (0, 1)` it is the
number of rooted type I triangulations of the `p`-gon with a simple boundary and `n` inner
vertices (Krikun's theorem); it vanishes at `p = 0`, and at `(n, p) = (0, 1)` it is `1 / 2` while
that number is `0`. -/
noncomputable def krikunNumber (n p : ℕ) : ℝ :=
  4 ^ n * (2 * p + 3 * n - 5)‼ * p * (2 * p).choose p / (4 * n ! * (2 * p + n - 1)‼)

/-- Unfolding formula for `TauCeti.krikunNumber`. -/
theorem krikunNumber_def (n p : ℕ) :
    krikunNumber n p =
      4 ^ n * (2 * p + 3 * n - 5)‼ * p * (2 * p).choose p / (4 * n ! * (2 * p + n - 1)‼) :=
  (rfl)

/-- `TauCeti.krikunNumber n p` is the unique solution `x` of Krikun's formula with cleared
denominators, `4 n! (2p + n - 1)‼ x = 4ⁿ (2p + 3n - 5)‼ p C(2p, p)`. -/
theorem eq_krikunNumber_iff {n p : ℕ} {x : ℝ} :
    x = krikunNumber n p ↔
      4 * n ! * (2 * p + n - 1)‼ * x = 4 ^ n * (2 * p + 3 * n - 5)‼ * p * (2 * p).choose p := by
  have : (0 : ℝ) < (2 * p + n - 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [krikunNumber, eq_div_iff (by positivity), mul_comm x]

/-- Krikun's number vanishes at `p = 0`. -/
@[simp]
theorem krikunNumber_zero_right (n : ℕ) : krikunNumber n 0 = 0 := by
  simp [krikunNumber]

/-- Krikun's numbers are nonnegative. -/
theorem _root_.Nat.krikunNumber_nonneg (n p : ℕ) : 0 ≤ krikunNumber n p := by
  rw [krikunNumber]
  positivity

/-- **Krikun's constant** `C(p) = 3^(p-2) p (2p)! / (4 √(2π) (p!)²)`, the constant in the
asymptotic count `a(n, p) ∼ C(p) (12√3)ⁿ n^(-5/2)` of triangulations of the `p`-gon. -/
noncomputable def krikunConstant (p : ℕ) : ℝ :=
  (3 : ℝ) ^ p / 9 * p * (2 * p)! / (4 * √(2 * π) * (p ! : ℝ) ^ 2)

/-- Unfolding formula for `TauCeti.krikunConstant`. -/
theorem krikunConstant_def (p : ℕ) :
    krikunConstant p = (3 : ℝ) ^ p / 9 * p * (2 * p)! / (4 * √(2 * π) * (p ! : ℝ) ^ 2) :=
  (rfl)

/-- Krikun's constant vanishes at `p = 0`. -/
@[simp]
theorem krikunConstant_zero : krikunConstant 0 = 0 := by
  simp [krikunConstant]

/-- **Budzinski's constants** `C_p = 2√3 · 3^p · p · C(2p, p)` at the critical weight
`1 / (12√3)`. They are proportional to Krikun's constants
(`TauCeti.krikunConstant_eq_markovConstant_div`). In the infinite triangulation of the `p₀`-gon, a
finite triangulation with one hole of perimeter `p` and `m` vertices appears with probability
`(C_p / C_{p₀}) (12√3)^(-(m - p₀))`. -/
noncomputable def markovConstant (p : ℕ) : ℝ := 2 * √3 * 3 ^ p * p * (2 * p).choose p

/-- Unfolding formula for `TauCeti.markovConstant`. -/
theorem markovConstant_def (p : ℕ) :
    markovConstant p = 2 * √3 * 3 ^ p * p * (2 * p).choose p :=
  (rfl)

/-- Budzinski's constant vanishes at `p = 0`. -/
@[simp]
theorem markovConstant_zero : markovConstant 0 = 0 := by
  simp [markovConstant]

/-- Krikun's constant is Budzinski's constant divided by `72 √(6π)`. -/
theorem krikunConstant_eq_markovConstant_div (p : ℕ) :
    krikunConstant p = markovConstant p / (72 * √(6 * π)) := by
  rw [krikunConstant, markovConstant, Nat.cast_choose ℝ (by omega : p ≤ 2 * p),
    show 2 * p - p = p by omega, show (6 : ℝ) * π = 3 * (2 * π) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) (2 * π)]
  field_simp
  ring

/-- Krikun's constant is positive for `p ≥ 1`. -/
theorem krikunConstant_pos {p : ℕ} (hp : 0 < p) : 0 < krikunConstant p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  rw [krikunConstant]
  positivity

/-- Budzinski's constant is positive for `p ≥ 1`. -/
theorem markovConstant_pos {p : ℕ} (hp : 0 < p) : 0 < markovConstant p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  have : (0 : ℝ) < (2 * p).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  rw [markovConstant]
  positivity

/-- Krikun's number in Gamma form: for `n ≥ 2`, the two double factorials, of equal parity, give
`p C(2p, p) 8ⁿ Γ(3n/2 + p - 3/2) / (16 Γ(n/2 + p + 1/2) Γ(n + 1))`. -/
theorem krikunNumber_eq_Gamma (p : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    krikunNumber n p = p * (2 * p).choose p / 16 * 8 ^ n *
      Gamma (3 / 2 * n + (p - 3 / 2)) / (Gamma (1 / 2 * n + (p + 1 / 2)) * Gamma (n + 1)) := by
  have h := Real.doubleFactorial_add_two_mul_mul_Gamma (2 * p + n - 1) (n - 2)
  rw [show 2 * p + n - 1 + 2 * (n - 2) = 2 * p + 3 * n - 5 by omega] at h
  have e1 : ((2 * p + n - 1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 * n + (p + 1 / 2) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have e2 : ((2 * p + n - 1 : ℕ) : ℝ) / 2 + 1 + ((n - 2 : ℕ) : ℝ) = 3 / 2 * n + (p - 3 / 2) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e2, e1] at h
  have hd : (0 : ℝ) < (2 * p + n - 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
  have h8 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ (n - 2) * 4 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow, pow_add, pow_add]
    ring
  rw [krikunNumber, Gamma_nat_eq_factorial, h8, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((4 : ℝ) ^ n * p * (2 * p).choose p * n !) * h

/-- The product of the Stirling approximations of the three Gamma factors of
`TauCeti.krikunNumber_eq_Gamma` is exactly `C(p) (12√3)ⁿ n^(-5/2)`. -/
private theorem krikun_stirling_eq {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    p * (2 * p).choose p / 16 * 8 ^ n *
      (√(2 * π) * (3 / 2 * n : ℝ) ^ (3 / 2 * n + (p - 3 / 2) - 1 / 2 : ℝ) *
        exp (-(3 / 2 * n))) /
      ((√(2 * π) * (1 / 2 * n : ℝ) ^ (1 / 2 * n + (p + 1 / 2) - 1 / 2 : ℝ) *
        exp (-(1 / 2 * n))) * (√(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 - 1 / 2) * exp (-n))) =
      krikunConstant p * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  rw [krikunConstant, Nat.cast_choose ℝ (by omega : p ≤ 2 * p), show 2 * p - p = p by omega]
  -- both sides are positive: compare their logarithms, which are linear in `log 2`, `log 3`,
  -- `log π`, `log n`, `log p`, `log (2p)!` and `log p!`
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
  -- the numerals `4`, `8`, `9`, `12` and `16` are products of powers of `2` and `3`
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by rw [← Real.log_rpow three_pos]; norm_num
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [← h4, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_pow,
    Real.log_exp, Real.log_sqrt, Real.log_one, h4, h8, h9, h12, h16]
  push_cast
  ring

/-- **The asymptotic count of triangulations of a polygon** (Budzinski, (4)–(5)): Krikun's number
satisfies `krikunNumber n p ∼ C(p) (12√3)ⁿ n^(-5/2)` as `n → ∞`, with `C(p)` Krikun's constant.
For `p = 0` both sides vanish. -/
theorem isEquivalent_krikunNumber (p : ℕ) :
    (fun n : ℕ => krikunNumber n p) ~[atTop]
      fun n => krikunConstant p * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using IsEquivalent.refl
  have hlin (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  -- Stirling's formula for `Γ(3n/2 + p - 3/2)`, `Γ(n/2 + p + 1/2)` and `Γ(n + 1)`
  have h1 := (Real.isEquivalent_Gamma_add_atTop ((p : ℝ) - 3 / 2)).comp_tendsto
    (hlin (3 / 2) (by norm_num))
  have h2 := (Real.isEquivalent_Gamma_add_atTop ((p : ℝ) + 1 / 2)).comp_tendsto
    (hlin (1 / 2) (by norm_num))
  have h3 := (Real.isEquivalent_Gamma_add_atTop 1).comp_tendsto tendsto_natCast_atTop_atTop
  have h := ((IsEquivalent.refl (u := fun n : ℕ =>
    (p : ℝ) * (2 * p).choose p / 16 * 8 ^ n)).mul h1).div (h2.mul h3)
  refine (h.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    exact (krikunNumber_eq_Gamma p hn).symm
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    exact krikun_stirling_eq hp hn

/-- The asymptotic quotient of shifted Krikun numbers: for `n > k`,
`(n - k) C(p) X^(n-k) (n - k)^(-5/2) / (n C(p₀) Xⁿ n^(-5/2))` with `X = 12√3` is
`C(p) / C(p₀) · X^(-k) · ((n - k) / n)^(-3/2)`. -/
private theorem krikun_ratio_eq {p₀ p k n : ℕ} (hp₀ : 0 < p₀) (hn : k < n) :
    krikunConstant p / krikunConstant p₀ * (12 * √3)⁻¹ ^ k *
        (((n - k : ℕ) : ℝ) / n) ^ (-(3 / 2 : ℝ)) =
      ((n - k : ℕ) : ℝ) *
          (krikunConstant p * (12 * √3) ^ (n - k) * ((n - k : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) /
        ((n : ℝ) * (krikunConstant p₀ * (12 * √3) ^ n * (n : ℝ) ^ (-(5 / 2 : ℝ)))) := by
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hC := krikunConstant_pos hp₀
  have hrpow (x : ℝ) (hx : 0 < x) : x * x ^ (-(5 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 / 2 : ℝ)) = 1 + -(5 / 2) by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [Real.div_rpow hnk.le hn0.le, ← hrpow _ hnk, ← hrpow _ hn0, inv_pow,
    show (12 * √3 : ℝ) ^ n = (12 * √3) ^ (n - k) * (12 * √3) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hn.le]]
  field_simp

/-- **The count-ratio limit** (Budzinski, proof of Proposition 12; Curien–Le Gall, (12)–(13)): for
every `p₀`, `p` and `k`, `(n - k) a(n - k, p) / (n a(n, p₀)) → (C_p / C_{p₀}) (12√3)^(-k)` as
`n → ∞`, where `a = krikunNumber` and `C_p = markovConstant p`. For `p₀ = 0` both sides are
`0`. -/
theorem tendsto_krikunNumber_ratio (p₀ p k : ℕ) :
    Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) * krikunNumber (n - k) p /
        ((n : ℝ) * krikunNumber n p₀)) atTop
      (𝓝 (markovConstant p / markovConstant p₀ * (12 * √3)⁻¹ ^ k)) := by
  rcases Nat.eq_zero_or_pos p₀ with rfl | hp₀
  · simp
  have h := ((IsEquivalent.refl (u := fun n : ℕ => ((n - k : ℕ) : ℝ))).mul
    ((isEquivalent_krikunNumber p).comp_tendsto (tendsto_sub_atTop_nat k))).div
    ((IsEquivalent.refl (u := fun n : ℕ => (n : ℝ))).mul (isEquivalent_krikunNumber p₀))
  -- the asymptotic quotient tends to `C(p) / C(p₀) · (12√3)^(-k)`, since `(n - k) / n → 1`
  have hq : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
    rw [Nat.cast_sub hn.le]
    field_simp
  have hlim : Tendsto (fun n : ℕ => krikunConstant p / krikunConstant p₀ * (12 * √3)⁻¹ ^ k *
      (((n - k : ℕ) : ℝ) / n) ^ (-(3 / 2 : ℝ))) atTop
      (𝓝 (krikunConstant p / krikunConstant p₀ * (12 * √3)⁻¹ ^ k)) := by
    simpa using tendsto_const_nhds.mul (hq.rpow_const (Or.inl one_ne_zero))
  have hval : krikunConstant p / krikunConstant p₀ = markovConstant p / markovConstant p₀ := by
    rw [krikunConstant_eq_markovConstant_div, krikunConstant_eq_markovConstant_div]
    exact div_div_div_cancel_right₀ (by positivity) _ _
  rw [← hval]
  refine (h.symm.tendsto_nhds (hlim.congr' ?_)).congr fun n => ?_
  · filter_upwards [eventually_gt_atTop k] with n hn
    exact krikun_ratio_eq hp₀ hn
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]

end TauCeti
