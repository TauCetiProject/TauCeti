/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# The Weber function at integer orders

At an integer order the Weber function `𝐄_ν` is the Struve function `𝐇_ν` up to sign and a
finite sum of powers (DLMF 11.10.22–11.10.24): for `n ∈ ℕ`,

`𝐄_n(z) = -𝐇_n(z) + π⁻¹ ∑_{k=0}^{m₁} Γ(k + 1/2) / Γ(n + 1/2 - k) (z/2)^{n-2k-1}` for every `z`,
and, for `z ≠ 0`,
`𝐄_{-n}(z) = -𝐇_{-n}(z) + (-1)^{n+1} π⁻¹ ∑_{k=0}^{m₂} Γ(n - k - 1/2) / Γ(k + 3/2) (z/2)^{-n+2k+1}`,

with `m₁ + 1 = ⌊(n + 1)/2⌋` and `m₂ + 1 = ⌊n/2⌋` terms, both sums being empty at `n = 0` and
the second at `n = 1`. The negative-order identity also holds at `z = 0` when `n` is even
or `n = 1`. In particular `𝐄₀ = -𝐇₀` and `𝐄₁ = 2/π - 𝐇₁` (DLMF 11.10.26). The
derivatives in the order at `ν = 0` are `∂𝐉_ν(z)/∂ν = (π/2) 𝐇₀(z)` and
`∂𝐄_ν(z)/∂ν = (π/2) J₀(z)` (DLMF 11.10.27–11.10.28).

## Main results

* `Complex.weberE_natCast`: DLMF 11.10.22, for every `n ∈ ℕ` and every complex `z`.
* `Complex.weberE_neg_natCast`: DLMF 11.10.23, for `z ≠ 0`, and also at `z = 0` when
  `n` is even or `n = 1`.
* `Complex.weberE_zero_left`, `Complex.weberE_one_left`: `𝐄₀ = -𝐇₀` and `𝐄₁ = 2/π - 𝐇₁`
  (DLMF 11.10.26).
* `Complex.hasDerivAt_angerJ_order_zero`: the derivative in the order at `ν = 0`
  (DLMF 11.10.27). The Weber derivative `Complex.hasDerivAt_weberE_order_zero`
  (DLMF 11.10.28) is in `TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series`.

## Implementation notes

The two series of `Complex.weberE_eq_regularizedHGFun` combine into the single series
`𝐄_ν(z) = ∑_j sin(π(ν - j)/2) (z/2)^j / (Γ(1 + (j + ν)/2) Γ(1 + (j - ν)/2))`. At an integer
order the terms with `j ≡ ν (mod 2)` vanish. For nonnegative orders, the terms with `j > ν`
are those of `-𝐇_ν`, and the terms with `j < ν` give the finite correction. At order `-n`,
the surviving Weber terms match the Struve tail `k ≥ n / 2`; the omitted Struve terms
`k < n / 2` give the correction. The Anger order derivative at zero follows by differentiating
`Complex.angerJ_neg`.

The statements follow `weberE_nat`, `weberE_neg_nat`, `weberE_zero_order`, `weberE_one_order`,
`angerJ_order_deriv_zero` and `weberE_order_deriv_zero` in
`DLMF/Struve/AngerWeber/LommelConnections.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), whose case-by-case series comparisons are adapted
here to the combined series. The even-order comparison and finite-sum bounds follow
`weberE_nat_even`, `weberM1`, and `weberM2` in the companion
`DLMF/Struve/AngerWeber/LommelSpecialValues.lean`.

## References

* NIST *Digital Library of Mathematical Functions*, §11.10, <https://dlmf.nist.gov/11.10>.
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  8.552.1–8.552.2.
-/

public section

noncomputable section

open Finset
open scoped Real

namespace Complex

/-- The terms `j < n` of the combined series of `𝐄_n(z)`, at a natural order `n`: those with
`n - j` even vanish, and those with `j = n - 1 - 2k` give
`π⁻¹ ∑_{k < ⌊(n+1)/2⌋} Γ(k + 1/2) / Γ(n + 1/2 - k) (z/2)^{n-2k-1}`. -/
private theorem sum_range_weberE_natCast (n : ℕ) (z : ℂ) :
    ∑ j ∈ range n, sin (π * (n - j) / 2) * (z / 2) ^ j /
      (Gamma (1 + (j + n) / 2) * Gamma (1 + (j - n) / 2)) = (π : ℂ)⁻¹ * ∑ k ∈ range ((n + 1) / 2),
      Gamma (k + 1 / 2) / Gamma (n + 1 / 2 - k) * (z / 2) ^ ((n : ℤ) - 2 * k - 1) := by
  set f : ℕ → ℂ := fun j => sin (π * (n - j) / 2) * (z / 2) ^ j /
    (Gamma (1 + (j + n) / 2) * Gamma (1 + (j - n) / 2))
  -- The terms with `j = n - 1 - 2k`.
  have hterm : ∀ k ∈ range ((n + 1) / 2), (π : ℂ)⁻¹ * (Gamma (k + 1 / 2) /
      Gamma (n + 1 / 2 - k) * (z / 2) ^ ((n : ℤ) - 2 * k - 1)) = f (n - 1 - 2 * k) := by
    intro k hk
    rw [mem_range] at hk
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 * k + 1 := ⟨n - 1 - 2 * k, by omega⟩
    have hreflection := Int.inv_Gamma_one_half_sub (k : ℤ)
    simp only [Int.cast_natCast, zpow_natCast] at hreflection
    -- Sine antiperiodicity needs `π/2 + kπ`; reflection needs the Gamma argument `1/2 - k`.
    have harg : π * (((i + 2 * k + 1 : ℕ) : ℂ) - i) / 2 = π / 2 + k * π := by push_cast; ring
    dsimp only [f]
    rw [show i + 2 * k + 1 - 1 - 2 * k = i by omega, harg,
      sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
      show 1 + ((i : ℂ) + ((i + 2 * k + 1 : ℕ) : ℂ)) / 2 = ((i + 2 * k + 1 : ℕ) : ℂ) + 1 / 2 - k
        by push_cast; ring,
      show 1 + ((i : ℂ) - ((i + 2 * k + 1 : ℕ) : ℂ)) / 2 = 1 / 2 - k by push_cast; ring,
      show ((i + 2 * k + 1 : ℕ) : ℤ) - 2 * k - 1 = i by push_cast; ring, zpow_natCast,
      div_eq_mul_inv _ (_ * _), mul_inv, hreflection, add_comm (k : ℂ)]
    have hk2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -(π : ℂ)⁻¹ * Gamma (1 / 2 + k) *
      (Gamma (((i + 2 * k + 1 : ℕ) : ℂ) + 1 / 2 - k))⁻¹ * (z / 2) ^ i * hk2
  -- The other terms vanish, since then `n - j` is even.
  rw [mul_sum]
  symm
  refine sum_of_injOn (fun k => n - 1 - 2 * k) (fun a ha b hb hab => ?_)
    (fun k hk => ?_) (fun j hj hj' => ?_) hterm
  · dsimp only at hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    omega
  · simp only [coe_range, Set.mem_Iio] at hk ⊢
    omega
  · rw [mem_range] at hj
    obtain ⟨k, hk⟩ : ∃ k, n = j + 2 * k := by
      refine (Nat.even_or_odd (n - j)).elim (fun ⟨k, hk⟩ => ⟨k, by omega⟩) fun ⟨k, hk⟩ => ?_
      exact absurd ⟨k, by simp only [coe_range, Set.mem_Iio]; omega, by dsimp only; omega⟩ hj'
    have harg : π * ((n : ℂ) - j) / 2 = k * π := by rw [hk]; push_cast; ring
    rw [harg, sin_nat_mul_pi, zero_mul, zero_div]

/-- The Weber function at a natural order (DLMF 11.10.22, 11.10.24): for every `n ∈ ℕ` and every
complex `z`,
`𝐄_n(z) = -𝐇_n(z) + π⁻¹ ∑_{k < ⌊(n+1)/2⌋} Γ(k + 1/2) / Γ(n + 1/2 - k) (z/2)^{n-2k-1}`.
All exponents `n - 2k - 1` are nonnegative, and the sum is empty for `n = 0`. -/
theorem weberE_natCast (z : ℂ) (n : ℕ) :
    weberE n z = -struveH n z + (π : ℂ)⁻¹ * ∑ k ∈ range ((n + 1) / 2),
      Gamma (k + 1 / 2) / Gamma (n + 1 / 2 - k) * (z / 2) ^ ((n : ℤ) - 2 * k - 1) := by
  set f : ℕ → ℂ := fun j => sin (π * (n - j) / 2) * (z / 2) ^ j /
    (Gamma (1 + (j + n) / 2) * Gamma (1 + (j - n) / 2))
  -- The terms `j ≥ n` sum to `-𝐇_n(z)`: those with `j - n` even vanish.
  have htail : HasSum (fun i => f (i + n)) (-struveH n z) := by
    have hF := (hasSum_regularizedHGFun_one_pair (3 / 2) ((n : ℂ) + 3 / 2) z).mul_left
      (-(z / 2) ^ (n + 1))
    rw [show -(z / 2) ^ (n + 1) * regularizedHGFun {1} {3 / 2, (n : ℂ) + 3 / 2} (-z ^ 2 / 4) =
      -struveH n z by rw [struveH_def, show (n : ℂ) + 1 = (n + 1 : ℕ) by push_cast; ring,
        cpow_natCast, show -(z / 2) ^ 2 = -z ^ 2 / 4 by ring]; ring] at hF
    refine (Function.Injective.hasSum_iff (g := fun i : ℕ => 2 * i + 1)
      (by intro i j hij; dsimp only at hij; omega) (fun i hi => ?_)).mp (hF.congr_fun fun k => ?_)
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
      · dsimp only [f]
        have harg : π * ((n : ℂ) - ((2 * k + n : ℕ) : ℂ)) / 2 = ((-k : ℤ) : ℂ) * π := by
          push_cast
          ring
        rw [harg, sin_int_mul_pi, zero_mul, zero_div]
      · exact (hi ⟨k, rfl⟩).elim
    · dsimp only [Function.comp_def, f]
      -- The sine shift yields the sign; the Gamma arguments and power match `hF`.
      have harg : π * ((n : ℂ) - ((2 * k + 1 + n : ℕ) : ℂ)) / 2 = -(π / 2 + k * π) := by
        push_cast
        ring
      rw [harg, sin_neg, sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
        show 1 + (((2 * k + 1 + n : ℕ) : ℂ) + n) / 2 = k + (n + 3 / 2) by push_cast; ring,
        show 1 + (((2 * k + 1 + n : ℕ) : ℂ) - n) / 2 = k + 3 / 2 by push_cast; ring,
        show 2 * k + 1 + n = (n + 1) + 2 * k by ring, pow_add]
      ring
  have hsum := htail.unique ((hasSum_nat_add_iff' n).2 (hasSum_weberE n z))
  linear_combination -hsum + sum_range_weberE_natCast n z

/-- The Weber function at a negative integer order (DLMF 11.10.23–11.10.24): for every `n ∈ ℕ`
and every complex `z ≠ 0`,
`𝐄_{-n}(z) = -𝐇_{-n}(z) + (-1)^{n+1} π⁻¹ ∑_{k < ⌊n/2⌋} Γ(n - k - 1/2) / Γ(k + 3/2) (z/2)^{-n+2k+1}`.
All exponents `-n + 2k + 1` are negative, and the sum is empty for `n ≤ 1`. The hypothesis
`z ≠ 0` cannot be dropped: at `n = 3` and `z = 0` the right side is `0`, by the conventions
`0 ^ s = 0` for `s ≠ 0`, while `𝐄_{-3}(0) = -2/(3π)`. -/
private theorem weberE_neg_natCast_of_ne_zero (z : ℂ) (n : ℕ) (hz : z ≠ 0) :
    weberE (-n) z = -struveH (-n) z + (-1) ^ (n + 1) / π * ∑ k ∈ range (n / 2),
      Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n : ℤ) + 2 * k + 1) := by
  set f : ℕ → ℂ := fun j => sin (π * (-n - j) / 2) * (z / 2) ^ j /
    (Gamma (1 + (j + -n) / 2) * Gamma (1 + (j - -n) / 2))
  set h : ℕ → ℂ := fun k => (-1) ^ k * (z / 2) ^ (2 * k + -(n : ℂ) + 1) /
    (Gamma (k + 3 / 2) * Gamma (k + -n + 3 / 2))
  -- The terms with `j + n` even vanish. The others match the Struve tail `k ≥ n / 2`;
  -- the omitted terms `k < n / 2` supply the finite correction.
  have hzero (j k : ℕ) (hjk : j + n = 2 * k) : f j = 0 := by
    have hj : (j : ℂ) = 2 * k - n := by rw [eq_sub_iff_add_eq]; exact_mod_cast hjk
    dsimp only [f]
    have harg : π * (-(n : ℂ) - (2 * k - n)) / 2 = ((-k : ℤ) : ℂ) * π := by push_cast; ring
    rw [hj, harg, sin_int_mul_pi, zero_mul, zero_div]
  have hodd (j k : ℕ) (hjk : j + n = 2 * k + 1) : f j = -h k := by
    have hj : (j : ℂ) = 2 * k + 1 - n := by rw [eq_sub_iff_add_eq]; exact_mod_cast hjk
    have harg : π * (-(n : ℂ) - (2 * k + 1 - n)) / 2 = -(π / 2 + k * π) := by ring
    -- Convert the nonnegative exponent to a natural power and match the Struve Gamma factors.
    dsimp only [f, h]
    rw [show 2 * (k : ℂ) + -n + 1 = (j : ℕ) by rw [hj]; ring, cpow_natCast, hj, harg, sin_neg,
      sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
      show 1 + (2 * (k : ℂ) + 1 - n + -n) / 2 = k + -n + 3 / 2 by ring,
      show 1 + (2 * (k : ℂ) + 1 - n - -n) / 2 = k + 3 / 2 by ring]
    ring
  have hH := (hasSum_nat_add_iff' (n / 2)).2 (hasSum_struveH (-n) hz)
  have hf : HasSum f (-(struveH (-n) z - ∑ k ∈ range (n / 2), h k)) := by
    refine (Function.Injective.hasSum_iff (g := fun i : ℕ => 2 * i + (1 - n % 2))
      (by intro i j hij; dsimp only at hij; omega) (fun j hj => ?_)).mp
      (hH.neg.congr_fun fun i => ?_)
    · obtain ⟨k, hk⟩ : ∃ k, j + n = 2 * k := by
        refine (Nat.even_or_odd (j + n)).elim (fun ⟨k, hk⟩ => ⟨k, by omega⟩) fun ⟨k, hk⟩ => ?_
        exact (hj ⟨j / 2, by dsimp only; omega⟩).elim
      exact hzero j k hk
    · exact hodd (2 * i + (1 - n % 2)) (i + n / 2) (by omega)
  -- The removed terms `k < n/2`, with `Γ(k - n + 3/2)⁻¹ = (-1)^{n-k-1} Γ(n - k - 1/2) / π`.
  have hterm : ∀ k ∈ range (n / 2), h k = (-1) ^ (n + 1) / π *
      (Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n : ℤ) + 2 * k + 1)) := by
    intro k hk
    obtain ⟨i, rfl⟩ : ∃ i, n = i + k + 1 := ⟨n - k - 1, by simp only [mem_range] at hk; omega⟩
    have hreflection := Int.inv_Gamma_one_half_sub (i : ℤ)
    simp only [Int.cast_natCast, zpow_natCast] at hreflection
    -- `cpow_intCast` needs an integer exponent; reflection needs the argument `1/2 - i`.
    dsimp only [h]
    rw [show 2 * (k : ℂ) + -((i + k + 1 : ℕ) : ℂ) + 1 =
        ((-((i + k + 1 : ℕ) : ℤ) + 2 * k + 1 : ℤ) : ℂ) by push_cast; ring, cpow_intCast,
      show (k : ℂ) + -((i + k + 1 : ℕ) : ℂ) + 3 / 2 = 1 / 2 - i by push_cast; ring,
      show ((i + k + 1 : ℕ) : ℂ) - k - 1 / 2 = 1 / 2 + i by push_cast; ring,
      div_eq_mul_inv _ (_ * _), mul_inv, hreflection,
      show i + k + 1 + 1 = i + k + 2 * 1 by ring, pow_add, pow_add, pow_mul]
    ring
  rw [mul_sum, ← sum_congr rfl hterm]
  linear_combination (hasSum_weberE (-n) z).unique hf

/-- The Weber function at a negative integer order (DLMF 11.10.23–11.10.24), including
its valid values at the origin: `z ≠ 0 ∨ Even n ∨ n = 1`.
The correction is a sum of negative powers, empty for `n ≤ 1`. At odd `n ≥ 3` the formula
fails at zero: the right side is zero whereas `𝐄_{-n}(0) = -2/(nπ)`. -/
theorem weberE_neg_natCast (z : ℂ) (n : ℕ) (hz : z ≠ 0 ∨ Even n ∨ n = 1) :
    weberE (-n) z = -struveH (-n) z + (-1) ^ (n + 1) / π * ∑ k ∈ range (n / 2),
      Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n : ℤ) + 2 * k + 1) := by
  by_cases h : z = 0
  · subst z
    rcases hz with hz | hn | rfl
    · exact (hz rfl).elim
    · have hsum : ∑ k ∈ range (n / 2), Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) *
          ((0 : ℂ) / 2) ^ (-(n : ℤ) + 2 * k + 1) = 0 := by
        apply sum_eq_zero
        intro k hk
        have hexp : -(n : ℤ) + 2 * k + 1 ≠ 0 := by simp only [mem_range] at hk; omega
        simp [zero_zpow _ hexp]
      have hn1 : -(n : ℂ) + 1 ≠ 0 := by
        obtain ⟨m, hm⟩ := hn
        have : n ≠ 1 := by omega
        exact fun h => this (by exact_mod_cast (by linear_combination -h : (n : ℂ) = 1))
      rw [hsum, mul_zero, add_zero, struveH_zero_right hn1, neg_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa only [Nat.cast_zero, neg_zero] using weberE_zero_zero
      · obtain ⟨m, hm⟩ := hn
        have hcos : cos ((π : ℂ) * n) = 1 := by
          rw [hm, Nat.cast_add, show (π : ℂ) * (m + m) = m * (2 * π) by ring,
            cos_nat_mul_two_pi]
        rw [weberE_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn0)), mul_neg, cos_neg,
          hcos, sub_self, zero_div]
    · have hH : struveH (-1) 0 = 2 / π := by
        have h := Int.inv_Gamma_one_half_sub 0
        simp only [Int.cast_zero, sub_zero, add_zero, zpow_zero, one_mul] at h
        simp only [struveH_def, neg_add_cancel, cpow_zero, zero_div, zero_pow two_ne_zero,
          neg_zero, regularizedHGFun_zero, Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
          Nat.cast_zero, add_zero, one_mul]
        -- Normalize the Gamma arguments for recurrence at `1/2`.
        rw [show (-1 : ℂ) + 3 / 2 = 1 / 2 by ring, show (3 / 2 : ℂ) = 1 / 2 + 1 by ring,
          Gamma_add_one _ (by norm_num), mul_inv]
        have hΓ : Gamma (1 / 2) ≠ 0 := by rw [Gamma_one_half_eq]; simp [Real.pi_ne_zero]
        field_simp at h ⊢
        linear_combination h
      rw [Nat.cast_one, weberE_zero (by norm_num : (-1 : ℂ) ≠ 0), hH]
      simp only [mul_neg, mul_one, cos_neg, cos_pi, sub_neg_eq_add, Nat.reduceDiv,
        range_zero, sum_empty, mul_zero, add_zero]
      ring
  · exact weberE_neg_natCast_of_ne_zero z n h

/-- The Weber function of order zero (DLMF 11.10.26): `𝐄₀(z) = -𝐇₀(z)` for every complex `z`. -/
@[simp]
theorem weberE_zero_left (z : ℂ) : weberE 0 z = -struveH 0 z := by
  simpa using weberE_natCast z 0

/-- The Weber function of order one (DLMF 11.10.26): `𝐄₁(z) = 2/π - 𝐇₁(z)` for every complex
`z`. -/
@[simp]
theorem weberE_one_left (z : ℂ) : weberE 1 z = 2 / π - struveH 1 z := by
  have h := weberE_natCast z 1
  -- The finite sum has the single term `k = 0`, `Γ(1/2) / Γ(3/2) = 2`.
  rw [show (1 + 1) / 2 = 1 by rfl, sum_range_one] at h
  simp only [Nat.cast_one, Nat.cast_zero, zero_add, sub_zero, mul_zero, sub_self, zpow_zero,
    mul_one] at h
  have hΓ : Gamma (1 / 2) ≠ 0 := by rw [Gamma_one_half_eq]; simp [Real.pi_ne_zero]
  rw [h, add_comm (1 : ℂ), Gamma_add_one _ (by norm_num)]
  field_simp
  ring

/-- The derivative of the Anger function in the order at `ν = 0` (DLMF 11.10.27):
`∂𝐉_ν(z)/∂ν = (π/2) 𝐇₀(z)` at `ν = 0`, for every complex `z`. -/
theorem hasDerivAt_angerJ_order_zero (z : ℂ) :
    HasDerivAt (fun ν => angerJ ν z) (π / 2 * struveH 0 z) 0 := by
  have hJ := hasDerivAt_angerJ_order z 0
  have hE := hasDerivAt_weberE_order z 0
  have hπ := (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hd := (hJ.comp_of_eq (h := fun ν : ℂ => -ν) (0 : ℂ)
    (hasDerivAt_id (0 : ℂ)).neg (neg_zero.symm)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ν => (angerJ_neg ν z).symm)
  have he := ((hπ.ccos.mul hJ).add (hπ.csin.mul hE)).unique hd
  simp only [id, mul_zero, cos_zero, sin_zero, neg_zero, zero_mul, one_mul, zero_add,
    add_zero, mul_one, weberE_zero_left] at he
  convert hJ using 1
  linear_combination -he / 2

end Complex
