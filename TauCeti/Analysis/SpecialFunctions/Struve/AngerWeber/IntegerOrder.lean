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

`𝐄_n(z) = -𝐇_n(z) + π⁻¹ ∑_{k=0}^{m₁} Γ(k + 1/2) / Γ(n + 1/2 - k) (z/2)^{n-2k-1}`,
`𝐄_{-n}(z) = -𝐇_{-n}(z) + (-1)^{n+1} π⁻¹ ∑_{k=0}^{m₂} Γ(n - k - 1/2) / Γ(k + 3/2) (z/2)^{-n+2k+1}`,

with `m₁ + 1 = ⌊(n + 1)/2⌋` and `m₂ + 1 = ⌊n/2⌋` terms, both sums being empty at `n = 0` and
the second at `n = 1`. In particular `𝐄₀ = -𝐇₀` and `𝐄₁ = 2/π - 𝐇₁` (DLMF 11.10.26). The
derivatives in the order at `ν = 0` are `∂𝐉_ν(z)/∂ν = (π/2) 𝐇₀(z)` and
`∂𝐄_ν(z)/∂ν = (π/2) J₀(z)` (DLMF 11.10.27–11.10.28).

## Main results

* `Complex.weberE_natCast`: DLMF 11.10.22, for every `n ∈ ℕ` and every complex `z`.
* `Complex.weberE_neg_natCast`: DLMF 11.10.23, for every `n ∈ ℕ` and `z ≠ 0`.
* `Complex.weberE_zero_left`, `Complex.weberE_one_left`: `𝐄₀ = -𝐇₀` and `𝐄₁ = 2/π - 𝐇₁`
  (DLMF 11.10.26).
* `Complex.hasDerivAt_angerJ_order_zero`, `Complex.hasDerivAt_weberE_order_zero`: the derivatives
  in the order at `ν = 0` (DLMF 11.10.27–11.10.28).

## Implementation notes

The two series of `Complex.weberE_eq_regularizedHGFun` combine into the single series
`𝐄_ν(z) = ∑_j sin(π(ν - j)/2) (z/2)^j / (Γ(1 + (j + ν)/2) Γ(1 + (j - ν)/2))`. At an integer
order the terms with `j ≡ ν (mod 2)` vanish; the terms with `j > ν` are those of `-𝐇_ν`, and
the finitely many terms with `j < ν` give the finite sums. The order derivatives at `0` follow
from the evenness in `ν` of `sin(πν/2) 𝐉_ν - cos(πν/2) 𝐄_ν` and `cos(πν/2) 𝐉_ν + sin(πν/2) 𝐄_ν`,
which are the two series `S₂(ν, z)` and `S₁(ν, z)` of DLMF 11.10.10–11.10.11.

The statements follow `weberE_nat`, `weberE_neg_nat`, `weberE_zero_order`, `weberE_one_order`,
`angerJ_order_deriv_zero` and `weberE_order_deriv_zero` in
`DLMF/Struve/AngerWeber/LommelConnections.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), whose case-by-case series comparisons are adapted
here to the combined series.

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

/-- The combined power series of the Weber function: for all complex `ν` and `z`,
`𝐄_ν(z) = ∑_j sin(π(ν - j)/2) (z/2)^j / (Γ(1 + (j + ν)/2) Γ(1 + (j - ν)/2))`. -/
private theorem hasSum_weberE (ν z : ℂ) :
    HasSum (fun j : ℕ => sin (π * (ν - j) / 2) * (z / 2) ^ j /
      (Gamma (1 + (j + ν) / 2) * Gamma (1 + (j - ν) / 2))) (weberE ν z) := by
  rw [weberE_eq_regularizedHGFun, sub_eq_add_neg]
  refine HasSum.even_add_odd (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
    (sin (π * ν / 2))).congr_fun fun k => ?_) ((((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
      (z / 2)).mul_left (cos (π * ν / 2))).neg.congr_fun fun k => ?_)
  · -- `sin (π (ν - 2k)/2) = (-1)ᵏ sin (πν/2)`, and the Gamma arguments are `k + (1 ± ν/2)`.
    rw [show π * (ν - ((2 * k : ℕ) : ℂ)) / 2 = π * ν / 2 - k * π by push_cast; ring,
      sin_antiperiodic.sub_nat_mul_eq, show 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) by
        push_cast; ring, show 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) by push_cast; ring]
    ring
  · -- `sin (π (ν - 2k - 1)/2) = -(-1)ᵏ cos (πν/2)`, and the Gamma arguments are `k + (3/2 ± ν/2)`.
    rw [show π * (ν - ((2 * k + 1 : ℕ) : ℂ)) / 2 = π * ν / 2 - π / 2 - k * π by push_cast; ring,
      sin_antiperiodic.sub_nat_mul_eq, sin_sub_pi_div_two,
      show 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) by push_cast; ring,
      show 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) by push_cast; ring]
    ring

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
    dsimp only [f]
    rw [show i + 2 * k + 1 - 1 - 2 * k = i by omega,
      show π * (((i + 2 * k + 1 : ℕ) : ℂ) - i) / 2 = π / 2 + k * π by push_cast; ring,
      sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
      show 1 + ((i : ℂ) + ((i + 2 * k + 1 : ℕ) : ℂ)) / 2 = ((i + 2 * k + 1 : ℕ) : ℂ) + 1 / 2 - k
        by push_cast; ring,
      show 1 + ((i : ℂ) - ((i + 2 * k + 1 : ℕ) : ℂ)) / 2 = 1 / 2 - k by push_cast; ring,
      show ((i + 2 * k + 1 : ℕ) : ℤ) - 2 * k - 1 = i by push_cast; ring, zpow_natCast,
      div_eq_mul_inv _ (_ * _), mul_inv, inv_Gamma_one_half_sub_natCast, add_comm (k : ℂ)]
    have hk2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination -(π : ℂ)⁻¹ * Gamma (1 / 2 + k) *
      (Gamma (((i + 2 * k + 1 : ℕ) : ℂ) + 1 / 2 - k))⁻¹ * (z / 2) ^ i * hk2
  -- The other terms vanish, since then `n - j` is even.
  rw [mul_sum, sum_congr rfl hterm, ← sum_image (g := fun k => n - 1 - 2 * k) fun a ha b hb h =>
    by simp only [coe_range, Set.mem_Iio] at ha hb h; omega]
  refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    simp only [mem_range] at hk ⊢
    omega
  · rw [mem_range] at hj
    obtain ⟨k, hk⟩ : ∃ k, n = j + 2 * k := by
      refine (Nat.even_or_odd (n - j)).elim (fun ⟨k, hk⟩ => ⟨k, by omega⟩) fun ⟨k, hk⟩ => ?_
      exact absurd (mem_image.2 ⟨k, mem_range.2 (by omega), by omega⟩) hj'
    rw [show π * ((n : ℂ) - j) / 2 = k * π by rw [hk]; push_cast; ring,
      sin_nat_mul_pi, zero_mul, zero_div]

/-- The Weber function at a natural order (DLMF 11.10.22, 11.10.24): for every `n ∈ ℕ` and every
complex `z`,
`𝐄_n(z) = -𝐇_n(z) + π⁻¹ ∑_{k < ⌊(n+1)/2⌋} Γ(k + 1/2) / Γ(n + 1/2 - k) (z/2)^{n-2k-1}`.
All exponents `n - 2k - 1` are nonnegative, and the sum is empty for `n = 0`. -/
theorem weberE_natCast (n : ℕ) (z : ℂ) :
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
    rw [← zero_add (-struveH n z)]
    refine HasSum.even_add_odd (hasSum_zero.congr_fun fun k => ?_) (hF.congr_fun fun k => ?_)
    · dsimp only [f]
      rw [show π * ((n : ℂ) - ((2 * k + n : ℕ) : ℂ)) / 2 = ((-k : ℤ) : ℂ) * π by
        push_cast; ring, sin_int_mul_pi, zero_mul, zero_div]
    · dsimp only [f]
      rw [show π * ((n : ℂ) - ((2 * k + 1 + n : ℕ) : ℂ)) / 2 = -(π / 2 + k * π) by
        push_cast; ring, sin_neg, sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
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
theorem weberE_neg_natCast (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    weberE (-n) z = -struveH (-n) z + (-1) ^ (n + 1) / π * ∑ k ∈ range (n / 2),
      Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n : ℤ) + 2 * k + 1) := by
  set f : ℕ → ℂ := fun j => sin (π * (-n - j) / 2) * (z / 2) ^ j /
    (Gamma (1 + (j + -n) / 2) * Gamma (1 + (j - -n) / 2))
  set h : ℕ → ℂ := fun k => (-1) ^ k * (z / 2) ^ (2 * k + -(n : ℂ) + 1) /
    (Gamma (k + 3 / 2) * Gamma (k + -n + 3 / 2))
  -- The terms with `j + n` even vanish; those with `j + n = 2k + 1` are those of `-𝐇_{-n}(z)`.
  have hzero (j k : ℕ) (hjk : j + n = 2 * k) : f j = 0 := by
    have hj : (j : ℂ) = 2 * k - n := by rw [eq_sub_iff_add_eq]; exact_mod_cast hjk
    dsimp only [f]
    rw [hj, show π * (-(n : ℂ) - (2 * k - n)) / 2 = ((-k : ℤ) : ℂ) * π by
      push_cast; ring, sin_int_mul_pi, zero_mul, zero_div]
  have hodd (j k : ℕ) (hjk : j + n = 2 * k + 1) : f j = -h k := by
    have hj : (j : ℂ) = 2 * k + 1 - n := by rw [eq_sub_iff_add_eq]; exact_mod_cast hjk
    dsimp only [f, h]
    rw [show 2 * (k : ℂ) + -n + 1 = (j : ℕ) by rw [hj]; ring, cpow_natCast, hj,
      show π * (-(n : ℂ) - (2 * k + 1 - n)) / 2 = -(π / 2 + k * π) by ring, sin_neg,
      sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one,
      show 1 + (2 * (k : ℂ) + 1 - n + -n) / 2 = k + -n + 3 / 2 by ring,
      show 1 + (2 * (k : ℂ) + 1 - n - -n) / 2 = k + 3 / 2 by ring]
    ring
  have hH := (hasSum_nat_add_iff' (n / 2)).2 (hasSum_struveH (-n) hz)
  have hf : HasSum f (-(struveH (-n) z - ∑ k ∈ range (n / 2), h k)) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m / 2 = m by omega] at hH ⊢
      rw [← zero_add (-_)]
      exact HasSum.even_add_odd (hasSum_zero.congr_fun fun i => hzero _ (i + m) (by ring))
        (hH.neg.congr_fun fun i => hodd _ (i + m) (by ring))
    · rw [show (2 * m + 1) / 2 = m by omega] at hH ⊢
      rw [← add_zero (-_)]
      exact HasSum.even_add_odd (hH.neg.congr_fun fun i => hodd _ (i + m) (by ring))
        (hasSum_zero.congr_fun fun i => hzero _ (i + m + 1) (by ring))
  -- The removed terms `k < n/2`, with `Γ(k - n + 3/2)⁻¹ = (-1)^{n-k-1} Γ(n - k - 1/2) / π`.
  have hterm : ∀ k ∈ range (n / 2), h k = (-1) ^ (n + 1) / π *
      (Gamma (n - k - 1 / 2) / Gamma (k + 3 / 2) * (z / 2) ^ (-(n : ℤ) + 2 * k + 1)) := by
    intro k hk
    obtain ⟨i, rfl⟩ : ∃ i, n = i + k + 1 := ⟨n - k - 1, by simp only [mem_range] at hk; omega⟩
    dsimp only [h]
    rw [show 2 * (k : ℂ) + -((i + k + 1 : ℕ) : ℂ) + 1 =
        ((-((i + k + 1 : ℕ) : ℤ) + 2 * k + 1 : ℤ) : ℂ) by push_cast; ring, cpow_intCast,
      show (k : ℂ) + -((i + k + 1 : ℕ) : ℂ) + 3 / 2 = 1 / 2 - i by push_cast; ring,
      show ((i + k + 1 : ℕ) : ℂ) - k - 1 / 2 = 1 / 2 + i by push_cast; ring,
      div_eq_mul_inv _ (_ * _), mul_inv, inv_Gamma_one_half_sub_natCast,
      show i + k + 1 + 1 = i + k + 2 * 1 by ring, pow_add, pow_add, pow_mul]
    ring
  rw [mul_sum, ← sum_congr rfl hterm]
  linear_combination (hasSum_weberE (-n) z).unique hf

/-- The Weber function of order zero (DLMF 11.10.26): `𝐄₀(z) = -𝐇₀(z)` for every complex `z`.
Not a simp lemma, so that `Complex.weberE_zero_zero` (`𝐄₀(0) = 0`) stays in simp normal form. -/
theorem weberE_zero_left (z : ℂ) : weberE 0 z = -struveH 0 z := by
  simpa using weberE_natCast 0 z

/-- The Weber function of order one (DLMF 11.10.26): `𝐄₁(z) = 2/π - 𝐇₁(z)` for every complex
`z`. -/
@[simp]
theorem weberE_one_left (z : ℂ) : weberE 1 z = 2 / π - struveH 1 z := by
  have h := weberE_natCast 1 z
  -- The finite sum has the single term `k = 0`, `Γ(1/2) / Γ(3/2) = 2`.
  rw [show (1 + 1) / 2 = 1 by rfl, sum_range_one] at h
  simp only [Nat.cast_one, Nat.cast_zero, zero_add, sub_zero, mul_zero, sub_self, zpow_zero,
    mul_one] at h
  have hΓ : Gamma (1 / 2) ≠ 0 := by rw [Gamma_one_half_eq]; simp [Real.pi_ne_zero]
  rw [h, add_comm (1 : ℂ), Gamma_add_one _ (by norm_num)]
  field_simp
  ring

/-- A function of the order `ν` of the form `c 𝐅₁₂(b + ν/2, b - ν/2; x)` is even in `ν`, so its
derivative at `ν = 0` vanishes. -/
private theorem deriv_eq_zero_of_eq_regularizedHGFun {g : ℂ → ℂ} {b c x : ℂ}
    (hg : ∀ ν, g ν = c * regularizedHGFun {1} {b + ν / 2, b - ν / 2} x) : deriv g 0 = 0 := by
  have heven : (fun ν => g (-ν)) = g := funext fun ν => by
    rw [hg, hg, neg_div, ← sub_eq_add_neg, sub_neg_eq_add, Multiset.pair_comm]
  have hd := deriv_comp_neg (f := g) (x := 0)
  rw [heven, neg_zero] at hd
  linear_combination hd / 2

/-- The derivative of the Anger function in the order at `ν = 0` (DLMF 11.10.27):
`∂𝐉_ν(z)/∂ν = (π/2) 𝐇₀(z)` at `ν = 0`, for every complex `z`. -/
theorem hasDerivAt_angerJ_order_zero (z : ℂ) :
    HasDerivAt (fun ν => angerJ ν z) (π / 2 * struveH 0 z) 0 := by
  have hJ : HasDerivAt (fun ν => angerJ ν z) (deriv (fun ν => angerJ ν z) 0) 0 :=
    (differentiable_angerJ.comp (differentiable_id.prodMk (differentiable_const z)) 0).hasDerivAt
  have hE : HasDerivAt (fun ν => weberE ν z) (deriv (fun ν => weberE ν z) 0) 0 :=
    (differentiable_weberE.comp (differentiable_id.prodMk (differentiable_const z)) 0).hasDerivAt
  -- `S₁(ν, z) = cos(πν/2) 𝐉_ν(z) + sin(πν/2) 𝐄_ν(z)` is even in `ν`, so its derivative at `0`,
  -- which is `∂𝐉_ν(z)/∂ν + (π/2) 𝐄₀(z)`, vanishes.
  set g : ℂ → ℂ := fun ν => cos (π * ν / 2) * angerJ ν z + sin (π * ν / 2) * weberE ν z
  have hd : deriv g 0 = 0 := deriv_eq_zero_of_eq_regularizedHGFun (b := 1) (c := 1) fun ν => by
    dsimp only [g]
    rw [angerJ_eq_regularizedHGFun, weberE_eq_regularizedHGFun]
    linear_combination regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) *
      cos_sq_add_sin_sq (π * ν / 2)
  have hgd : HasDerivAt g _ 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).ccos.mul hJ).add
      ((((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).csin.mul hE)
  simp only [id, mul_zero, zero_div, cos_zero, sin_zero, neg_zero, zero_mul, one_mul, zero_add,
    add_zero, mul_one] at hgd
  rw [hgd.deriv] at hd
  convert hJ using 1
  rw [← neg_eq_iff_eq_neg.2 (weberE_zero_left z)]
  linear_combination -hd

/-- The derivative of the Weber function in the order at `ν = 0` (DLMF 11.10.28):
`∂𝐄_ν(z)/∂ν = (π/2) J₀(z)` at `ν = 0`, for every complex `z`. -/
theorem hasDerivAt_weberE_order_zero (z : ℂ) :
    HasDerivAt (fun ν => weberE ν z) (π / 2 * besselJ 0 z) 0 := by
  have hJ : HasDerivAt (fun ν => angerJ ν z) (deriv (fun ν => angerJ ν z) 0) 0 :=
    (differentiable_angerJ.comp (differentiable_id.prodMk (differentiable_const z)) 0).hasDerivAt
  have hE : HasDerivAt (fun ν => weberE ν z) (deriv (fun ν => weberE ν z) 0) 0 :=
    (differentiable_weberE.comp (differentiable_id.prodMk (differentiable_const z)) 0).hasDerivAt
  -- `S₂(ν, z) = sin(πν/2) 𝐉_ν(z) - cos(πν/2) 𝐄_ν(z)` is even in `ν`, so its derivative at `0`,
  -- which is `(π/2) 𝐉₀(z) - ∂𝐄_ν(z)/∂ν`, vanishes.
  set g : ℂ → ℂ := fun ν => sin (π * ν / 2) * angerJ ν z - cos (π * ν / 2) * weberE ν z
  have hd : deriv g 0 = 0 :=
    deriv_eq_zero_of_eq_regularizedHGFun (b := 3 / 2) (c := z / 2) fun ν => by
      dsimp only [g]
      rw [angerJ_eq_regularizedHGFun, weberE_eq_regularizedHGFun]
      linear_combination z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2}
        (-z ^ 2 / 4) * sin_sq_add_cos_sq (π * ν / 2)
  have hgd : HasDerivAt g _ 0 :=
    ((((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).csin.mul hJ).sub
      ((((hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)).div_const 2).ccos.mul hE)
  simp only [id, mul_zero, zero_div, cos_zero, sin_zero, neg_zero, zero_mul, one_mul, zero_add,
    add_zero, mul_one] at hgd
  rw [hgd.deriv] at hd
  convert hE using 1
  rw [← angerJ_zero_left]
  linear_combination hd

end Complex
