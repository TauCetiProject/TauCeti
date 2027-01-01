/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Topology.Algebra.InfiniteSum.RootsOfUnity

/-!
# Power series of the Fresnel integrals

This file proves the two pairs of convergent series of the Fresnel integrals `C` and `S`
(DLMF 7.6.4–7.6.7). All four series converge for every complex `z`.

## Main results

* `TauCeti.hasSum_fresnelC`, `TauCeti.hasSum_fresnelS`: the Maclaurin series
  `C(z) = ∑ₙ (-1)ⁿ (π/2)^{2n} z^{4n+1}/((2n)! (4n + 1))` and
  `S(z) = ∑ₙ (-1)ⁿ (π/2)^{2n+1} z^{4n+3}/((2n + 1)! (4n + 3))` (DLMF 7.6.4 and 7.6.6).
* `TauCeti.hasSum_cos_mul_fresnelC_add_sin_mul_fresnelS`,
  `TauCeti.hasSum_sin_mul_fresnelC_sub_cos_mul_fresnelS`: with `θ = πz²/2`, the series
  `∑ₙ (-1)ⁿ π^{2n} z^{4n+1}/(4n + 1)‼ = cos θ C(z) + sin θ S(z)` and
  `∑ₙ (-1)ⁿ π^{2n+1} z^{4n+3}/(4n + 3)‼ = sin θ C(z) - cos θ S(z)`.
* `TauCeti.fresnelC_eq_cos_mul_tsum_add_sin_mul_tsum`,
  `TauCeti.fresnelS_eq_sin_mul_tsum_sub_cos_mul_tsum`: the same two series solved for `C` and `S`
  (DLMF 7.6.5 and 7.6.7).

The statements are those of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/ErrorFunctions/Basic/Properties.lean` (`hasSum_fresnelC`, `hasSum_fresnelS`) and
`DLMF/ErrorFunctions/Series.lean` (`fresnelC_alternate_series`, `fresnelS_alternate_series`). As
there, the double-factorial series come from the series of `e^{ζ²} erf ζ`; here the Maclaurin
series are obtained in the same way from that of `erf ζ`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.6, <https://dlmf.nist.gov/7.6>.
-/

public section

noncomputable section

open Complex Finset

open scoped Nat Real

namespace TauCeti

/-- The odd powers of `ζ = (√π/2)(1 - i) z`: `((1 + i)/2) (2/√π) ζ^{2m+1} = (-πi/2)ᵐ z^{2m+1}`. -/
private theorem one_add_I_div_two_mul_two_div_sqrt_pi_mul_pow (z : ℂ) (m : ℕ) :
    (1 + I) / 2 * (2 / (Real.sqrt π : ℂ)) *
        ((Real.sqrt π : ℂ) * (1 - I) / 2 * z) ^ (2 * m + 1) =
      (-(π * I / 2)) ^ m * z ^ (2 * m + 1) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h1 : 2 / (Real.sqrt π : ℂ) * ((Real.sqrt π : ℂ) / 2) = 1 := div_mul_div_cancel₀ hπ |>.trans
    (div_self two_ne_zero)
  have hsq : -(π * I * z ^ 2 / 2) = -(π * I / 2) * z ^ 2 := by ring
  rw [pow_succ, pow_mul, sqrt_pi_mul_one_sub_I_div_two_mul_sq, hsq, mul_pow,
    pow_succ z (2 * m), pow_mul z]
  linear_combination (-(π * I / 2)) ^ m * (z ^ 2) ^ m * (2 / (Real.sqrt π : ℂ) *
    one_add_I_div_two_mul_sqrt_pi_mul_one_sub_I_div_two_mul z + z * h1)

/-- The series of `C(z) + i S(z)`, that of `((1 + i)/2) erf ζ`. -/
private theorem hasSum_fresnelC_add_I_mul_fresnelS (z : ℂ) :
    HasSum (fun m : ℕ => (π * I / 2) ^ m * z ^ (2 * m + 1) / (m ! * (2 * m + 1)))
      (fresnelC z + I * fresnelS z) := by
  rw [fresnelC_add_I_mul_fresnelS]
  refine ((Complex.hasSum_erf _).mul_left ((1 + I) / 2)).congr_fun fun m => ?_
  have h1 : (-1 : ℂ) ^ m * (-(π * I / 2)) ^ m = (π * I / 2) ^ m := by
    rw [← mul_pow, neg_one_mul, neg_neg]
  linear_combination -(z ^ (2 * m + 1) / (m ! * (2 * m + 1))) * h1 -
    (-1) ^ m / (m ! * (2 * m + 1)) * one_add_I_div_two_mul_two_div_sqrt_pi_mul_pow z m

/-- Rotation by `i` interchanges the two Fresnel combinations up to a factor of `i`. -/
private theorem neg_I_mul_fresnelC_add_I_mul_fresnelS (z : ℂ) :
    -I * (fresnelC (I * z) + I * fresnelS (I * z)) = fresnelC z - I * fresnelS z := by
  rw [fresnelC_I_mul, fresnelS_I_mul]
  linear_combination (I * fresnelS z - fresnelC z) * I_sq

/-- Rotation by `i` gives alternating signs in an odd power series after removing `i`. -/
private theorem neg_I_mul_odd_term (a d z : ℂ) (m : ℕ) :
    -I * (a * (I * z) ^ (2 * m + 1) / d) = (-1) ^ m * (a * z ^ (2 * m + 1) / d) := by
  rw [mul_pow I z, pow_succ I, pow_mul I, I_sq]
  linear_combination -(-1) ^ m * (a * z ^ (2 * m + 1) / d) * I_sq

/-- The series of `C(z) - i S(z)`: the previous one at `iz`. -/
private theorem hasSum_fresnelC_sub_I_mul_fresnelS (z : ℂ) :
    HasSum (fun m : ℕ => (-1) ^ m * ((π * I / 2) ^ m * z ^ (2 * m + 1) / (m ! * (2 * m + 1))))
      (fresnelC z - I * fresnelS z) := by
  have h := (hasSum_fresnelC_add_I_mul_fresnelS (I * z)).mul_left (-I)
  rw [neg_I_mul_fresnelC_add_I_mul_fresnelS] at h
  exact h.congr_fun fun m => (neg_I_mul_odd_term _ _ z m).symm

/-- The series of `e^{-πiz²/2} (C(z) + i S(z))`, that of `((1 + i)/2) e^{ζ²} erf ζ`. -/
private theorem hasSum_exp_neg_mul_fresnelC_add_I_mul_fresnelS (z : ℂ) :
    HasSum (fun m : ℕ => (-(π * I)) ^ m * z ^ (2 * m + 1) / (2 * m + 1)‼)
      (cexp (-(π * z ^ 2 / 2 * I)) * (fresnelC z + I * fresnelS z)) := by
  have harg : -(π * z ^ 2 / 2 * I) = -(π * I * z ^ 2 / 2) := by ring
  rw [fresnelC_add_I_mul_fresnelS, harg, ← sqrt_pi_mul_one_sub_I_div_two_mul_sq, mul_left_comm]
  refine ((Complex.hasSum_exp_sq_mul_erf _).mul_left ((1 + I) / 2)).congr_fun fun m => ?_
  have h2 : (2 : ℂ) ^ m * (-(π * I / 2)) ^ m = (-(π * I)) ^ m := by
    rw [← mul_pow, mul_neg, mul_div_cancel₀ _ two_ne_zero]
  linear_combination -(z ^ (2 * m + 1) / (2 * m + 1)‼) * h2 -
    2 ^ m / (2 * m + 1)‼ * one_add_I_div_two_mul_two_div_sqrt_pi_mul_pow z m

/-- The series of `e^{πiz²/2} (C(z) - i S(z))`: the previous one at `iz`. -/
private theorem hasSum_exp_mul_fresnelC_sub_I_mul_fresnelS (z : ℂ) :
    HasSum (fun m : ℕ => (-1) ^ m * ((-(π * I)) ^ m * z ^ (2 * m + 1) / (2 * m + 1)‼))
      (cexp (π * z ^ 2 / 2 * I) * (fresnelC z - I * fresnelS z)) := by
  have h := (hasSum_exp_neg_mul_fresnelC_add_I_mul_fresnelS (I * z)).mul_left (-I)
  have harg : -(π * (I * z) ^ 2 / 2 * I) = π * z ^ 2 / 2 * I := by
    linear_combination -(π * z ^ 2 / 2 * I) * I_sq
  rw [harg, mul_left_comm (-I), neg_I_mul_fresnelC_add_I_mul_fresnelS] at h
  exact h.congr_fun fun m => (neg_I_mul_odd_term _ _ z m).symm

/-- The powers of `-πi` with even exponent: `(-πi)^{2n} = (-1)ⁿ π^{2n}`. -/
private theorem neg_pi_mul_I_pow_two_mul (n : ℕ) :
    (-(π * I)) ^ (2 * n) = (-1) ^ n * (π : ℂ) ^ (2 * n) := by
  rw [Even.neg_pow (even_two_mul n), mul_pow, pow_mul I, I_sq, mul_comm]

/-- **The Maclaurin series of `C`** (DLMF 7.6.4):
`C(z) = ∑ₙ (-1)ⁿ (π/2)^{2n} z^{4n+1}/((2n)! (4n + 1))` for every complex `z`. -/
theorem hasSum_fresnelC (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) * z ^ (4 * n + 1) /
      ((2 * n)! * (4 * n + 1))) (fresnelC z) := by
  have h := (hasSum_fresnelC_add_I_mul_fresnelS z).two_smul_apply_two_mul
    (R := ℂ) (hasSum_fresnelC_sub_I_mul_fresnelS z)
  simp only [smul_eq_mul] at h
  rw [add_add_sub_cancel, ← two_mul] at h
  refine ((hasSum_mul_left_iff two_ne_zero).1 h).congr_fun fun n => ?_
  have hI : (π * I / 2) ^ (2 * n) = (-1) ^ n * (π / 2 : ℂ) ^ (2 * n) := by
    rw [mul_div_right_comm, mul_pow, pow_mul I, I_sq, mul_comm]
  have he : 2 * (2 * n) + 1 = 4 * n + 1 := by ring
  rw [hI, he]
  push_cast
  ring

/-- **The Maclaurin series of `S`** (DLMF 7.6.6):
`S(z) = ∑ₙ (-1)ⁿ (π/2)^{2n+1} z^{4n+3}/((2n + 1)! (4n + 3))` for every complex `z`. -/
theorem hasSum_fresnelS (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) /
      ((2 * n + 1)! * (4 * n + 3))) (fresnelS z) := by
  have h := ((hasSum_fresnelC_add_I_mul_fresnelS z).two_smul_apply_two_mul_add_one
    (R := ℂ) (hasSum_fresnelC_sub_I_mul_fresnelS z)).mul_left (-I)
  simp only [smul_eq_mul] at h
  have hs : -I * (fresnelC z + I * fresnelS z - (fresnelC z - I * fresnelS z)) =
      2 * fresnelS z := by
    linear_combination -2 * fresnelS z * I_sq
  rw [hs] at h
  refine ((hasSum_mul_left_iff two_ne_zero).1 (h.congr_fun fun n => ?_))
  have hI : (π * I / 2) ^ (2 * n + 1) = (-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) * I := by
    rw [mul_div_right_comm, mul_pow, pow_succ I, pow_mul I, I_sq]
    ring
  have he : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by ring
  rw [hI, he]
  push_cast
  linear_combination 2 * ((-1) ^ n * (π / 2 : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) /
    ((2 * n + 1)! * (2 * (2 * n + 1) + 1))) * I_sq

/-- **The double-factorial series of the even terms**: with `θ = πz²/2`,
`cos θ C(z) + sin θ S(z) = ∑ₙ (-1)ⁿ π^{2n} z^{4n+1}/(4n + 1)‼` for every complex `z`, the first of
the two series in DLMF 7.6.5 and 7.6.7. -/
theorem hasSum_cos_mul_fresnelC_add_sin_mul_fresnelS (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π : ℂ) ^ (2 * n) * z ^ (4 * n + 1) / (4 * n + 1)‼)
      (cos (π * z ^ 2 / 2) * fresnelC z + sin (π * z ^ 2 / 2) * fresnelS z) := by
  have h := (hasSum_exp_neg_mul_fresnelC_add_I_mul_fresnelS z).two_smul_apply_two_mul
    (R := ℂ) (hasSum_exp_mul_fresnelC_sub_I_mul_fresnelS z)
  simp only [smul_eq_mul] at h
  have hs : cexp (-(π * z ^ 2 / 2 * I)) * (fresnelC z + I * fresnelS z) +
      cexp (π * z ^ 2 / 2 * I) * (fresnelC z - I * fresnelS z) =
      2 * (cos (π * z ^ 2 / 2) * fresnelC z + sin (π * z ^ 2 / 2) * fresnelS z) := by
    rw [← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    linear_combination -2 * sin (π * z ^ 2 / 2) * fresnelS z * I_sq
  rw [hs] at h
  refine ((hasSum_mul_left_iff two_ne_zero).1 h).congr_fun fun n => ?_
  have he : 2 * (2 * n) + 1 = 4 * n + 1 := by ring
  rw [neg_pi_mul_I_pow_two_mul, he]

/-- **The double-factorial series of the odd terms**: with `θ = πz²/2`,
`sin θ C(z) - cos θ S(z) = ∑ₙ (-1)ⁿ π^{2n+1} z^{4n+3}/(4n + 3)‼` for every complex `z`, the second
of the two series in DLMF 7.6.5 and 7.6.7. -/
theorem hasSum_sin_mul_fresnelC_sub_cos_mul_fresnelS (z : ℂ) :
    HasSum (fun n : ℕ => (-1) ^ n * (π : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) / (4 * n + 3)‼)
      (sin (π * z ^ 2 / 2) * fresnelC z - cos (π * z ^ 2 / 2) * fresnelS z) := by
  have h := ((hasSum_exp_neg_mul_fresnelC_add_I_mul_fresnelS z).two_smul_apply_two_mul_add_one
    (R := ℂ) (hasSum_exp_mul_fresnelC_sub_I_mul_fresnelS z)).mul_left I
  simp only [smul_eq_mul] at h
  have hs : I * (cexp (-(π * z ^ 2 / 2 * I)) * (fresnelC z + I * fresnelS z) -
      cexp (π * z ^ 2 / 2 * I) * (fresnelC z - I * fresnelS z)) =
      2 * (sin (π * z ^ 2 / 2) * fresnelC z - cos (π * z ^ 2 / 2) * fresnelS z) := by
    rw [← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    linear_combination 2 * (cos (π * z ^ 2 / 2) * fresnelS z -
      sin (π * z ^ 2 / 2) * fresnelC z) * I_sq
  rw [hs] at h
  refine ((hasSum_mul_left_iff two_ne_zero).1 (h.congr_fun fun n => ?_))
  have he : 2 * (2 * n + 1) + 1 = 4 * n + 3 := by ring
  rw [pow_succ (-(π * I)), neg_pi_mul_I_pow_two_mul, he]
  linear_combination 2 * ((-1) ^ n * (π : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) /
    (4 * n + 3)‼) * I_sq

/-- **`C` by the double-factorial series** (DLMF 7.6.5): with `θ = πz²/2`,
`C(z) = cos θ ∑ₙ (-1)ⁿ π^{2n} z^{4n+1}/(4n + 1)‼ + sin θ ∑ₙ (-1)ⁿ π^{2n+1} z^{4n+3}/(4n + 3)‼` for
every complex `z`. -/
theorem fresnelC_eq_cos_mul_tsum_add_sin_mul_tsum (z : ℂ) :
    fresnelC z =
      cos (π * z ^ 2 / 2) *
          ∑' n : ℕ, (-1) ^ n * (π : ℂ) ^ (2 * n) * z ^ (4 * n + 1) / (4 * n + 1)‼ +
        sin (π * z ^ 2 / 2) *
          ∑' n : ℕ, (-1) ^ n * (π : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) / (4 * n + 3)‼ := by
  rw [(hasSum_cos_mul_fresnelC_add_sin_mul_fresnelS z).tsum_eq,
    (hasSum_sin_mul_fresnelC_sub_cos_mul_fresnelS z).tsum_eq]
  linear_combination -fresnelC z * sin_sq_add_cos_sq (π * z ^ 2 / 2)

/-- **`S` by the double-factorial series** (DLMF 7.6.7): with `θ = πz²/2`,
`S(z) = sin θ ∑ₙ (-1)ⁿ π^{2n} z^{4n+1}/(4n + 1)‼ - cos θ ∑ₙ (-1)ⁿ π^{2n+1} z^{4n+3}/(4n + 3)‼` for
every complex `z`. -/
theorem fresnelS_eq_sin_mul_tsum_sub_cos_mul_tsum (z : ℂ) :
    fresnelS z =
      sin (π * z ^ 2 / 2) *
          ∑' n : ℕ, (-1) ^ n * (π : ℂ) ^ (2 * n) * z ^ (4 * n + 1) / (4 * n + 1)‼ -
        cos (π * z ^ 2 / 2) *
          ∑' n : ℕ, (-1) ^ n * (π : ℂ) ^ (2 * n + 1) * z ^ (4 * n + 3) / (4 * n + 3)‼ := by
  rw [(hasSum_cos_mul_fresnelC_add_sin_mul_fresnelS z).tsum_eq,
    (hasSum_sin_mul_fresnelC_sub_cos_mul_fresnelS z).tsum_eq]
  linear_combination -fresnelS z * sin_sq_add_cos_sq (π * z ^ 2 / 2)

end TauCeti
