/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Bessel.J
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Struve functions of half-odd order

At the orders `ν = -n - ½` the Struve functions are Bessel functions (DLMF 11.4.3–11.4.4),

`𝐇_{-n-1/2}(z) = (-1)ⁿ J_{n+1/2}(z)`,  `𝐋_{-n-1/2}(z) = I_{n+1/2}(z)`,

for every complex `z`, since the reciprocal factor `1/Γ(k - n + 1)` kills the first `n` terms
of the Struve series and the remaining terms are those of the Bessel series. At the orders `±½`
and `±3/2` they are elementary (DLMF 11.4.5–11.4.12): with the principal power `(z/2)^{1/2}`,

`𝐇_{1/2}(z) = (1 - cos z)/(√π (z/2)^{1/2})`,  `𝐇_{-1/2}(z) = sin z/(√π (z/2)^{1/2})`,
`𝐋_{1/2}(z) = (cosh z - 1)/(√π (z/2)^{1/2})`,  `𝐋_{-1/2}(z) = sinh z/(√π (z/2)^{1/2})`

for every complex `z`, by comparing the Struve series with the series of `cos`, `sin` and `cosh`
(and `I_{1/2}` for `𝐋_{-1/2}`), and the orders `±3/2` follow on the slit plane from the
three-term recurrences. On the slit plane `1/(√π (z/2)^{1/2}) = (2/(πz))^{1/2}`, which gives
DLMF's normalization, for example `𝐇_{1/2}(z) = (2/(πz))^{1/2} (1 - cos z)`; the forms at
`±3/2` are stated in that normalization.

The statements follow `DLMF/Struve/HalfIntegerOrders.lean` (`struveH_neg_nat_sub_half`,
`struveL_neg_nat_sub_half`, `struveH_one_half`, …, `struveL_three_halves`) of the project
[lean-DLMF](https://github.com/bjbraams/lean-DLMF); the proofs here compare power series instead
of using the elementary Bessel functions of order `±½`.

## Main statements

* `Complex.struveH_neg_natCast_sub_one_half`, `Complex.struveL_neg_natCast_sub_one_half`:
  DLMF 11.4.3–11.4.4.
* `Complex.struveH_half_eq_div`, `Complex.struveH_neg_one_half_eq_sin_div`,
  `Complex.struveL_one_half_eq_div`, `Complex.struveL_neg_one_half_eq_sinh_div`: DLMF 11.4.5–11.4.8
  on the whole plane, and `Complex.struveH_half`: DLMF 11.4.5 in DLMF's normalization.
* `Complex.struveH_three_halves`, `Complex.struveH_neg_three_halves`,
  `Complex.struveL_three_halves`, `Complex.struveL_neg_three_halves`: DLMF 11.4.9–11.4.12.

## References

* *NIST Digital Library of Mathematical Functions*, [§11.4(i)](https://dlmf.nist.gov/11.4.i).
* I. S. Gradshteyn and I. M. Ryzhik, *Table of Integrals, Series, and Products*, 7th ed.,
  8.552.3–8.552.7.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-! ### The orders `-n - ½` -/

/-- **DLMF 11.4.3**: `𝐇_{-n-1/2}(z) = (-1)ⁿ J_{n+1/2}(z)` for `n : ℕ` and every complex `z`. -/
theorem struveH_neg_natCast_sub_one_half (n : ℕ) (z : ℂ) :
    struveH (-n - 1 / 2) z = (-1) ^ n * besselJ (n + 1 / 2) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- `-n - ½ + 1 = ½ - n` and `n + ½` are not `0`
    have h₁ : (n : ℂ) + 1 / 2 ≠ 0 := by
      simpa using ne_neg_natCast_of_re_pos (b := (n : ℂ) + 1 / 2)
        (by simpa using (by positivity : (0 : ℝ) < n + 2⁻¹)) 0
    have h₂ : -(n : ℂ) - 1 / 2 + 1 ≠ 0 := by
      have h := Real.sub_natCast_ne_neg_natCast (a := 1 / 2) (by norm_num) (by norm_num) n 0
      rw [Nat.cast_zero, neg_zero] at h
      rw [show -(n : ℂ) - 1 / 2 + 1 = ((1 / 2 - n : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast h
    rw [struveH_zero_right h₂, besselJ_zero]
    simp only [h₁, ↓reduceIte, mul_zero]
  have h := (hasSum_nat_add_iff' n).2 (hasSum_struveH (-n - 1 / 2) hz)
  rw [Finset.sum_eq_zero fun k hk => by
    -- `Γ(k - n + 1) = 0` for `k < n`
    rw [(Gamma_eq_zero_iff ((k : ℂ) + (-n - 1 / 2) + 3 / 2)).2 ⟨n - (k + 1), by
      rw [Nat.cast_sub (Finset.mem_range.1 hk)]; push_cast; ring⟩, mul_zero, div_zero],
    sub_zero] at h
  refine h.unique (((hasSum_besselJ _ z).mul_left ((-1) ^ n)).congr_fun fun j => ?_)
  push_cast
  rw [show 2 * ((j : ℂ) + n) + (-n - 1 / 2) + 1 = 2 * j + (n + 1 / 2) by ring,
    show (j : ℂ) + n + 3 / 2 = j + (n + 1 / 2) + 1 by ring,
    show (j : ℂ) + n + (-n - 1 / 2) + 3 / 2 = j + 1 by ring, Gamma_nat_eq_factorial, pow_add]
  ring

/-- **DLMF 11.4.4**: `𝐋_{-n-1/2}(z) = I_{n+1/2}(z)` for `n : ℕ` and every complex `z`. -/
theorem struveL_neg_natCast_sub_one_half (n : ℕ) (z : ℂ) :
    struveL (-n - 1 / 2) z = besselI (n + 1 / 2) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- `-n - ½ + 1 = ½ - n` and `n + ½` are not `0`
    have h₁ : (n : ℂ) + 1 / 2 ≠ 0 := by
      simpa using ne_neg_natCast_of_re_pos (b := (n : ℂ) + 1 / 2)
        (by simpa using (by positivity : (0 : ℝ) < n + 2⁻¹)) 0
    have h₂ : -(n : ℂ) - 1 / 2 + 1 ≠ 0 := by
      have h := Real.sub_natCast_ne_neg_natCast (a := 1 / 2) (by norm_num) (by norm_num) n 0
      rw [Nat.cast_zero, neg_zero] at h
      rw [show -(n : ℂ) - 1 / 2 + 1 = ((1 / 2 - n : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast h
    rw [struveL_zero_right h₂, besselI_zero]
    simp only [h₁, ↓reduceIte]
  have h := (hasSum_nat_add_iff' n).2 (hasSum_struveL (-n - 1 / 2) hz)
  rw [Finset.sum_eq_zero fun k hk => by
    -- `Γ(k - n + 1) = 0` for `k < n`
    rw [(Gamma_eq_zero_iff ((k : ℂ) + (-n - 1 / 2) + 3 / 2)).2 ⟨n - (k + 1), by
      rw [Nat.cast_sub (Finset.mem_range.1 hk)]; push_cast; ring⟩, mul_zero, div_zero],
    sub_zero] at h
  refine h.unique ((hasSum_besselI _ z).congr_fun fun j => ?_)
  push_cast
  rw [show 2 * ((j : ℂ) + n) + (-n - 1 / 2) + 1 = (n + 1 / 2) + ((2 * j : ℕ) : ℂ) by
      push_cast; ring, cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast, pow_mul,
    show (j : ℂ) + n + 3 / 2 = n + 1 / 2 + 1 + j by ring,
    show (j : ℂ) + n + (-n - 1 / 2) + 3 / 2 = j + 1 by ring, Gamma_nat_eq_factorial]
  ring

/-! ### The orders `±½` on the whole plane -/

/-- **`𝐇_{-1/2}` on the whole plane**: `𝐇_{-1/2}(z) = sin z/(√π (z/2)^{1/2})` for every complex
`z`, with the principal power; both sides are `0` at `z = 0`. -/
theorem struveH_neg_one_half_eq_sin_div (z : ℂ) :
    struveH (-1 / 2) z = sin z / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [struveH_zero_right (by norm_num), sin_zero, zero_div]
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz two_ne_zero))
  refine (hasSum_struveH (-1 / 2) hz).unique ((hasSum_sin z).div_const _ |>.congr_fun fun k => ?_)
  rw [show 2 * (k : ℂ) + -1 / 2 + 1 = 1 / 2 + ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast,
    show (k : ℂ) + 3 / 2 = ((k + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    Gamma_natCast_add_half_eq_factorial,
    show (k : ℂ) + -1 / 2 + 3 / 2 = k + 1 by ring, Gamma_nat_eq_factorial]
  have hw : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  have h1 : ((2 * k + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
  have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h3 : 2 * (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (2 * k + 1).succ_ne_zero
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  generalize (z / 2) ^ (1 / 2 : ℂ) = w at hw hq ⊢
  generalize ((2 * k + 1)! : ℂ) = F at h1 ⊢
  generalize (k ! : ℂ) = G at h2 ⊢
  obtain rfl : z = 2 * (w * w) := by rw [hw]; ring
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp
  ring

/-- **`𝐇_{1/2}` on the whole plane**: `𝐇_{1/2}(z) = (1 - cos z)/(√π (z/2)^{1/2})` for every
complex `z`, with the principal power; both sides are `0` at `z = 0`. -/
theorem struveH_half_eq_div (z : ℂ) :
    struveH (1 / 2) z = (1 - cos z) / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [struveH_zero_right (by norm_num), cos_zero, sub_self, zero_div]
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz two_ne_zero))
  -- `1 - cos z = ∑ₖ (-1)ᵏ z^{2k+2}/(2k + 2)!`
  have hc := ((hasSum_nat_add_iff' 1).2 (hasSum_cos z)).neg
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, neg_sub] at hc
  refine (hasSum_struveH (1 / 2) hz).unique (hc.div_const _ |>.congr_fun fun k => ?_)
  rw [show 2 * (k : ℂ) + 1 / 2 + 1 = 1 / 2 + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast,
    show (k : ℂ) + 3 / 2 = ((k + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    Gamma_natCast_add_half_eq_factorial,
    show (k : ℂ) + 1 / 2 + 3 / 2 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial]
  have hw : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  have h1 : ((2 * k + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
  have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h3 : 2 * (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (2 * k + 1).succ_ne_zero
  simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  generalize (z / 2) ^ (1 / 2 : ℂ) = w at hw hq ⊢
  generalize ((2 * k + 1)! : ℂ) = F at h1 ⊢
  generalize (k ! : ℂ) = G at h2 ⊢
  obtain rfl : z = 2 * (w * w) := by rw [hw]; ring
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp
  ring

/-- **`𝐋_{1/2}` on the whole plane**: `𝐋_{1/2}(z) = (cosh z - 1)/(√π (z/2)^{1/2})` for every
complex `z`, with the principal power; both sides are `0` at `z = 0`. -/
theorem struveL_one_half_eq_div (z : ℂ) :
    struveL (1 / 2) z = (cosh z - 1) / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [struveL_zero_right (by norm_num), cosh_zero, sub_self, zero_div]
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz two_ne_zero))
  -- `cosh z - 1 = ∑ₖ z^{2k+2}/(2k + 2)!`
  have hc := (hasSum_nat_add_iff' 1).2 (hasSum_cosh z)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at hc
  refine (hasSum_struveL (1 / 2) hz).unique (hc.div_const _ |>.congr_fun fun k => ?_)
  rw [show 2 * (k : ℂ) + 1 / 2 + 1 = 1 / 2 + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ (div_ne_zero hz two_ne_zero), cpow_natCast,
    show (k : ℂ) + 3 / 2 = ((k + 1 : ℕ) : ℂ) + 1 / 2 by push_cast; ring,
    Gamma_natCast_add_half_eq_factorial,
    show (k : ℂ) + 1 / 2 + 3 / 2 = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial]
  have hw : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  have h1 : ((2 * k + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
  have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h4 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h3 : 2 * (k : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (2 * k + 1).succ_ne_zero
  simp only [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  push_cast [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  generalize (z / 2) ^ (1 / 2 : ℂ) = w at hw hq ⊢
  generalize ((2 * k + 1)! : ℂ) = F at h1 ⊢
  generalize (k ! : ℂ) = G at h2 ⊢
  obtain rfl : z = 2 * (w * w) := by rw [hw]; ring
  rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp
  ring

/-- **`𝐋_{-1/2}` on the whole plane**: `𝐋_{-1/2}(z) = sinh z/(√π (z/2)^{1/2})` for every complex
`z`, with the principal power; both sides are `0` at `z = 0`. -/
theorem struveL_neg_one_half_eq_sinh_div (z : ℂ) :
    struveL (-1 / 2) z = sinh z / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
  have h := struveL_neg_natCast_sub_one_half 0 z
  simp only [Nat.cast_zero, neg_zero, zero_sub, zero_add] at h
  rw [show (-1 : ℂ) / 2 = -(1 / 2) by ring, h, besselI_one_half_eq_sinh_div]

/-! ### The elementary forms on the slit plane -/

/-- **DLMF 11.4.5**: `𝐇_{1/2}(z) = (2/(πz))^{1/2} (1 - cos z)` on the slit plane. -/
theorem struveH_half {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (1 - cos z) := by
  -- the prefactor `(2/(πz))^{1/2} = 1/(√π (z/2)^{1/2})` with principal powers, since
  -- `2/(πz) = π⁻¹/(z/2)` and `z/2` is off the negative real axis
  have hp : (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow (w := z / 2) (p := π⁻¹)
      (by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz) (by positivity) (1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv, ofReal_inv,
      show (π : ℂ)⁻¹ / (z / 2) = 2 / (π * z) by field_simp] at h
    push_cast at h
    rw [← h]
    ring
  rw [struveH_half_eq_div, hp, one_div_mul_eq_div]

/-- **DLMF 11.4.9**: on the slit plane,
`𝐇_{3/2}(z) = (2/(πz))^{1/2} (z/2 + 1/z - sin z - cos z/z)`, which is DLMF's
`(z/(2π))^{1/2} (1 + 2/z²) - (2/(πz))^{1/2} (sin z + cos z/z)`. -/
theorem struveH_three_halves {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (z / 2 + 1 / z - sin z - cos z / z) := by
  -- the prefactor `(2/(πz))^{1/2} = 1/(√π (z/2)^{1/2})`, as in the proof of `struveH_half`
  have hp : (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow (w := z / 2) (p := π⁻¹)
      (by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz) (by positivity) (1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv, ofReal_inv,
      show (π : ℂ)⁻¹ / (z / 2) = 2 / (π * z) by field_simp] at h
    push_cast at h
    rw [← h]
    ring
  have hr := struveH_sub_one_add_struveH_add_one (1 / 2) hz
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 3 / 2 = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one,
    struveH_neg_one_half_eq_sin_div, struveH_half_eq_div] at hr
  rw [hp]
  have hz₀ := slitPlane_ne_zero hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz₀ two_ne_zero))
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  field_simp at hr ⊢
  linear_combination 2 * hr + 2 * z * hs

/-- **DLMF 11.4.10**: `𝐇_{-3/2}(z) = (2/(πz))^{1/2} (cos z - sin z/z)` on the slit plane. -/
theorem struveH_neg_three_halves {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (-3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (cos z - sin z / z) := by
  -- the prefactor `(2/(πz))^{1/2} = 1/(√π (z/2)^{1/2})`, as in the proof of `struveH_half`
  have hp : (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow (w := z / 2) (p := π⁻¹)
      (by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz) (by positivity) (1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv, ofReal_inv,
      show (π : ℂ)⁻¹ / (z / 2) = 2 / (π * z) by field_simp] at h
    push_cast at h
    rw [← h]
    ring
  have hr := struveH_sub_one_add_struveH_add_one (-1 / 2) hz
  rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    show (-1 / 2 : ℂ) + 3 / 2 = 1 by norm_num, Gamma_one,
    struveH_neg_one_half_eq_sin_div, struveH_half_eq_div] at hr
  rw [hp]
  have hz₀ := slitPlane_ne_zero hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz₀ two_ne_zero))
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (-(1 / 2) : ℂ) = 1 := by
    rw [← cpow_add _ _ (div_ne_zero hz₀ two_ne_zero)]; norm_num
  field_simp at hr ⊢
  linear_combination hr + z * hn

/-- **DLMF 11.4.11**: on the slit plane,
`𝐋_{3/2}(z) = (2/(πz))^{1/2} (1/z - z/2 + sinh z - cosh z/z)`, which is DLMF's
`-(z/(2π))^{1/2} (1 - 2/z²) + (2/(πz))^{1/2} (sinh z - cosh z/z)`. -/
theorem struveL_three_halves {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (1 / z - z / 2 + sinh z - cosh z / z) := by
  -- the prefactor `(2/(πz))^{1/2} = 1/(√π (z/2)^{1/2})`, as in the proof of `struveH_half`
  have hp : (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow (w := z / 2) (p := π⁻¹)
      (by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz) (by positivity) (1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv, ofReal_inv,
      show (π : ℂ)⁻¹ / (z / 2) = 2 / (π * z) by field_simp] at h
    push_cast at h
    rw [← h]
    ring
  have hr := struveL_sub_one_sub_struveL_add_one (1 / 2) hz
  rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℂ) + 3 / 2 = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one,
    struveL_neg_one_half_eq_sinh_div, struveL_one_half_eq_div] at hr
  rw [hp]
  have hz₀ := slitPlane_ne_zero hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz₀ two_ne_zero))
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, pow_two] using cpow_ofNat_inv_pow (z / 2) 2
  field_simp at hr ⊢
  linear_combination -2 * hr - 2 * z * hs

/-- **DLMF 11.4.12**: `𝐋_{-3/2}(z) = (2/(πz))^{1/2} (cosh z - sinh z/z)` on the slit plane. -/
theorem struveL_neg_three_halves {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (-3 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * (cosh z - sinh z / z) := by
  -- the prefactor `(2/(πz))^{1/2} = 1/(√π (z/2)^{1/2})`, as in the proof of `struveH_half`
  have hp : (2 / (π * z)) ^ (1 / 2 : ℂ) = 1 / (√π * (z / 2) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.one_div_cpow_mul_ofReal_rpow (w := z / 2) (p := π⁻¹)
      (by simpa only [arg_div_ofNat] using slitPlane_arg_ne_pi hz) (by positivity) (1 / 2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv, ofReal_inv,
      show (π : ℂ)⁻¹ / (z / 2) = 2 / (π * z) by field_simp] at h
    push_cast at h
    rw [← h]
    ring
  have hr := struveL_sub_one_sub_struveL_add_one (-1 / 2) hz
  rw [show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    show (-1 / 2 : ℂ) + 3 / 2 = 1 by norm_num, Gamma_one,
    struveL_neg_one_half_eq_sinh_div, struveL_one_half_eq_div] at hr
  rw [hp]
  have hz₀ := slitPlane_ne_zero hz
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz₀ two_ne_zero))
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hn : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (-(1 / 2) : ℂ) = 1 := by
    rw [← cpow_add _ _ (div_ne_zero hz₀ two_ne_zero)]; norm_num
  field_simp at hr ⊢
  linear_combination hr + z * hn

end Complex
