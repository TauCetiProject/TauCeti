/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Erf.Iterated
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LargeArgument
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The expansion of the complementary error function for large argument

As `z → ∞` in `|arg z| ≤ 3π/4 − δ`, for every `δ > 0` (DLMF 7.12.1),

`√π z e^{z²} erfc z ∼ ∑ (−1)^m (½)_m z^{−2m}`.

The function on the left is `e^{w²/4} w U(½, w)` at `w = √2 z`, for Weber's parabolic cylinder
function `U`, and the expansion is the case `a = ½` of DLMF 12.9.1. On the positive axis it gives
the corresponding expansion of the real function `TauCeti.Real.erfc`.

## Main results

* `TauCeti.Complex.isBigO_erfc_sub_sum`: the expansion in the sector, with its remainder.
* `TauCeti.Real.isBigO_erfc_sub_sum`: the expansion as `x → +∞` along the real axis.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.12(i)](https://dlmf.nist.gov/7.12.i),
  equation 7.12.1.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, §2.2, pp. 18–19.
-/

public section

open Asymptotics Bornology Complex Filter Finset

open scoped Nat Real

namespace TauCeti

/-- `√π z e^{z²} erfc z = e^{w²/4} w U(½, w)` at `w = √2 z`. -/
private theorem mul_erfc_eq_parabolicCylinderU (z : ℂ) :
    cexp ((√2 * z) ^ 2 / 4) * (√2 * z) ^ ((1 / 2 : ℂ) + 1 / 2) *
        parabolicCylinderU (1 / 2) (√2 * z) = √π * z * cexp (z ^ 2) * Complex.erfc z := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have h2 : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (zero_le_two (α := ℝ))
  have hexp : cexp (z ^ 2) * cexp (-(z ^ 2 / 2)) = cexp (z ^ 2 / 2) := by
    rw [← Complex.exp_add]
    ring_nf
  have h := iteratedErfc_eq_parabolicCylinderU 0 z
  rw [iteratedErfc_zero, Nat.cast_zero, zero_add, zero_add, pow_one] at h
  rw [h, sq_ofReal_sqrt_two_mul_div_four, add_halves, cpow_one, ← hexp]
  field_simp
  rw [h2]

/-- **The expansion of `erfc` for large argument** (DLMF 7.12.1): for every `δ > 0` and every `N`,
as `z → ∞` in `|arg z| ≤ 3π/4 − δ`,
`√π z e^{z²} erfc z − ∑_{m<N} (−1)^m (½)_m z^{−2m} = O(|z|^{−2N})`. -/
theorem Complex.isBigO_erfc_sub_sum {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z : ℂ => √π * z * cexp (z ^ 2) * Complex.erfc z -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℂ m).eval (1 / 2) / z ^ (2 * m))
      =O[cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}] fun z => ‖z‖ ^ (-(2 * N : ℝ)) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  have hscale : Tendsto (fun z : ℂ => (√2 : ℂ) * z) (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - δ}) :=
    tendsto_const_mul_cobounded_sector h2 fun z hz _ => by
      rwa [arg_ofReal_mul (Real.sqrt_pos.2 two_pos)]
  refine (((isBigO_parabolicCylinderU_sub_sum (1 / 2) hδ N).comp_tendsto hscale).congr_left
    fun z => ?_).trans (IsBigO.of_bound (√2 ^ (-(2 * N : ℝ))) (.of_forall fun z => ?_))
  · simp only [Function.comp_apply, mul_erfc_eq_parabolicCylinderU]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have hsq : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (zero_le_two (α := ℝ))
    rw [add_halves, ascPochhammer_eval_one,
      ← ascPochhammer_eval_one_half_mul_four_pow_mul_factorial (K := ℂ), mul_pow, mul_pow, hsq,
      show (4 : ℂ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num, mul_pow, pow_mul]
    field_simp
  · rw [Function.comp_apply, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.mul_rpow (Real.sqrt_nonneg 2) (norm_nonneg z),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- **The expansion of the real function `erfc` for large argument** (DLMF 7.12.1): for every `N`,
as `x → +∞`, `√π x e^{x²} erfc x − ∑_{m<N} (−1)^m (½)_m x^{−2m} = O(x^{−2N})`. -/
theorem Real.isBigO_erfc_sub_sum (N : ℕ) :
    (fun x : ℝ => √π * x * Real.exp (x ^ 2) * Real.erfc x -
        ∑ m ∈ range N, (-1) ^ m * (ascPochhammer ℝ m).eval (1 / 2) / x ^ (2 * m))
      =O[atTop] fun x => (x ^ (2 * N))⁻¹ := by
  have hlim : Tendsto (fun x : ℝ => (x : ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ 3 * π / 4 - 3 * π / 4}) := by
    simpa only [sub_self] using tendsto_ofReal_atTop_cobounded_sector le_rfl
  have h := (Complex.isBigO_erfc_sub_sum (δ := 3 * π / 4) (by positivity) N).comp_tendsto hlim
  refine (isBigO_ofReal_left.1 (h.congr_left fun x => ?_)).congr' .rfl ?_
  · push_cast [Complex.erfc_ofReal, ascPochhammer_eval_ofReal, Function.comp_apply]
    rfl
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Function.comp_apply, Complex.norm_of_nonneg hx, Real.rpow_neg hx]
    norm_cast

end TauCeti
