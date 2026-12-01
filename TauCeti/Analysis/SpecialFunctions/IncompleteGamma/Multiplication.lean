/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.Basic

/-!
# The multiplication theorem of the lower incomplete Gamma function

The multiplication theorem DLMF 8.15.1,
`γ(a, λx) = λ^a ∑ₖ γ(a + k, x) (1 − λ)ᵏ / k!`. It follows from its entire counterpart for
Tricomi's function `γ*` (`Complex.hasSum_tricomiIncompleteGamma_mul`), the Taylor expansion of
the entire function `γ*(a, ·)`, through `γ(a, z) = Γ(a) z^a γ*(a, z)`.

## Main results

* `Complex.hasSum_lowerIncompleteGamma_add_natCast_mul_pow`: the series without the factor
  `λ^a`, `∑ₖ γ(a + k, z) (1 − λ)ᵏ / k! = Γ(a) z^a γ*(a, λz)` for `a ∉ −ℕ` and complex `z`, `λ`;
* `Complex.summable_lowerIncompleteGamma_add_natCast_mul_pow`: that series converges for every
  complex `a`, `z` and `λ`;
* `Complex.hasSum_lowerIncompleteGamma_mul`: a formulation of **DLMF 8.15.1** with Mathlib's
  principal power, `γ(a, λz) = λ^a ∑ₖ γ(a + k, z) (1 − λ)ᵏ / k!` for `a ∉ −ℕ` and complex `λ`, `z`
  with `arg λ + arg z ∈ (−π, π]`;
* `Complex.hasSum_lowerIncompleteGamma_mul_ofReal`: the same for real `x ≥ 0` in place of `z` and
  every complex `λ`.

## Implementation notes

The multiplier `λ` of DLMF is the variable `t` here, since `λ` is reserved in Lean. DLMF
states 8.15.1 for `λ` in the slit plane and `x > 0`. The statements here use Mathlib's principal
power `Complex.cpow`, which takes the argument `π` on the negative reals and assigns `0 ^ a = 0`
for `a ≠ 0`. With it the identity holds whenever `(λz)^a = λ^a z^a`, which is the case when
`arg λ + arg z ∈ (−π, π]` (`Complex.mul_cpow`), in particular for every complex `λ` and real
`z = x ≥ 0`; the series converges for every `λ` because `γ*(a, ·)` is entire. At `λ = 0`, `z = 0`
or `x = 0` the values of both sides are those given by this convention for the power.

The hypothesis `a ∉ −ℕ` cannot be dropped: at `a = 0`, `x = 1` and `λ = 1/2` the left side is
`γ(0, 1/2)`, Mathlib's junk value `0` at a pole of `Γ`, while every term of the right side
`(1/2)^0 ∑ₖ γ(k, 1) (1/2)ᵏ / k!` is nonnegative and the terms with `k ≥ 1` are positive.

## References

* NIST Digital Library of Mathematical Functions, §8.15, <https://dlmf.nist.gov/8.15>.

The proof follows lean-DLMF's `lowerIncompleteGamma_multiplication_hasSum` (file
`DLMF/IncompleteGamma/IntegralTransforms.lean` of <https://github.com/bjbraams/lean-DLMF>), the
Taylor expansion of `γ*(a, ·)`, restated with principal powers in place of lean-DLMF's
logarithmic coordinates.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The series of DLMF 8.15.1 without the factor `t^a`:
`∑ₖ γ(a + k, z) (1 − t)ᵏ / k! = Γ(a) z^a γ*(a, tz)` for `a ∉ −ℕ` and every complex `z` and `t`,
including `t = 0`, where the sum is `Γ(a) z^a / Γ(a + 1)`. The power is Mathlib's principal power
`Complex.cpow`; at `z = 0` both sides are `0`, as `0 ^ a = 0` for `a ≠ 0`. -/
theorem hasSum_lowerIncompleteGamma_add_natCast_mul_pow {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (z t : ℂ) :
    HasSum (fun k : ℕ => lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k !)
      (Gamma a * z ^ a * tricomiIncompleteGamma a (t * z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_cpow (by simpa using ha 0)]
  refine ((hasSum_tricomiIncompleteGamma_mul a z t).mul_left (Gamma a * z ^ a)).congr_fun
    fun k => ?_
  rw [lowerIncompleteGamma_def, regularizedGamma_def,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul ha, cpow_add _ _ hz, cpow_natCast]
  ring

/-- The series `∑ₖ γ(a + k, z) (1 − t)ᵏ / k!` of DLMF 8.15.1 converges absolutely for every
complex `a`, `z` and `t`, also at the poles `a = −n`, where the terms with `k ≤ n` vanish. -/
theorem summable_lowerIncompleteGamma_add_natCast_mul_pow (a z t : ℂ) :
    Summable fun k : ℕ => lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k ! := by
  -- Shift the index past the poles, to the parameter `a + N` with positive real part.
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  have hre : 0 < (a + N).re := by
    rw [add_re, natCast_re]
    linarith
  rw [← summable_nat_add_iff N]
  have hs := summable_norm_iff.mpr
    (hasSum_lowerIncompleteGamma_add_natCast_mul_pow (ne_neg_natCast_of_re_pos hre) z t).summable
  refine (hs.mul_left ‖(1 - t) ^ N‖).of_norm_bounded fun k => ?_
  have hk : a + ((k + N : ℕ) : ℂ) = a + N + k := by push_cast; ring
  have hf : ((k ! : ℕ) : ℝ) ≤ ((k + N)! : ℕ) := by exact_mod_cast Nat.factorial_le (by omega)
  simp only [hk, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  -- Both sides are `‖1 - t‖ ^ N ‖γ(a + N + k, z)‖ ‖1 - t‖ ^ k` over a factorial.
  calc _ = ‖1 - t‖ ^ N * (‖lowerIncompleteGamma (a + N + k) z‖ * ‖1 - t‖ ^ k / ((k + N)! : ℕ)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) (by positivity)

/-- A formulation of **DLMF 8.15.1**, the multiplication theorem for the lower incomplete Gamma
function, with Mathlib's principal power: `γ(a, tz) = t^a ∑ₖ γ(a + k, z) (1 − t)ᵏ / k!` for
`a ∉ −ℕ` and complex `t` (DLMF's `λ`) and `z` with `arg t + arg z ∈ (−π, π]`, the condition under
which `(tz)^a = t^a z^a`. At `t = 0` or `z = 0` both sides take the values given by
`0 ^ a = 0` for `a ≠ 0`. -/
theorem hasSum_lowerIncompleteGamma_mul {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {z t : ℂ}
    (h : t.arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ => t ^ a * lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k !)
      (lowerIncompleteGamma a (t * z)) := by
  rw [lowerIncompleteGamma_def, regularizedGamma_def, mul_cpow h]
  convert (hasSum_lowerIncompleteGamma_add_natCast_mul_pow ha z t).mul_left (t ^ a) using 1
  · ext k
    ring
  · ring

/-- **DLMF 8.15.1** at a real argument: `γ(a, tx) = t^a ∑ₖ γ(a + k, x) (1 − t)ᵏ / k!` with the
principal power `t^a`, for `a ∉ −ℕ`, real `x ≥ 0` and every complex `t` (DLMF's `λ`). -/
theorem hasSum_lowerIncompleteGamma_mul_ofReal {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {x : ℝ}
    (hx : 0 ≤ x) (t : ℂ) :
    HasSum (fun k : ℕ => t ^ a * lowerIncompleteGamma (a + k) x * (1 - t) ^ k / k !)
      (lowerIncompleteGamma a (t * x)) :=
  hasSum_lowerIncompleteGamma_mul ha <| by
    rw [arg_ofReal_of_nonneg hx, add_zero]
    exact arg_mem_Ioc t

end Complex
