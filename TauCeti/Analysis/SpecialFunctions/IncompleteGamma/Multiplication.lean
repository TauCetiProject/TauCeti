/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import Mathlib.Analysis.Normed.Module.FiniteDimension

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
* `Complex.hasSum_lowerIncompleteGamma_mul`: **DLMF 8.15.1**,
  `γ(a, λx) = λ^a ∑ₖ γ(a + k, x) (1 − λ)ᵏ / k!` with the principal power, for `a ∉ −ℕ`,
  real `x ≥ 0` and every complex `λ`.

## Implementation notes

The multiplier `λ` of DLMF is the variable `t` here, since `λ` is reserved in Lean. DLMF
states 8.15.1 for `λ` in the slit plane and `x > 0`. With the principal power the identity holds
for every complex `λ` and every `x ≥ 0`, since `(λx)^a = λ^a x^a` for real `x ≥ 0`; the series
converges for every `λ` because `γ*(a, ·)` is entire. The hypothesis `a ∉ −ℕ` cannot be dropped:
at `a = −n` the left side is Mathlib's junk value `0`, while the terms with `k > n` on the right
are not.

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
including `t = 0`, where the sum is `Γ(a) z^a / Γ(a + 1)`. -/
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

/-- The series `∑ₖ γ(a + k, z) (1 − t)ᵏ / k!` of DLMF 8.15.1 converges for every complex `a`, `z`
and `t`. At the poles `a ∈ −ℕ` the first terms vanish and the tail is the series at a shifted,
regular parameter. -/
theorem summable_lowerIncompleteGamma_add_natCast_mul_pow (a z t : ℂ) :
    Summable fun k : ℕ => lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k ! := by
  -- shift the index past the poles, to `b = a + N` with `0 < b.re`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m : ℕ, a + N ≠ -m := ⟨⌈-a.re⌉₊ + 1, fun m h => by
    have h' := congrArg re h
    simp only [add_re, natCast_re, neg_re] at h'
    push_cast at h'
    linarith [Nat.le_ceil (-a.re), (m.cast_nonneg : (0 : ℝ) ≤ m)]⟩
  rw [← summable_nat_add_iff N]
  have hs := summable_norm_iff.mpr
    (hasSum_lowerIncompleteGamma_add_natCast_mul_pow hN z t).summable
  refine (hs.mul_left ‖(1 - t) ^ N‖).of_norm_bounded fun k => ?_
  have hk : a + ((k + N : ℕ) : ℂ) = a + N + k := by push_cast; ring
  have hf : ((k ! : ℕ) : ℝ) ≤ ((k + N)! : ℕ) := by exact_mod_cast Nat.factorial_le (by omega)
  rw [hk, pow_add, ← mul_assoc, norm_div, norm_mul _ ((1 - t) ^ N), norm_div,
    Complex.norm_natCast, Complex.norm_natCast, mul_comm _ ‖(1 - t) ^ N‖, mul_div_assoc]
  gcongr

/-- **DLMF 8.15.1**, the multiplication theorem for the lower incomplete Gamma function:
`γ(a, tx) = t^a ∑ₖ γ(a + k, x) (1 − t)ᵏ / k!` with the principal power `t^a`, for `a ∉ −ℕ`,
real `x ≥ 0` and every complex `t` (DLMF's `λ`). -/
theorem hasSum_lowerIncompleteGamma_mul {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {x : ℝ} (hx : 0 ≤ x)
    (t : ℂ) :
    HasSum (fun k : ℕ => t ^ a * lowerIncompleteGamma (a + k) x * (1 - t) ^ k / k !)
      (lowerIncompleteGamma a (t * x)) := by
  have hp : (t * x) ^ a = t ^ a * (x : ℂ) ^ a := by
    rw [mul_comm, ofReal_mul_cpow hx, mul_comm]
  rw [lowerIncompleteGamma_def, regularizedGamma_def, hp]
  convert (hasSum_lowerIncompleteGamma_add_natCast_mul_pow ha x t).mul_left (t ^ a) using 1
  · ext k
    ring
  · ring

end Complex
