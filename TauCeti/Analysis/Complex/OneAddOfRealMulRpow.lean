/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.NormSq

/-!
# Powers of the norm of `1 + t z` for small real `t`

For real `t` and a complex number `z` in the closed unit disc,
`‖1 + t z‖ ^ 2 = 1 + u` with `u = 2 t Re z + t ^ 2 ‖z‖ ^ 2`
(`Complex.norm_one_add_ofReal_mul_sq`), and `|u| ≤ 3 |t|` for `|t| ≤ 1`. So every real power
`‖1 + t z‖ ^ p = (1 + u) ^ (p / 2)` is its binomial series in `u` truncated after `K` terms, up to
`O(|t| ^ K)` uniformly in `z` (`Complex.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le`).
On the unit circle this expands the moments of `‖1 + t z‖ ^ p` for a random phase `z`.
-/

public section

namespace Complex

/-- **Uniform Taylor bound for powers of `‖1 + t z‖`.** For every real exponent `p` and order `K`,
`‖1 + t z‖ ^ p` is the binomial series of `(1 + u) ^ (p / 2)`, `u = 2 t Re z + t ^ 2 ‖z‖ ^ 2`,
truncated after `K` terms, up to `C |t| ^ K` for small real `t`, uniformly in `‖z‖ ≤ 1`. -/
theorem exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le (p : ℝ) (K : ℕ) :
    ∃ C δ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ z : ℂ, ‖z‖ ≤ 1 →
      |‖1 + (t : ℂ) * z‖ ^ p - ∑ k ∈ Finset.range K,
        Ring.choose (p / 2) k * (2 * t * z.re + t ^ 2 * ‖z‖ ^ 2) ^ k| ≤ C * |t| ^ K := by
  obtain ⟨A, ε, hε, hA⟩ := TauCeti.exists_abs_one_add_rpow_sub_sum_le (p / 2) K
  refine ⟨3 ^ K * |A|, min 1 (ε / 3), lt_min one_pos (div_pos hε three_pos), fun t ht z hz ↦ ?_⟩
  rw [lt_min_iff] at ht
  have hre : |z.re| ≤ 1 := (abs_re_le_norm z).trans hz
  set u := 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2 with hu
  have hu3 : |u| ≤ 3 * |t| := by
    have h₁ : |2 * t * z.re| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [abs_nonneg t, abs_nonneg z.re]
    have h₂ : |t ^ 2 * ‖z‖ ^ 2| ≤ |t| := by
      rw [abs_mul, abs_pow, abs_pow, abs_norm]
      have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      nlinarith [abs_nonneg t, ht.1, sq_nonneg ‖z‖, sq_nonneg |t|]
    linarith [abs_add_le (2 * t * z.re) (t ^ 2 * ‖z‖ ^ 2)]
  have hpow : ‖1 + (t : ℂ) * z‖ ^ p = (1 + u) ^ (p / 2) := by
    rw [hu, ← add_assoc, ← norm_one_add_ofReal_mul_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num [mul_div_cancel₀]
  rw [hpow]
  calc _ ≤ A * |u| ^ K := hA u (by linarith)
    _ ≤ |A| * (3 * |t|) ^ K := by gcongr; exact le_abs_self A
    _ = 3 ^ K * |A| * |t| ^ K := by ring

end Complex
