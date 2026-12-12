/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Matrix.DualBounds

/-!
# Exponential quadratic bounds from bilinear matrix tests

When a rational bilinear pairing factors as a scalar times a period, the exponential bounds
on the scalar and period combine to control the quadratic value after a complex field
automorphism. The scalar and period exponents are doubled, while the exponent under the
square root is counted only once.

This adapts the archimedean estimate of `New.Data.exists_lowerChain_integral_and_weylNormSq_le`
in [grh-lean's `New/Determinant/AuxiliaryForms/SpanningForms.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/

public section

open Real

namespace Matrix

/-- If a rational bilinear pairing is `c` times a period, then exponential bounds on `σ c`
and on the conjugated periods give a quadratic bound on `σ ∘ z`. Here `P` is represented
by `A` in the test metric `H`, and `G` is the induced metric on the values. The scalar and
period costs add before squaring; the input squared-length cost is paid only once. -/
theorem re_star_dotProduct_mulVec_comp_le_exp_of_period {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℚ) {G : Matrix n n ℂ} {H : Matrix m m ℂ} {A : Matrix m n ℂ}
    (hP : P.map (algebraMap ℚ ℂ) = H * A) (hG : G = Aᴴ * H * A)
    (σ : ℂ ≃+* ℂ) (z : n → ℂ) (period : (m → ℂ) → ℂ) {c : ℂ} {N C B : ℝ}
    (hc : ‖σ c‖ ≤ exp N)
    (hvalue : ∀ v, v ⬝ᵥ (P.map (algebraMap ℚ ℂ) *ᵥ z) = c * period v)
    (hperiod : ∀ v, ‖σ (period v)‖ ≤ exp C * sqrt (exp B) *
      sqrt (((σ ∘ v) ⬝ᵥ (H *ᵥ star (σ ∘ v))).re)) :
    (star (σ ∘ z) ⬝ᵥ (G *ᵥ (σ ∘ z))).re ≤ exp (2 * (N + C) + B) := by
  calc
    _ ≤ ((exp N * exp C) * sqrt (exp B)) ^ 2 := by
      refine P.re_star_dotProduct_mulVec_comp_le_of_forall_norm_map_dotProduct_le hP hG σ z
        fun v ↦ ?_
      rw [hvalue v, map_mul, norm_mul]
      simpa only [mul_assoc] using mul_le_mul hc (hperiod v) (norm_nonneg _) (exp_pos N).le
    _ = _ := by
      rw [mul_pow, sq_sqrt (exp_pos B).le]
      simp only [two_mul, exp_add, pow_two]

end Matrix
