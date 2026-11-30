/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Ordinary.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Pochhammer

/-!
# Norm bounds for the denominator-one ordinary hypergeometric series

Uniform multichoose and norm-`1` estimates on the denominator-one hypergeometric coefficients
`(a)ₙ (b)ₙ / (n!)²` and on `₂F₁(a, b; 1; x)` inside the open unit disc `‖x‖ < 1`.

## Main statements

* `TauCeti.norm_ordinaryHypergeometricCoefficient_one_le`:
  `‖ordinaryHypergeometricCoefficient a b 1 n‖ ≤ Ring.multichoose R₁ n * Ring.multichoose R₂ n`
  for `‖a‖ ≤ R₁` and `‖b‖ ≤ R₂`.
* `TauCeti.norm_ordinaryHypergeometricCoefficient_one_le_one`:
  `‖ordinaryHypergeometricCoefficient a b 1 n‖ ≤ 1` for `‖a‖ ≤ 1` and `‖b‖ ≤ 1`.
* `TauCeti.norm_ordinaryHypergeometric_one_le`:
  `‖₂F₁ a b 1 x‖ ≤ (1 - ‖x‖)⁻¹` for `‖a‖ ≤ 1`, `‖b‖ ≤ 1`, and `‖x‖ < 1`.
-/

public section

namespace TauCeti

/-- Over `ℝ` or `ℂ`, if `‖a‖ ≤ R₁` and `‖b‖ ≤ R₂`, then the denominator-one hypergeometric
coefficient `(a)ₙ (b)ₙ / (n!)²` has norm at most `Ring.multichoose R₁ n * Ring.multichoose R₂ n`. -/
theorem norm_ordinaryHypergeometricCoefficient_one_le {𝕂 : Type*} [RCLike 𝕂]
    {a b : 𝕂} {R₁ R₂ : ℝ} (ha : ‖a‖ ≤ R₁) (hb : ‖b‖ ≤ R₂) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient a b 1 n‖ ≤
      Ring.multichoose R₁ n * Ring.multichoose R₂ n := by
  rw [ordinaryHypergeometricCoefficient_one_eq_multichoose_mul, norm_mul]
  have h1 := norm_multichoose_le_of_norm_le ha n
  exact mul_le_mul h1 (norm_multichoose_le_of_norm_le hb n)
    (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- Over `ℝ` or `ℂ`, if `‖a‖ ≤ 1` and `‖b‖ ≤ 1`, then the denominator-one hypergeometric
coefficient `(a)ₙ (b)ₙ / (n!)²` has norm at most `1`. -/
theorem norm_ordinaryHypergeometricCoefficient_one_le_one {𝕂 : Type*} [RCLike 𝕂]
    {a b : 𝕂} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient a b 1 n‖ ≤ 1 := by
  simpa only [Ring.multichoose_one, mul_one] using
    norm_ordinaryHypergeometricCoefficient_one_le ha hb n

/-- Over `ℝ` or `ℂ`, if `‖a‖ ≤ 1`, `‖b‖ ≤ 1`, and `‖x‖ < 1`, then
`‖₂F₁(a, b; 1; x)‖ ≤ (1 - ‖x‖)⁻¹`. -/
theorem norm_ordinaryHypergeometric_one_le {𝕜 : Type*} [RCLike 𝕜] {a b x : 𝕜}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ < 1) :
    ‖₂F₁ a b 1 x‖ ≤ (1 - ‖x‖)⁻¹ := by
  have hs := hasSum_ordinaryHypergeometric a b 1 hx
  have hgeom : HasSum (fun n : ℕ ↦ ‖x‖ ^ n) (1 - ‖x‖)⁻¹ :=
    hasSum_geometric_of_lt_one (norm_nonneg x) hx
  have hle : ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient a b 1 n • x ^ n‖ ≤ ‖x‖ ^ n := fun n ↦ by
    rw [smul_eq_mul, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) n)
      (norm_ordinaryHypergeometricCoefficient_one_le_one ha hb n)
  have hnsum : Summable fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b 1 n • x ^ n‖ :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [← hs.tsum_eq, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hle hgeom.summable)

end TauCeti
