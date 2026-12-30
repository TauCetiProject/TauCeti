/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real.WeightedProduct

/-!
# Finite `Lᵖ` norms of vectors with power weights

For a family `σ` over `ℝ` or `ℂ` and exponents with `1/p = 1/r + 1/q`, the vectors
`x = (|σᵢ|^(r/q) eᵢ)ᵢ` with `|eᵢ| ≤ 1` give lower bounds for the norm of the multiplication by `σ`
from `ℓ^q` to `ℓ^p`. The norms of `x` and `σ x` are controlled by the weighted sum
`∑ᵢ |σᵢ|^r |eᵢ|^p`.

## Main results

* `PiLp.norm_toLp_mul_weight_mul`: the norm of `σ x` in `ℓ^p` is the `p`-th root of this sum.
* `PiLp.norm_toLp_weight_mul_le`: if `|eᵢ| ≤ 1` and `p ≤ q`, the norm of `x` in `ℓ^q` is at most its
  `q`-th root.
-/

public section

open Finset
open scoped ENNReal
open WithLp (toLp)

namespace PiLp

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The norm of `(σᵢ |σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^p`, for `1/p = 1/r + 1/q`. -/
theorem norm_toLp_mul_weight_mul {p q r : ℝ≥0∞} (hR : 0 < r.toReal)
    (hinv : p.toReal⁻¹ = r.toReal⁻¹ + q.toReal⁻¹) (σ e : ι → 𝕜) :
    ‖toLp p fun i ↦ σ i * (((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i)‖ =
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  have hP : 0 < p.toReal := by
    rw [← inv_pos, hinv]
    exact add_pos_of_pos_of_nonneg (inv_pos.2 hR) (by positivity)
  rw [norm_eq_sum hP, one_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact Real.mul_rpow_mul_rpow_of_inv_eq_add (P := p.toReal) hR hinv
    (by positivity) (norm_nonneg _) (norm_nonneg _)

/-- The norm of `(|σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^q`, for `|eᵢ| ≤ 1` and `p ≤ q`. -/
theorem norm_toLp_weight_mul_le {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hpq : p ≤ q)
    (σ : ι → 𝕜) {e : ι → 𝕜} (he : ∀ i, ‖e i‖ ≤ 1) :
    ‖toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i‖ ≤
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ q.toReal⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa [norm_eq_ciSup] using Real.iSup_le he zero_le_one
  have hpq' := ENNReal.toReal_mono hq hpq
  have hQ : 0 < q.toReal := hP.trans_le hpq'
  rw [norm_eq_sum hQ, one_div]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
    (by positivity)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel_right₀ hQ.ne']
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (he i) hP.le hpq'

end PiLp
