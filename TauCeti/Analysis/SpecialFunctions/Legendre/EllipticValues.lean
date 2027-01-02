/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Contiguous
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Legendre functions of degree `±1/2` and complete elliptic integrals

The Ferrers function `ferrersP ν 0` and the Legendre function `P_ν = associatedLegendreP ν 0` of the
first kind, of order `0` and degree `ν = ±1/2`, are complete elliptic integrals:

* `ferrersP (1/2) 0 (cos θ) = (2/π) (2 E(sin (θ/2)) - K(sin (θ/2)))`,
* `ferrersP (-1/2) 0 (cos θ) = (2/π) K(sin (θ/2))`,
* `P_{1/2}(cosh ξ) = (2/π) e^{ξ/2} E(√(1 - e^{-2ξ}))`,
* `P_{-1/2}(cosh ξ) = 2 / (π cosh (ξ/2)) · K(tanh (ξ/2))`.

`K` and `E` are `TauCeti.Real.legendreK` and `TauCeti.Real.legendreEc`; their argument is the
modulus `k`, not the parameter `k²`.

## Main results

* `Complex.regularizedGaussHypergeometric_sq_eq_legendreK` and
  `Complex.regularizedGaussHypergeometric_sq_eq_legendreEc`: `𝐅(1/2, 1/2; 1; k²) = (2/π) K(k)` and
  `𝐅(-1/2, 1/2; 1; k²) = (2/π) E(k)` for the principal branch `𝐅`.
* `Complex.ferrersP_half_cos`, `Complex.ferrersP_neg_half_cos`: DLMF 14.5.20 and 14.5.21.
* `Complex.associatedLegendreP_half_cosh`, `Complex.associatedLegendreP_neg_half_cosh`: DLMF 14.5.24
  and 14.5.25.
* `Complex.associatedLegendreP_half_cosh_eq_legendreEc_sub_legendreK`: `P_{1/2}(cosh ξ)` through
  both integrals at the modulus `tanh (ξ/2)`, for every real `ξ`.

## Proof

By definition the functions are `𝐅(ν + 1, -ν; 1; w)` with `w = sin² (θ/2)` and `w = -sinh² (ξ/2)`.
For `ν = 1/2` a contiguous relation expresses `𝐅(3/2, -1/2; 1; w)` through `𝐅(±1/2, 1/2; 1; w)`.
Pfaff's transformation takes `w = -sinh² (ξ/2)` to `tanh² (ξ/2)`. This gives `P_{1/2}(cosh ξ)`
through both integrals at the modulus `tanh (ξ/2)`, and Landen's transformation of `E` turns the
combination into a single `E`.

## References

* N. N. Lebedev, *Special Functions and Their Applications*, §7.10, (7.10.10)–(7.10.12), p. 188.
* [NIST Digital Library of Mathematical Functions](https://dlmf.nist.gov/14.5.v), §14.5(v).
-/

public section

open TauCeti.Real (legendreK legendreEc)
open scoped Real

namespace Complex

/-! ### The hypergeometric functions at a squared modulus -/

private theorem regularizedGaussHypergeometric_one_ofReal (a b : ℝ) {x : ℝ} (hx : |x| < 1) :
    regularizedGaussHypergeometric a b 1 x = (₂F₁ a b 1 x : ℝ) := by
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (by simpa using hx),
    ofReal_ordinaryHypergeometric, ofReal_one,
    ← Gamma_mul_regularizedGaussHGFun (ne_neg_natCast_of_re_pos (by simp)), Gamma_one, one_mul]

/-- **The first complete elliptic integral** as a principal hypergeometric function:
`𝐅(1/2, 1/2; 1; k²) = (2/π) K(k)` for `k² < 1`. -/
theorem regularizedGaussHypergeometric_sq_eq_legendreK {k : ℝ} (hk : k ^ 2 < 1) :
    regularizedGaussHypergeometric (1 / 2) (1 / 2) 1 ((k : ℂ) ^ 2) =
      (2 / π * legendreK k : ℝ) := by
  have h := regularizedGaussHypergeometric_one_ofReal (1 / 2) (1 / 2)
    (by rwa [abs_of_nonneg (sq_nonneg k)])
  push_cast at h
  rw [h, TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk, ← mul_assoc,
    div_mul_div_cancel₀ Real.pi_ne_zero, div_self two_ne_zero, one_mul]
  norm_num

/-- **The second complete elliptic integral** as a principal hypergeometric function:
`𝐅(-1/2, 1/2; 1; k²) = (2/π) E(k)` for `k² < 1`. -/
theorem regularizedGaussHypergeometric_sq_eq_legendreEc {k : ℝ} (hk : k ^ 2 < 1) :
    regularizedGaussHypergeometric (-1 / 2) (1 / 2) 1 ((k : ℂ) ^ 2) =
      (2 / π * legendreEc k : ℝ) := by
  have h := regularizedGaussHypergeometric_one_ofReal (-1 / 2) (1 / 2)
    (by rwa [abs_of_nonneg (sq_nonneg k)])
  push_cast at h
  rw [h, TauCeti.Real.legendreEc_eq_ordinaryHypergeometric hk, ← mul_assoc,
    div_mul_div_cancel₀ Real.pi_ne_zero, div_self two_ne_zero, one_mul]
  norm_num

/-- The contiguous relation that expresses degree `1/2` through the two elliptic integrals. -/
private theorem regularizedGaussHypergeometric_three_halves (z : ℂ) :
    regularizedGaussHypergeometric (1 / 2 + 1) (-(1 / 2)) 1 z =
      2 * regularizedGaussHypergeometric (-1 / 2) (1 / 2) 1 z -
        regularizedGaussHypergeometric (1 / 2) (1 / 2) 1 z := by
  have h := regularizedGaussHypergeometric_contiguous_15_5_12 (1 / 2) (-(1 / 2)) 1 z
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num] at h
  rw [regularizedGaussHypergeometric_comm (-1 / 2), neg_div]
  linear_combination 2 * h

/-! ### Ferrers functions -/

private theorem sin_half_sq_lt_one {θ : ℝ} (hθ : Real.cos θ ≠ -1) : Real.sin (θ / 2) ^ 2 < 1 :=
  (Real.sin_sq_le_one _).lt_of_ne fun h ↦ hθ <| by linarith [TauCeti.sin_half_sq θ]

private theorem ferrersP_zero_cos (ν : ℂ) (θ : ℝ) :
    ferrersP ν 0 (Real.cos θ) =
      regularizedGaussHypergeometric (ν + 1) (-ν) 1 ((Real.sin (θ / 2) : ℂ) ^ 2) := by
  have h : (1 - (Real.cos θ : ℂ)) / 2 = (Real.sin (θ / 2) : ℂ) ^ 2 := by
    rw [← ofReal_pow, TauCeti.sin_half_sq]
    norm_num
  rw [ferrersP_def, zero_div, cpow_zero, one_mul, sub_zero, h]

/-- **The Ferrers function of degree `1/2`** (DLMF 14.5.20): for `cos θ ≠ -1`,
`ferrersP (1/2) 0 (cos θ) = (2/π) (2 E(sin (θ/2)) - K(sin (θ/2)))`. -/
theorem ferrersP_half_cos {θ : ℝ} (hθ : Real.cos θ ≠ -1) :
    ferrersP (1 / 2) 0 (Real.cos θ) =
      (2 / π * (2 * legendreEc (Real.sin (θ / 2)) - legendreK (Real.sin (θ / 2))) : ℝ) := by
  have hk := sin_half_sq_lt_one hθ
  rw [ferrersP_zero_cos, regularizedGaussHypergeometric_three_halves,
    regularizedGaussHypergeometric_sq_eq_legendreK hk,
    regularizedGaussHypergeometric_sq_eq_legendreEc hk]
  push_cast
  ring

/-- **The Ferrers function of degree `-1/2`** (DLMF 14.5.21):
`ferrersP (-1/2) 0 (cos θ) = (2/π) K(sin (θ/2))`. At `cos θ = -1`, where the function is singular,
both sides have the value `0`. -/
theorem ferrersP_neg_half_cos (θ : ℝ) :
    ferrersP (-1 / 2) 0 (Real.cos θ) = (2 / π * legendreK (Real.sin (θ / 2)) : ℝ) := by
  by_cases hθ : Real.cos θ = -1
  · have hs : Real.sin (θ / 2) ^ 2 = 1 := by linarith [TauCeti.sin_half_sq θ]
    have hK : legendreK (Real.sin (θ / 2)) = 0 := by
      rcases sq_eq_one_iff.1 hs with h | h <;> simp [h]
    rw [hK, mul_zero, ofReal_zero, ferrersP_def,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane (by simp [hθ]), mul_zero]
  · rw [ferrersP_zero_cos, ← regularizedGaussHypergeometric_sq_eq_legendreK (sin_half_sq_lt_one hθ)]
    norm_num

/-! ### Associated Legendre functions -/

private theorem associatedLegendreP_zero_cosh (ν : ℂ) (ξ : ℝ) :
    associatedLegendreP ν 0 (Real.cosh ξ) =
      regularizedGaussHypergeometric (ν + 1) (-ν) 1 (-(Real.sinh (ξ / 2) : ℂ) ^ 2) := by
  rw [associatedLegendreP_cosh, zero_div, cpow_zero, one_mul, sub_zero]

/-- **The Legendre function of degree `-1/2`** (DLMF 14.5.25): for every real
`ξ`, `P_{-1/2}(cosh ξ) = 2 / (π cosh (ξ/2)) · K(tanh (ξ/2))`. -/
theorem associatedLegendreP_neg_half_cosh (ξ : ℝ) :
    associatedLegendreP (-1 / 2) 0 (Real.cosh ξ) =
      (2 / (π * Real.cosh (ξ / 2)) * legendreK (Real.tanh (ξ / 2)) : ℝ) := by
  rw [associatedLegendreP_zero_cosh, show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
    show -(-1 / 2 : ℂ) = 1 / 2 by norm_num, regularizedGaussHypergeometric_neg_sinh_sq,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, show -2 * (1 / 2 : ℂ) = -1 by norm_num, cpow_neg_one,
    regularizedGaussHypergeometric_sq_eq_legendreK (Real.tanh_sq_lt_one _)]
  push_cast
  ring

/-- `P_{1/2}(cosh ξ)` through both complete elliptic integrals at the modulus `tanh (ξ/2)`: for
every real `ξ`,
`P_{1/2}(cosh ξ) = (2/π) (2 cosh (ξ/2) E(tanh (ξ/2)) - K(tanh (ξ/2)) / cosh (ξ/2))`. -/
theorem associatedLegendreP_half_cosh_eq_legendreEc_sub_legendreK (ξ : ℝ) :
    associatedLegendreP (1 / 2) 0 (Real.cosh ξ) =
      (2 / π * (2 * Real.cosh (ξ / 2) * legendreEc (Real.tanh (ξ / 2)) -
        legendreK (Real.tanh (ξ / 2)) / Real.cosh (ξ / 2)) : ℝ) := by
  rw [associatedLegendreP_zero_cosh, regularizedGaussHypergeometric_three_halves,
    regularizedGaussHypergeometric_neg_sinh_sq, regularizedGaussHypergeometric_neg_sinh_sq,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, show -2 * (1 / 2 : ℂ) = -1 by norm_num,
    show -2 * (-1 / 2 : ℂ) = 1 by norm_num, cpow_neg_one, cpow_one,
    regularizedGaussHypergeometric_sq_eq_legendreK (Real.tanh_sq_lt_one _),
    regularizedGaussHypergeometric_sq_eq_legendreEc (Real.tanh_sq_lt_one _)]
  push_cast
  ring

/-- **The Legendre function of degree `1/2`** (DLMF 14.5.24): for `0 ≤ ξ`,
`P_{1/2}(cosh ξ) = (2/π) e^{ξ/2} E(√(1 - e^{-2ξ}))`. -/
theorem associatedLegendreP_half_cosh {ξ : ℝ} (hξ : 0 ≤ ξ) :
    associatedLegendreP (1 / 2) 0 (Real.cosh ξ) =
      (2 / π * Real.exp (ξ / 2) * legendreEc √(1 - Real.exp (-2 * ξ)) : ℝ) := by
  set c := Real.cosh (ξ / 2) with hc
  set s := Real.sinh (ξ / 2)
  have hc0 : 0 < c := Real.cosh_pos _
  have hs0 : 0 ≤ s := Real.sinh_nonneg_iff.2 (by positivity)
  have hcs : c ^ 2 = s ^ 2 + 1 := Real.cosh_sq _
  have hexp : Real.exp (ξ / 2) = c + s := (Real.cosh_add_sinh _).symm
  have ht : Real.tanh (ξ / 2) = s / c := Real.tanh_eq_sinh_div_cosh _
  -- The modulus is the Landen transform of `tanh (ξ/2)`.
  have hmod : √(1 - Real.exp (-2 * ξ)) = 2 * √(s / c) / (1 + s / c) := by
    have hinv : Real.exp (-2 * ξ) = ((c + s) ^ 4)⁻¹ := by
      rw [← hexp, ← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * √(s / c) / (1 + s / c)), hinv]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linear_combination (c ^ 2 - s ^ 2 + 1) * hcs
  rw [associatedLegendreP_half_cosh_eq_legendreEc_sub_legendreK, ← hc, hmod, ht,
    TauCeti.Real.legendreEc_two_mul_sqrt_div_one_add (by positivity)
      ((div_lt_one hc0).2 (by nlinarith)), hexp]
  congr 1
  field_simp
  rw [hcs]
  ring

end Complex
