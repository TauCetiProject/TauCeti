/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition

/-!
# Addition and duplication of `θ` and `σ` for a normalised pointed lattice

Let `(Λ, t, a₁)` be a normalised pointed lattice (`PeriodPair.IsNormalizedPointed`): `t` is a
point of order two, `g₂ = 12 ℘ (t)² - 4` and `a₁² = 12 ℘ (t)`. The first normalisation says that
the constant `3 ℘ (t)² - g₂ / 4 = ℘'' (t) / 2` of the addition formulas of the translated theta
function `θ = L.translatedTheta t` is `1`
(`PeriodPair.IsNormalizedPointed.three_mul_weierstrassP_sq_sub_g₂_div_four`), and the second turns
`12 ℘ (t)` into `a₁²`. So, with `σ = L.reducedSigma`, `c₀ = (T_t σ) (0)` and
`x (z) = ℘ (z + t) - ℘ (t)`:

* `c₀⁴ = 1` (`PeriodPair.IsNormalizedPointed.twistedTranslate_reducedSigma_zero_pow_four`);
* `σ (z)² = x (z) θ (z)²` for `z + t ∉ Λ`
  (`PeriodPair.IsNormalizedPointed.reducedSigma_sq_eq_mul_translatedTheta_sq`);
* `θ (z + w) θ (z - w) = θ (z)² θ (w)² - σ (z)² σ (w)²`
  (`PeriodPair.IsNormalizedPointed.translatedTheta_add_mul_translatedTheta_sub`);
* `θ (2 z) = θ (z)⁴ - σ (z)⁴` (`PeriodPair.IsNormalizedPointed.translatedTheta_two_mul`);
* `σ (2 z)² = θ (z)² σ (z)² (4 θ (z)⁴ + a₁² θ (z)² σ (z)² + 4 σ (z)⁴)`
  (`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul_sq`);
* `σ (2 z) = ℘' (z + t) θ (z)⁴` (`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul`), that is
  `σ (2 z) = x' (z) θ (z)⁴` for `z + t ∉ Λ`
  (`PeriodPair.IsNormalizedPointed.reducedSigma_two_mul_eq_deriv_translatedX_mul`).

The formulas for `θ (2 z)` and `σ (2 z)²` say that doubling maps `(θ (z)², σ (z)²)` to
`(θ (2 z)², σ (2 z)²)` through the binary quartic forms
`((w₀² - w₁²)², w₀ w₁ (4 w₀² + a₁² w₀ w₁ + 4 w₁²))`, the homogenised duplication formulas of the
curve `y² + a₁ x y = x³ + x`.

## References

* The statements follow `New.CMLattice.twistedTranslate_t_sigma_zero_pow_four`,
  `New.CMLattice.theta_add_mul_theta_sub`, `New.CMLattice.theta_two_mul`,
  `New.CMLattice.sigma_two_mul_sq` and `New.CMLattice.sigma_two_mul_eq` in
  `Lib/CM/Sigma/ThetaSections.lean` and `Lib/CM/Integrality/Doubling.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

namespace PeriodPair

namespace IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ}

/-- For a normalised pointed lattice, `c₀ = (T_t σ) (0)` satisfies `c₀⁴ = 1`. -/
theorem twistedTranslate_reducedSigma_zero_pow_four (h : L.IsNormalizedPointed t a₁) :
    (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma 0 ^ 4 = 1 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one h.notMem h.two_mul_mem

/-- For a normalised pointed lattice, `σ (z)² = (℘ (z + t) - ℘ (t)) θ (z)²` for `z + t ∉ Λ`. -/
theorem reducedSigma_sq_eq_mul_translatedTheta_sq (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.reducedSigma z ^ 2 = (℘[L] (z + t) - ℘[L] t) * L.translatedTheta t z ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    (L.weierstrassP_add_sub_mul_translatedTheta_sq h.notMem h.two_mul_mem hzt).symm

/-- **Addition formula** for a normalised pointed lattice:
`θ (z + w) θ (z - w) = θ (z)² θ (w)² - σ (z)² σ (w)²`. -/
theorem translatedTheta_add_mul_translatedTheta_sub (h : L.IsNormalizedPointed t a₁) (z w : ℂ) :
    L.translatedTheta t (z + w) * L.translatedTheta t (z - w) =
      L.translatedTheta t z ^ 2 * L.translatedTheta t w ^ 2 -
        L.reducedSigma z ^ 2 * L.reducedSigma w ^ 2 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four, mul_assoc] using
    L.translatedTheta_add_mul_translatedTheta_sub h.notMem h.two_mul_mem z w

/-- **Duplication formula for `θ`** for a normalised pointed lattice:
`θ (2 z) = θ (z)⁴ - σ (z)⁴`. -/
theorem translatedTheta_two_mul (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.translatedTheta t (2 * z) = L.translatedTheta t z ^ 4 - L.reducedSigma z ^ 4 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.translatedTheta_two_mul h.notMem h.two_mul_mem z

/-- **Duplication formula for `σ`** for a normalised pointed lattice:
`σ (2 z)² = θ (z)² σ (z)² (4 θ (z)⁴ + a₁² θ (z)² σ (z)² + 4 σ (z)⁴)`. -/
theorem reducedSigma_two_mul_sq (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.reducedSigma (2 * z) ^ 2 =
      L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 *
        (4 * L.translatedTheta t z ^ 4 + a₁ ^ 2 * L.translatedTheta t z ^ 2 * L.reducedSigma z ^ 2 +
          4 * L.reducedSigma z ^ 4) := by
  rw [L.reducedSigma_two_mul_sq h.notMem h.two_mul_mem z,
    h.three_mul_weierstrassP_sq_sub_g₂_div_four, h.a₁_sq]
  ring

/-- **Duplication formula for `σ`** for a normalised pointed lattice:
`σ (2 z) = ℘' (z + t) θ (z)⁴` for every `z`. -/
theorem reducedSigma_two_mul (h : L.IsNormalizedPointed t a₁) (z : ℂ) :
    L.reducedSigma (2 * z) = ℘'[L] (z + t) * L.translatedTheta t z ^ 4 := by
  simpa [h.three_mul_weierstrassP_sq_sub_g₂_div_four] using
    L.mul_reducedSigma_two_mul h.notMem h.two_mul_mem z

/-- **Duplication formula for `σ` through `x'`** for a normalised pointed lattice:
`σ (2 z) = x' (z) θ (z)⁴` for `z ∉ t + Λ`, where `x (z) = ℘ (z + t) - ℘ (t)`. -/
theorem reducedSigma_two_mul_eq_deriv_translatedX_mul (h : L.IsNormalizedPointed t a₁) {z : ℂ}
    (hzt : z + t ∉ L.lattice) :
    L.reducedSigma (2 * z) = deriv (L.translatedX t) z * L.translatedTheta t z ^ 4 := by
  have hx : L.translatedX t = fun w ↦ ℘[L] (w + t) - ℘[L] t := funext (L.translatedX_apply t)
  rw [h.reducedSigma_two_mul, hx, (L.hasDerivAt_weierstrassP_add_sub hzt).deriv]

end IsNormalizedPointed

end PeriodPair
