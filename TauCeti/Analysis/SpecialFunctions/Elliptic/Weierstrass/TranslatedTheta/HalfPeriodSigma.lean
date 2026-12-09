/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition

/-!
# Weierstrass's sigma function at a half-period

Let `Λ` be the lattice of a period pair `L`, of area `A`, with Weierstrass sigma function `σ_W`,
zeta function `ζ_W` and sigma correction `s₂`. For `t ∈ ℂ`, Weierstrass's function at `t` is
`σ_{W,t} (z) = exp (-ζ_W (t) z) σ_W (z + t) / σ_W (t)` (`PeriodPair.halfPeriodSigma`, with its
basic properties in `Weierstrass/Sigma.lean`); at the three half-periods of a lattice these are
the classical functions `σ₁`, `σ₂`, `σ₃`.

At a half-period `t` (`2 t ∈ Λ`), `ζ_W (t) = s₂ t + (π / A) conj(t)`
(`PeriodPair.weierstrassZeta_eq_of_two_mul_mem`). Inserting this and the definition
`σ (z) = σ_W (z) exp (-s₂ z² / 2)` of the reduced sigma function in that of the translated theta
function gives `θ (z) = σ_{W,t} (z) exp (-s₂ z² / 2)`
(`PeriodPair.translatedTheta_eq_halfPeriodSigma_mul`). The factor `exp (-s₂ z² / 2)` has no
zeros, and it contributes the same factor to both sides of each identity between `θ` and `σ` at
a half-period. Cancelling it gives the classical identities at a point `t` of order two
(`t ∉ Λ`, `2 t ∈ Λ`), with `e = ℘ (t)` and `c = 3 e² - g₂ / 4`:

* `σ_{W,t}` is even (`PeriodPair.halfPeriodSigma_even`);
* `σ_{W,t} (z)² = (℘ (z) - e) σ_W (z)²` for `z ∉ Λ` (`PeriodPair.halfPeriodSigma_sq`) and
  `(℘ (z + t) - e) σ_{W,t} (z)² = c σ_W (z)²` for `z + t ∉ Λ`
  (`PeriodPair.weierstrassP_add_sub_mul_halfPeriodSigma_sq`);
* the addition formula
  `σ_{W,t} (z + w) σ_{W,t} (z - w) = σ_{W,t} (z)² σ_{W,t} (w)² - c σ_W (z)² σ_W (w)²`
  (`PeriodPair.halfPeriodSigma_add_mul_halfPeriodSigma_sub`) and the duplication formula
  `σ_{W,t} (2 z) = σ_{W,t} (z)⁴ - c σ_W (z)⁴` (`PeriodPair.halfPeriodSigma_two_mul`).

## Main results

* `PeriodPair.translatedTheta_eq_halfPeriodSigma_mul`: `θ (z) = σ_{W,t} (z) exp (-s₂ z² / 2)` for
  `2 t ∈ Λ`.
* `PeriodPair.halfPeriodSigma_sq`, `PeriodPair.halfPeriodSigma_add_mul_halfPeriodSigma_sub`,
  `PeriodPair.halfPeriodSigma_two_mul`: the classical identities at a half-period `t ∉ Λ`.

## References

* NIST Digital Library of Mathematical Functions, §23.2(ii) (the functions `σ_j`) and §23.10
  (their addition and duplication formulas).
* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, §20.421.
* The theta function `θ` compared here with `σ_{W,t}` is that of a lattice with a point of order
  two in the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, which does not use `σ_{W,t}`.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair) {t : ℂ}

/-- **The translated theta function at a half-period.** For `2 t ∈ Λ`,
`θ (z) = σ_{W,t} (z) exp (-s₂ z² / 2)`. -/
theorem translatedTheta_eq_halfPeriodSigma_mul (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.translatedTheta t z =
      L.halfPeriodSigma t z * exp (-(L.sigmaCorrection * z ^ 2 / 2)) := by
  -- the reduced sigma function contributes `exp (-s₂ (z + t)² / 2 + s₂ t² / 2)`, and with
  -- `weierstrassZeta_eq_of_two_mul_mem` the exponents add up to `-ζ_W (t) z - s₂ z² / 2`
  have hexp : exp (-(ZLattice.sigmaSignData L.lattice).form t z) *
      (exp (-(L.sigmaCorrection * (z + t) ^ 2 / 2)) / exp (-(L.sigmaCorrection * t ^ 2 / 2))) =
      exp (-(L.weierstrassZeta t * z)) * exp (-(L.sigmaCorrection * z ^ 2 / 2)) := by
    rw [← exp_sub, ← exp_add, ← exp_add, ZLattice.form_sigmaSignData_apply,
      L.weierstrassZeta_eq_of_two_mul_mem h2t]
    congr 1
    push_cast
    ring
  rw [translatedTheta_def, reducedSigma_def, reducedSigma_def, halfPeriodSigma_def,
    mul_div_mul_comm]
  linear_combination (L.weierstrassSigma (z + t) / L.weierstrassSigma t) * hexp

/-- At a half-period, `σ_{W,t}` is even. -/
theorem halfPeriodSigma_even (h2t : 2 * t ∈ L.lattice) : (L.halfPeriodSigma t).Even := by
  intro z
  have h := L.translatedTheta_even h2t z
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.translatedTheta_eq_halfPeriodSigma_mul h2t,
    neg_sq] at h
  exact mul_right_cancel₀ (exp_ne_zero _) h

/-- **`σ_{W,t}² = (℘ - ℘ (t)) σ_W²`.** At a half-period `t ∉ Λ`,
`σ_{W,t} (z)² = (℘ (z) - ℘ (t)) σ_W (z)²` for every `z ∉ Λ`. -/
theorem halfPeriodSigma_sq (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.halfPeriodSigma t z ^ 2 = (℘[L] z - ℘[L] t) * L.weierstrassSigma z ^ 2 := by
  have h := L.translatedTheta_sq ht h2t hz
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (-(L.sigmaCorrection * z ^ 2 / 2)))) ?_
  linear_combination h

/-- **`(℘ (z + t) - ℘ (t)) σ_{W,t}² = (3 ℘ (t)² - g₂ / 4) σ_W²`.** At a half-period `t ∉ Λ`,
`(℘ (z + t) - ℘ (t)) σ_{W,t} (z)² = (3 ℘ (t)² - g₂ / 4) σ_W (z)²` for every `z` with
`z + t ∉ Λ`. -/
theorem weierstrassP_add_sub_mul_halfPeriodSigma_sq (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) {z : ℂ} (hzt : z + t ∉ L.lattice) :
    (℘[L] (z + t) - ℘[L] t) * L.halfPeriodSigma t z ^ 2 =
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 2 := by
  have h := L.weierstrassP_add_sub_mul_translatedTheta_sq ht h2t hzt
  rw [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (-(L.sigmaCorrection * z ^ 2 / 2)))) ?_
  linear_combination h

/-- **The addition formula of `σ_{W,t}`.** At a half-period `t ∉ Λ`,
`σ_{W,t} (z + w) σ_{W,t} (z - w) = σ_{W,t} (z)² σ_{W,t} (w)² - c σ_W (z)² σ_W (w)²` for all `z`,
`w`, where `c = 3 ℘ (t)² - g₂ / 4`. -/
theorem halfPeriodSigma_add_mul_halfPeriodSigma_sub (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) (z w : ℂ) :
    L.halfPeriodSigma t (z + w) * L.halfPeriodSigma t (z - w) =
      L.halfPeriodSigma t z ^ 2 * L.halfPeriodSigma t w ^ 2 -
        (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 2 * L.weierstrassSigma w ^ 2 := by
  have h := L.translatedTheta_add_mul_translatedTheta_sub ht h2t z w
  simp only [L.translatedTheta_eq_halfPeriodSigma_mul h2t, L.reducedSigma_def] at h
  set s := L.sigmaCorrection
  -- both sides of the identity for `θ` and `σ` carry the factor `exp (-s₂ (z² + w²))`
  have h₁ : exp (-(s * (z + w) ^ 2 / 2)) * exp (-(s * (z - w) ^ 2 / 2)) =
      exp (-(s * (z ^ 2 + w ^ 2))) := by
    rw [← exp_add]
    congr 1
    ring
  have h₂ : exp (-(s * z ^ 2 / 2)) ^ 2 * exp (-(s * w ^ 2 / 2)) ^ 2 =
      exp (-(s * (z ^ 2 + w ^ 2))) := by
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  refine mul_right_cancel₀ (exp_ne_zero (-(s * (z ^ 2 + w ^ 2)))) ?_
  linear_combination h - L.halfPeriodSigma t (z + w) * L.halfPeriodSigma t (z - w) * h₁ +
    (L.halfPeriodSigma t z ^ 2 * L.halfPeriodSigma t w ^ 2 -
      (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 2 * L.weierstrassSigma w ^ 2) * h₂

/-- **The duplication formula of `σ_{W,t}`.** At a half-period `t ∉ Λ`,
`σ_{W,t} (2 z) = σ_{W,t} (z)⁴ - (3 ℘ (t)² - g₂ / 4) σ_W (z)⁴` for every `z`. -/
theorem halfPeriodSigma_two_mul (ht : t ∉ L.lattice) (h2t : 2 * t ∈ L.lattice) (z : ℂ) :
    L.halfPeriodSigma t (2 * z) =
      L.halfPeriodSigma t z ^ 4 - (3 * ℘[L] t ^ 2 - L.g₂ / 4) * L.weierstrassSigma z ^ 4 := by
  have h := L.halfPeriodSigma_add_mul_halfPeriodSigma_sub ht h2t z z
  rw [sub_self, L.halfPeriodSigma_zero ht, mul_one, ← two_mul] at h
  linear_combination h

end PeriodPair
