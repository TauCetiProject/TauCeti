/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.Calculus.Deriv.Complex
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Legendre.GeneralizedEquation

/-!
# The generalized associated Legendre equation on the doubly cut plane

The generalized associated Legendre equation (DLMF 14.29.1) of degree `ν` and orders `μ₁`, `μ₂`
is

`(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`.

With the principal branch `𝐅 = Complex.regularizedGaussHypergeometric` of Olver's regularized
Gauss hypergeometric function, which is holomorphic on the cut plane `1 − t ∈ slitPlane` and
solves Gauss's equation there, the function

`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`

solves the equation on the whole doubly cut plane `D = {z | 1 − z ∈ slitPlane ∧ 1 + z ∈ slitPlane}`
(`ℂ \ ((−∞, −1] ∪ [1, ∞))`), and so does the function with `μ₁` replaced by `−μ₁`. This extends
`Complex.generalizedLegendre_solution_of_norm_lt_two`, which uses the hypergeometric series and so
is stated where `‖1 − z‖ < 2`. At equal orders `μ₁ = μ₂ = μ` the equation is the associated
Legendre equation, and Euler's transformation identifies the solution with `2^{−μ} ferrersP ν μ z`,
where `Complex.ferrersP ν μ` is the Ferrers function of the first kind.

## Main results

* `Complex.generalizedLegendre_solution`: `w` solves DLMF 14.29.1 on `D`, for all complex `ν`,
  `μ₁`, `μ₂`; the statement asks only `1 − z ∈ slitPlane`, since on the cut `(−∞, −1]` the
  function `w` and its derivatives vanish by the junk conventions.
* `Complex.generalizedLegendre_solution_neg`: the same with `μ₁` replaced by `−μ₁`.
* `Complex.ferrersP_eq_two_cpow_mul_regularizedGaussHypergeometric`: for `1 − z ∈ slitPlane`,
  `ferrersP ν μ z = 2^μ (1 − z)^{−μ/2} (1 + z)^{−μ/2} 𝐅(ν + 1 − μ, −ν − μ; 1 − μ; (1 − z)/2)`,
  that is, `w = 2^{−μ} ferrersP ν μ` at `μ₁ = μ₂ = μ`.

## References

* NIST *Digital Library of Mathematical Functions*, 14.29.1, 14.3.1, 15.8.1 and 15.10.1,
  <https://dlmf.nist.gov/14.29>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5 §12.
-/

public section

namespace Complex

/-- **A solution of the generalized associated Legendre equation on the doubly cut plane**
(DLMF 14.29.1). On the doubly cut plane `1 − z, 1 + z ∈ slitPlane`, the function
`w(z) = (1 − z)^{−μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₁ + μ₂), −ν − ½(μ₁ + μ₂); 1 − μ₁; (1 − z)/2)`
solves `(1 − z²) w′′ − 2 z w′ + (ν (ν + 1) − μ₁² / (2 (1 − z)) − μ₂² / (2 (1 + z))) w = 0`, for
all complex `ν`, `μ₁`, `μ₂`; here `𝐅 = regularizedGaussHypergeometric` is the principal branch of
the regularized Gauss hypergeometric function and the powers are principal. The statement asks
only `1 − z ∈ slitPlane`: on the cut `(−∞, −1]` the function `w` is `0` (the value of `𝐅` off its
cut plane), and so are `w′` and `w′′` in Mathlib's convention, so the equation holds trivially
there. -/
theorem generalizedLegendre_solution (ν μ₁ μ₂ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (-μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) *
      regularizedGaussHypergeometric (ν + 1 - (μ₁ + μ₂) / 2) (-ν - (μ₁ + μ₂) / 2) (1 - μ₁)
        ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  intro w
  by_cases hz₂ : 1 + z ∈ slitPlane
  · -- The argument `(1 − z)/2` lies in the cut plane of `𝐅` because `1 + z ∈ slitPlane`.
    have ht : 1 - (1 - z) / 2 ∈ slitPlane := one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz₂
    exact TauCeti.generalizedLegendreEquation_of_hypergeometricEquation hz₁ hz₂
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ ht)
      (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ ht)
  -- Otherwise `z = x` is real with `x ≤ −1`, and `w`, `w′`, `w′′` vanish on `(−∞, −1]`.
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, x ≤ -1 ∧ (x : ℂ) = z := by
    rw [mem_slitPlane_iff_not_le_zero, not_not, le_def] at hz₂
    simp only [add_re, one_re, zero_re, add_im, one_im, zero_im, zero_add] at hz₂
    exact ⟨z.re, by linarith [hz₂.1], ext rfl hz₂.2.symm⟩
  have hw (t : ℝ) (ht : t ≤ -1) : w t = 0 := by
    have h : 1 - (1 - (t : ℂ)) / 2 ∉ slitPlane := by
      rw [one_sub_one_sub_div_two_mem_slitPlane_iff, ← ofReal_one, ← ofReal_add,
        ofReal_mem_slitPlane]
      linarith
    simp only [w, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane h, mul_zero]
  have hw' (t : ℝ) (ht : t ≤ -1) : deriv w t = 0 :=
    deriv_ofReal_eq_zero_of_forall_le fun s hs => hw s (hs.trans ht)
  rw [Function.iterate_succ_apply, Function.iterate_one, hw x hx, hw' x hx,
    deriv_ofReal_eq_zero_of_forall_le fun s hs => hw' s (hs.trans hx)]
  ring

/-- **The solution of the generalized associated Legendre equation with `μ₁` replaced by `−μ₁`**
on the doubly cut plane (DLMF 14.29.1). Since the equation depends on `μ₁` only through `μ₁²`,
`(1 − z)^{μ₁/2} (1 + z)^{−μ₂/2} 𝐅(ν + 1 − ½(μ₂ − μ₁), −ν − ½(μ₂ − μ₁); 1 + μ₁; (1 − z)/2)` also
solves it on the doubly cut plane `1 − z, 1 + z ∈ slitPlane`, and, trivially, on the cut
`(−∞, −1]`, where it vanishes; here `𝐅 = regularizedGaussHypergeometric`.
It need not be linearly independent of `generalizedLegendre_solution`: for `μ₁ ∈ ℤ` the two are
linearly dependent, and for `μ₁ = 0` they coincide. -/
theorem generalizedLegendre_solution_neg (ν μ₁ μ₂ : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    let w : ℂ → ℂ := fun z => (1 - z) ^ (μ₁ / 2) * (1 + z) ^ (-μ₂ / 2) *
      regularizedGaussHypergeometric (ν + 1 - (μ₂ - μ₁) / 2) (-ν - (μ₂ - μ₁) / 2) (1 + μ₁)
        ((1 - z) / 2)
    (1 - z ^ 2) * deriv^[2] w z - 2 * z * deriv w z +
      (ν * (ν + 1) - μ₁ ^ 2 / (2 * (1 - z)) - μ₂ ^ 2 / (2 * (1 + z))) * w z = 0 := by
  simpa only [neg_neg, neg_add_eq_sub, sub_neg_eq_add, neg_sq] using
    generalizedLegendre_solution ν (-μ₁) μ₂ hz₁

/-- **The solution at equal orders is a Ferrers function** (DLMF 14.29.1, 14.3.1, 15.8.1). For
`1 − z ∈ slitPlane`,
`ferrersP ν μ z = 2^μ (1 − z)^{−μ/2} (1 + z)^{−μ/2} 𝐅(ν + 1 − μ, −ν − μ; 1 − μ; (1 − z)/2)`, so the
solution of `generalizedLegendre_solution` with `μ₁ = μ₂ = μ` is `2^{−μ} ferrersP ν μ`; here
`𝐅 = regularizedGaussHypergeometric`. On the cut `(−∞, −1]` both sides are `0`, the value of `𝐅`
off its cut plane. -/
theorem ferrersP_eq_two_cpow_mul_regularizedGaussHypergeometric (ν μ : ℂ) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) :
    ferrersP ν μ z = 2 ^ μ * ((1 - z) ^ (-μ / 2) * (1 + z) ^ (-μ / 2) *
      regularizedGaussHypergeometric (ν + 1 - μ) (-ν - μ) (1 - μ) ((1 - z) / 2)) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  swap
  · have ht : 1 - (1 - z) / 2 ∉ slitPlane := one_sub_one_sub_div_two_mem_slitPlane_iff.not.2 hz₂
    simp only [ferrersP_def, regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane ht,
      mul_zero]
  -- Euler's transformation turns `𝐅(ν + 1 − μ, −ν − μ; 1 − μ; t)` into
  -- `(1 − t)^μ 𝐅(−ν, ν + 1; 1 − μ; t)`, with `1 − t = (1 + z)/2`.
  have he := regularizedGaussHypergeometric_euler (ν + 1 - μ) (-ν - μ) (1 - μ) ((1 - z) / 2)
  rw [show 1 - μ - (ν + 1 - μ) - (-ν - μ) = μ by ring, show 1 - μ - (ν + 1 - μ) = -ν by ring,
    show 1 - μ - (-ν - μ) = ν + 1 by ring, show 1 - (1 - z) / 2 = (1 + z) / 2 by ring,
    regularizedGaussHypergeometric_comm (-ν)] at he
  -- `(1 + z)^{−μ/2} 2^μ ((1 + z)/2)^μ = (1 + z)^{μ/2}`.
  have hpow : (1 + z) ^ (-μ / 2) * (2 ^ μ * ((1 + z) / 2) ^ μ) = (1 + z) ^ (μ / 2) := by
    rw [← ofNat_mul_cpow, mul_div_cancel₀ _ two_ne_zero, ← cpow_add _ _ (slitPlane_ne_zero hz₂)]
    congr 1
    ring
  rw [ferrersP_def, one_add_div_one_sub_cpow hz₁ hz₂, he, ← hpow, neg_div]
  ring

end Complex
