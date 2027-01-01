/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Quadratic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Complex conjugation of the Jacobian elliptic functions

Conjugation of the argument `u` corresponds to the reflection `τ ↦ -conj τ` of the upper
half-plane: `conj (θ_p(u|τ)) = θ_p(conj u|-conj τ)` for Neville's theta functions, and the same for
the modulus and for the twelve Jacobian elliptic functions `pq(u|τ)`. The functions `pq(·|τ)` depend
on `τ` only through `k² = (thetaModulus τ)²`. So if `k²` is real, positive or negative, then
`pq(conj u|τ) = conj (pq(u|τ))`, and `pq(·|τ)` is real on the real line.

If `k²` is real and `0 < τ.im`, then `sn(·|τ)`, `cn(·|τ)` and `dn(·|τ)` have no real poles.
At a real zero of `θ_n`, the identity `θ_s² + θ_c² = θ_n²` would give `sc² = -1`, impossible
since `θ_c` is nonzero there and `sc = θ_s / θ_c` is real.

## Main results

* `TauCeti.nevilleTheta_conj`, `TauCeti.jacobiGlaisherTau_conj` give the conjugation laws for
  Neville's theta functions and the elliptic functions.
* `TauCeti.jacobiGlaisherTau_conj_of_thetaModulus_sq_eq`: the functions `pq(·|τ)` commute with
  conjugation if `k²` is real.
* `TauCeti.nevilleTheta_n_ofReal_ne_zero`: `θ_n(·|τ)` has no real zero if `k²` is real.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §2.7.
* NIST *Digital Library of Mathematical Functions*, §22.2, <https://dlmf.nist.gov/22.2>.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

/-- `θ_p(conj u|-conj τ) = conj (θ_p(u|τ))` for Neville's theta functions. -/
theorem nevilleTheta_conj (p : JacobiLetter) (τ u : ℂ) :
    nevilleTheta p (-conj τ) (conj u) = conj (nevilleTheta p τ u) := by
  have h2 := jacobiThetaTwo_conj 0 τ
  have h3 := jacobiThetaThree_conj 0 τ
  have h4 := jacobiThetaFour_conj 0 τ
  rw [map_zero] at h2 h3 h4
  have hu : conj u / conj (jacobiThetaThree 0 τ) ^ 2 = conj (u / jacobiThetaThree 0 τ ^ 2) := by
    simp
  cases p
  · rw [nevilleTheta_s, nevilleTheta_s, deriv_jacobiThetaOne_zero, deriv_jacobiThetaOne_zero, h2,
      h3, h4, hu, jacobiThetaOne_conj]
    simp only [map_div₀, map_mul, map_pow]
  · rw [nevilleTheta_c, nevilleTheta_c, h2, h3, hu, jacobiThetaTwo_conj, map_div₀]
  · rw [nevilleTheta_d, nevilleTheta_d, h3, hu, jacobiThetaThree_conj, map_div₀]
  · rw [nevilleTheta_n, nevilleTheta_n, h3, h4, hu, jacobiThetaFour_conj, map_div₀]

/-- `pq(conj u|-conj τ) = conj (pq(u|τ))` for the Jacobian elliptic functions. -/
theorem jacobiGlaisherTau_conj (p q : JacobiLetter) (τ u : ℂ) :
    jacobiGlaisherTau p q (-conj τ) (conj u) = conj (jacobiGlaisherTau p q τ u) := by
  rw [jacobiGlaisherTau_def, jacobiGlaisherTau_def, nevilleTheta_conj, nevilleTheta_conj, map_div₀]

/-- If the square `m` of the modulus of `τ` is real, then the Jacobian elliptic functions `pq(·|τ)`
commute with complex conjugation. In particular they are real on the real line. -/
theorem jacobiGlaisherTau_conj_of_thetaModulus_sq_eq {τ : ℂ} {m : ℝ}
    (hm : thetaModulus τ ^ 2 = m) (p q : JacobiLetter) (u : ℂ) :
    jacobiGlaisherTau p q τ (conj u) = conj (jacobiGlaisherTau p q τ u) := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [jacobiGlaisherTau_def, nevilleTheta_undef _ hτ]
  have hτ' : 0 < (-conj τ).im := by simpa using hτ
  rw [← jacobiGlaisherTau_conj, jacobiGlaisherTau_eq_of_modularLambda_eq hτ hτ']
  rw [ModularForm.modularLambda_eq_thetaModulus_sq hτ,
    ModularForm.modularLambda_eq_thetaModulus_sq hτ', thetaModulus_neg_conj,
    ← map_pow, hm, conj_ofReal]

/-- Let `0 < τ.im`, and let the square `m` of the modulus of `τ` be real. Then `θ_n(·|τ)` has no
real zero, that is, the Jacobian elliptic functions `sn(·|τ)`, `cn(·|τ)`, `dn(·|τ)` have no real
pole. -/
theorem nevilleTheta_n_ofReal_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {m : ℝ}
    (hm : thetaModulus τ ^ 2 = m) (u : ℝ) : nevilleTheta .n τ u ≠ 0 := by
  intro hu
  have hc : nevilleTheta .c τ u ≠ 0 := nevilleTheta_ne_zero_of_eq_zero hτ (by decide) hu
  have hreal : ((jacobiGlaisherTau .s .c τ u).re : ℂ) = jacobiGlaisherTau .s .c τ u := by
    rw [← conj_eq_iff_re, ← jacobiGlaisherTau_conj_of_thetaModulus_sq_eq hm, conj_ofReal]
  have h : jacobiGlaisherTau .s .c τ u ^ 2 = -1 := by
    rw [jacobiGlaisherTau_def, div_pow, div_eq_iff (pow_ne_zero 2 hc), neg_one_mul]
    apply eq_neg_of_add_eq_zero_left
    rw [(nevilleTheta_sq_add_sq τ u).1, hu, zero_pow two_ne_zero]
  replace h := eq_neg_iff_add_eq_zero.mp h
  rw [← hreal] at h
  norm_cast at h
  linarith [sq_nonneg (jacobiGlaisherTau .s .c τ u).re]

end TauCeti
