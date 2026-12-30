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
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Complex conjugation of the Jacobian elliptic functions

Conjugation of the argument `u` corresponds to the reflection `τ ↦ -conj τ` of the upper
half-plane: `conj (θ_p(u|τ)) = θ_p(conj u|-conj τ)` for Neville's theta functions, and the same for
the modulus and for the twelve Jacobian elliptic functions `pq(u|τ)`. The functions `pq(·|τ)` depend
on `τ` only through `k² = (thetaModulus τ)²`. So if `k²` is real, positive or negative, then
`pq(conj u|τ) = conj (pq(u|τ))`, and `pq(·|τ)` is real on the real line.

If `k²` is real, then `sn(·|τ)`, `cn(·|τ)` and `dn(·|τ)` have no real poles: at the real points
where they are finite, `sn² + cn² = 1` with `sn` and `cn` real gives `|sn| ≤ 1`, while `sn` is
unbounded near a pole.

## Main results

* `TauCeti.thetaModulus_conj`, `TauCeti.nevilleTheta_conj`, `TauCeti.jacobiGlaisherTau_conj`:
  conjugation of the modulus, of Neville's theta functions and of the elliptic functions.
* `TauCeti.jacobiGlaisherTau_conj_of_thetaModulus_sq_eq`: the functions `pq(·|τ)` commute with
  conjugation if `k²` is real.
* `TauCeti.nevilleTheta_n_ofReal_ne_zero`: `θ_n(·|τ)` has no real zero if `k²` is real.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §2.7.
* NIST *Digital Library of Mathematical Functions*, §22.2, <https://dlmf.nist.gov/22.2>.
-/

public section

open Complex Filter
open scoped ComplexConjugate Topology

namespace TauCeti

/-- `k(-conj τ) = conj (k(τ))` for the modulus `k(τ) = thetaModulus τ`. -/
theorem thetaModulus_conj (τ : ℂ) : thetaModulus (-conj τ) = conj (thetaModulus τ) := by
  have h2 := jacobiThetaTwo_conj 0 τ
  have h3 := jacobiThetaThree_conj 0 τ
  rw [map_zero] at h2 h3
  rw [thetaModulus_def, thetaModulus_def, h2, h3, map_div₀, map_pow, map_pow]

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
    ModularForm.modularLambda_eq_thetaModulus_sq hτ', thetaModulus_conj, ← map_pow, hm, conj_ofReal]

/-- Let `0 < τ.im`, and let the square `m` of the modulus of `τ` be real. Then `θ_n(·|τ)` has no
real zero, that is, the Jacobian elliptic functions `sn(·|τ)`, `cn(·|τ)`, `dn(·|τ)` have no real
pole. -/
theorem nevilleTheta_n_ofReal_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {m : ℝ}
    (hm : thetaModulus τ ^ 2 = m) (u : ℝ) : nevilleTheta .n τ u ≠ 0 := by
  intro hu
  have hreal (p : JacobiLetter) (v : ℝ) :
      ((jacobiGlaisherTau p .n τ v).re : ℂ) = jacobiGlaisherTau p .n τ v := by
    rw [← conj_eq_iff_re, ← jacobiGlaisherTau_conj_of_thetaModulus_sq_eq hm, conj_ofReal]
  -- at the real points that are not poles, `sn² + cn² = 1` gives `|sn| ≤ 1`
  have hle (v : ℝ) (hv : nevilleTheta .n τ v ≠ 0) :
      ‖nevilleTheta .s τ v‖ ≤ ‖nevilleTheta .n τ v‖ := by
    have h : jacobiGlaisherTau .s .n τ v ^ 2 + jacobiGlaisherTau .c .n τ v ^ 2 = 1 :=
      jacobiSnTau_sq_add_jacobiCnTau_sq hv
    rw [← hreal .s, ← hreal .c] at h
    norm_cast at h
    have h1 : ‖jacobiGlaisherTau .s .n τ v‖ ≤ 1 := by
      rw [← hreal .s, norm_real, Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
      nlinarith [sq_nonneg (jacobiGlaisherTau .c .n τ v).re]
    simp only [jacobiGlaisherTau_def, norm_div] at h1
    rwa [div_le_one (norm_pos_iff.2 hv)] at h1
  have hd (p : JacobiLetter) := (differentiable_nevilleTheta p τ u).hasDerivAt.comp_ofReal
  have hev : ∀ᶠ v : ℝ in 𝓝[≠] u, nevilleTheta .n τ v ≠ 0 :=
    (hd .n).eventually_ne (deriv_nevilleTheta_ne_zero_of_eq_zero hτ hu)
  have h0 := le_of_tendsto_of_tendsto
    ((hd .s).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
    ((hd .n).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono hle)
  rw [hu, norm_zero, norm_le_zero_iff] at h0
  exact nevilleTheta_ne_zero_of_eq_zero hτ (by decide) h0 hu

end TauCeti
