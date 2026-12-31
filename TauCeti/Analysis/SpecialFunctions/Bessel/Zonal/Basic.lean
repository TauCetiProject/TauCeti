/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Bessel
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument

/-!
# The zonal Bessel functions

Write `F(c; w) = ∑ₖ wᵏ / (k! Γ(k + c))` for the *regularized* confluent limit function, Mathlib's
`Complex.regularizedHGFun 0 {c} w`; for `c` not a nonpositive integer it is `₀F₁(; c; w) / Γ(c)`,
with `₀F₁` the ordinary (unregularized) function. The zonal Bessel function of `ℝⁿ` is

`Ω_n(λ, r) = Γ(n/2) ∑ₖ (-λ²r²/4)ᵏ / (k! Γ(k + n/2)) = Γ(n/2) F(n/2; -(λr)²/4)`

(Vilenkin–Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2, §9.3.2 (8)–(10),
p. 48, and §9.3.3 (1)–(3), pp. 48–49; DLMF 10.9.4). It is entire in `λ`, and real analytic in the
real radius `r`, the restriction of a function entire in a complex radius. For all `λ` and `r`,
`(λr/2)^{n/2-1} Ω_n(λ, r) = Γ(n/2) J_{n/2-1}(λr)`, with the principal complex power; so for `λr`
in the slit plane (for instance `λ` in the slit plane and `r > 0`) it is the normalized Bessel
function `Γ(n/2) (2/(λr))^{n/2-1} J_{n/2-1}(λr)`. It satisfies the radial equation
`r Ω'' + (n - 1) Ω' = -λ² r Ω` for every `r`, that is `Ω'' + ((n - 1)/r) Ω' = -λ² Ω` for `r ≠ 0`,
and `Ω_n(λ, 0) = Ω_n(0, r) = 1` for `n ≥ 1`, while `Ω_0 = 0` because `Γ(0) = 0` in Mathlib's
totalized Gamma function. It is even in `r` and depends on `λ` only through `λ²`. Its
sphere-mean representation is in `TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere`.

## Main definitions and results

* `TauCeti.besselZonal n λ r`: the zonal Bessel function `Ω_n(λ, r)`.
* `TauCeti.besselZonal_eq_gamma_mul_regularizedHGFun`: `Ω_n(λ, r) = Γ(n/2) F(n/2; -(λr)²/4)`, and
  `TauCeti.besselZonal_eq_gamma_mul_regularizedHGFun_mul_I`: the same with argument
  `(iλr)²/4`.
* `TauCeti.cpow_mul_besselZonal_eq_gamma_mul_besselJ`: the Bessel form
  `(λr/2)^{n/2-1} Ω_n(λ, r) = Γ(n/2) J_{n/2-1}(λr)`, for all `λ` and `r`;
  `TauCeti.besselZonal_eq_gamma_mul_cpow_mul_besselJ`: solved for `Ω`, for `λr` in the slit
  plane; `TauCeti.besselZonal_eq_gamma_mul_cpow_mul_besselJ_of_mem_slitPlane_of_pos`: its case
  `λ` in the slit plane and `r > 0`.
* `TauCeti.analyticAt_besselZonal`: `Ω_n(·, r)` is entire; `TauCeti.contDiff_besselZonal`:
  `Ω_n(λ, ·)` is real analytic.
* `TauCeti.hasDerivAt_besselZonal`: the first derivative
  `Ω'(r) = -(λ²r/2) Γ(n/2) F(n/2 + 1; -(λr)²/4)`, so `Ω'(0) = 0`
  (`TauCeti.deriv_besselZonal_zero`) and `Ω''(0) = -λ²/n` (`TauCeti.deriv_deriv_besselZonal_zero`;
  both sides are `0` for `n = 0`). Thus for `n ≥ 1`, `Ω_n(λ, ·) = Ω_n(μ, ·)` exactly when
  `λ² = μ²` (`TauCeti.besselZonal_eq_besselZonal_iff`).
* `TauCeti.hasDerivAt_pow_mul_besselZonal`: the ladder in the dimension,
  `(rⁿ Ω_{n+2}(λ, r))' = n r^{n-1} Ω_n(λ, r)` for `n ≥ 1`.
* `TauCeti.besselZonal_ode_mul`: the radial equation `r Ω'' + (n - 1) Ω' = -λ² r Ω`, for every
  `r`; `TauCeti.besselZonal_ode`: the same divided by `r ≠ 0`.
* `TauCeti.besselZonal_zero_right`, `TauCeti.besselZonal_zero_left`, `TauCeti.besselZonal_zero`,
  `TauCeti.besselZonal_one`: `Ω_n(λ, 0) = Ω_n(0, r) = 1` for `n ≥ 1`, `Ω_0 = 0`, and
  `Ω₁(λ, r) = cos(λr)`.
* `TauCeti.besselZonal_neg_right`, `TauCeti.besselZonal_congr_sq`,
  `TauCeti.besselZonal_neg_left`: evenness in `r`, and dependence on `λ` through `λ²` only.
* `TauCeti.besselZonal_abs` and `TauCeti.besselZonal_mul_right` give `Ω_n(λ, |r|) = Ω_n(λ, r)` and
  `Ω_n(λ, rs) = Ω_n(λr, s)`.

The definition and the proofs are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/MotionGroups/Basic/Zonal.lean`
(`SFVK.MotionGroups.besselZonal`) and `SFVK/MotionGroups/Spherical.lean`
(`besselZonal_eq_besselJ`, here `besselZonal_eq_gamma_mul_cpow_mul_besselJ_of_mem_slitPlane_of_pos`,
`besselZonal_zero_right`, `contDiff_besselZonal`, `besselZonal_ode`).

The parameter comparison and scaling lemmas are adapted from the Tau Ceti contributors,
<https://github.com/TauCetiProject/TauCeti/pull/54071>.
-/

public section

open Complex
open scoped ContDiff

namespace TauCeti

/-- The zonal Bessel function `Ω_n(λ, r) = Γ(n/2) ∑ₖ (-λ²r²/4)ᵏ / (k! Γ(k + n/2))`, entire in
`λ` and real analytic in `r`. -/
noncomputable def besselZonal (n : ℕ) (lam : ℂ) (r : ℝ) : ℂ :=
  Complex.Gamma (n / 2) *
    ∑' k : ℕ, (-(lam ^ 2) * r ^ 2 / 4) ^ k / ((k.factorial : ℂ) * Complex.Gamma (k + n / 2))

/-- The defining series of `besselZonal`. -/
theorem besselZonal_def (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam r =
      Complex.Gamma (n / 2) *
        ∑' k : ℕ, (-(lam ^ 2) * r ^ 2 / 4) ^ k /
          ((k.factorial : ℂ) * Complex.Gamma (k + n / 2)) := by
  rw [besselZonal]

/-- The zonal Bessel function is `Γ(n/2) F(n/2; -(λr)²/4)`, with the regularized function
`F(c; w) = Complex.regularizedHGFun 0 {c} w = ∑ₖ wᵏ / (k! Γ(k + c))`. -/
theorem besselZonal_eq_gamma_mul_regularizedHGFun (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam r =
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam * r) ^ 2 / 4) := by
  rw [besselZonal_def,
    ← (hasSum_regularizedHGFun (a := 0) (b := {(n : ℂ) / 2}) (by simp) _).tsum_eq]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [regularizedHGFunCoeff_zero_singleton, add_comm ((n : ℂ) / 2)]
  ring

/-- The zonal Bessel function is `Γ(n/2) F(n/2; (iλr)²/4)`, the form in which `F(n/2; w²/4)` is
evaluated at the imaginary argument `w = λ r i`. -/
theorem besselZonal_eq_gamma_mul_regularizedHGFun_mul_I (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam r =
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} ((lam * r * I) ^ 2 / 4) := by
  rw [besselZonal_eq_gamma_mul_regularizedHGFun, mul_pow _ I, I_sq]
  ring_nf

/-- `Ω_n(λ, 0) = 1` for `n ≥ 1`. -/
@[simp]
theorem besselZonal_zero_right {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) : besselZonal n lam 0 = 1 := by
  have hG := Gamma_natCast_div_two_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [besselZonal_eq_gamma_mul_regularizedHGFun]
  simp [hG]

/-- `Ω_n(0, r) = 1` for `n ≥ 1`. -/
@[simp]
theorem besselZonal_zero_left {n : ℕ} (hn : 1 ≤ n) (r : ℝ) : besselZonal n 0 r = 1 := by
  have hG := Gamma_natCast_div_two_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [besselZonal_eq_gamma_mul_regularizedHGFun]
  simp [hG]

/-- `Ω_0 = 0`: the factor `Γ(0/2) = Γ(0)` is `0` in Mathlib's totalized Gamma function. -/
@[simp]
theorem besselZonal_zero (lam : ℂ) (r : ℝ) : besselZonal 0 lam r = 0 := by
  simp [besselZonal_def]

/-- The zonal Bessel function is even in the radius. -/
@[simp]
theorem besselZonal_neg_right (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam (-r) = besselZonal n lam r := by
  simp only [besselZonal_def, ofReal_neg, neg_sq]

/-- The zonal Bessel function depends on the frequency only through its square. -/
theorem besselZonal_congr_sq (n : ℕ) {lam mu : ℂ} (h : lam ^ 2 = mu ^ 2) :
    besselZonal n lam = besselZonal n mu := by
  funext r
  simp only [besselZonal_def, h]

/-- The zonal Bessel function is even in the frequency. -/
@[simp]
theorem besselZonal_neg_left (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n (-lam) r = besselZonal n lam r := by
  rw [besselZonal_congr_sq n (neg_sq lam)]

/-- `Ω₁(λ, r) = cos(λr)`. -/
@[simp]
theorem besselZonal_one (lam : ℂ) (r : ℝ) : besselZonal 1 lam r = cos (lam * r) := by
  rw [besselZonal_eq_gamma_mul_regularizedHGFun_mul_I, Nat.cast_one,
    Gamma_one_half_mul_regularizedHGFun_sq_div_four, cosh_mul_I]

/-- **Bessel form of the zonal function**, for all `λ` and `r`:
`(λr/2)^{n/2-1} Ω_n(λ, r) = Γ(n/2) J_{n/2-1}(λr)`, with the principal complex power. -/
theorem cpow_mul_besselZonal_eq_gamma_mul_besselJ (n : ℕ) (lam : ℂ) (r : ℝ) :
    (lam * r / 2) ^ ((n : ℂ) / 2 - 1) * besselZonal n lam r =
      Gamma (n / 2) * besselJ ((n : ℂ) / 2 - 1) (lam * r) := by
  have h4 : (2 : ℂ) ^ 2 = 4 := by norm_num
  rw [besselZonal_eq_gamma_mul_regularizedHGFun, besselJ, sub_add_cancel, div_pow, h4, neg_div]
  ring

/-- **Bessel form of the zonal function**: for `λr` in the slit plane,
`Ω_n(λ, r) = Γ(n/2) (2/(λr))^{n/2-1} J_{n/2-1}(λr)`, with the principal complex power. -/
theorem besselZonal_eq_gamma_mul_cpow_mul_besselJ {n : ℕ} {lam : ℂ} {r : ℝ}
    (h : lam * r ∈ slitPlane) :
    besselZonal n lam r =
      Complex.Gamma (n / 2) * (2 / (lam * r)) ^ ((n : ℂ) / 2 - 1) *
        besselJ ((n : ℂ) / 2 - 1) (lam * r) := by
  -- The two complex powers cancel: `z / 2` lies in the slit plane with `z = λ r`.
  have hz : lam * r / 2 = ((1 / 2 : ℝ) : ℂ) * (lam * r) := by push_cast; ring
  have hz₀ : lam * r / 2 ≠ 0 := div_ne_zero (slitPlane_ne_zero h) two_ne_zero
  have hzarg : (lam * r / 2).arg ≠ Real.pi := by
    rw [hz, arg_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mem_slitPlane_iff_arg.mp h).1
  have hcancel : (2 / (lam * r)) ^ ((n : ℂ) / 2 - 1) * (lam * r / 2) ^ ((n : ℂ) / 2 - 1) = 1 := by
    rw [← inv_div (lam * r) 2, inv_cpow _ _ hzarg,
      inv_mul_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hz₀))]
  linear_combination (2 / (lam * r)) ^ ((n : ℂ) / 2 - 1) *
    cpow_mul_besselZonal_eq_gamma_mul_besselJ n lam r - besselZonal n lam r * hcancel

/-- **Bessel form of the zonal function**: for `λ` in the slit plane and `r > 0`,
`Ω_n(λ, r) = Γ(n/2) (2/(λr))^{n/2-1} J_{n/2-1}(λr)`. -/
theorem besselZonal_eq_gamma_mul_cpow_mul_besselJ_of_mem_slitPlane_of_pos {n : ℕ} {lam : ℂ}
    (hlam : lam ∈ slitPlane) {r : ℝ} (hr : 0 < r) :
    besselZonal n lam r =
      Complex.Gamma (n / 2) * (2 / (lam * r)) ^ ((n : ℂ) / 2 - 1) *
        besselJ ((n : ℂ) / 2 - 1) (lam * r) := by
  refine besselZonal_eq_gamma_mul_cpow_mul_besselJ ?_
  rw [mul_comm, mem_slitPlane_iff_arg, arg_ofReal_mul hr]
  exact ⟨(mem_slitPlane_iff_arg.mp hlam).1,
    mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (slitPlane_ne_zero hlam)⟩

/-- The argument `-(λr)²/4` of the zonal function as `A r²` with `A = -λ²/4`. -/
private theorem neg_mul_sq_div_four (lam : ℂ) (r : ℝ) :
    -(lam * r) ^ 2 / 4 = -(lam ^ 2) / 4 * (r : ℂ) ^ 2 := by
  ring

/-- `Ω_n(λ, ·)` as `t ↦ Γ(n/2) F(n/2; A t²)` with `A = -λ²/4`. -/
private theorem besselZonal_eq_fun (n : ℕ) (lam : ℂ) :
    besselZonal n lam = fun t : ℝ ↦
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam ^ 2) / 4 * (t : ℂ) ^ 2) := by
  funext t
  rw [besselZonal_eq_gamma_mul_regularizedHGFun, neg_mul_sq_div_four]

/-- **Analyticity of the zonal function** in the frequency: `Ω_n(·, r)` is entire. -/
theorem analyticAt_besselZonal (n : ℕ) (r : ℝ) (lam : ℂ) :
    AnalyticAt ℂ (fun mu ↦ besselZonal n mu r) lam := by
  simp only [besselZonal_eq_gamma_mul_regularizedHGFun]
  exact analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))

/-- **Real-analyticity of the zonal function** in `r`. -/
theorem contDiff_besselZonal (n : ℕ) (lam : ℂ) : ContDiff ℝ ω (besselZonal n lam) := by
  rw [besselZonal_eq_fun, contDiff_iff_contDiffAt]
  intro r
  have h : AnalyticAt ℂ (fun z : ℂ ↦
      Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2} (-(lam ^ 2) / 4 * z ^ 2)) r :=
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero _).comp (by fun_prop))
  exact (h.restrictScalars.comp (ofRealCLM.analyticAt r)).contDiffAt

/-- The first derivative of the zonal function:
`Ω'(r) = -(λ² r / 2) Γ(n/2) F(n/2 + 1; -(λr)²/4)`. -/
theorem hasDerivAt_besselZonal (n : ℕ) (lam : ℂ) (r : ℝ) :
    HasDerivAt (besselZonal n lam)
      (-(lam ^ 2 * r) / 2 *
        (Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2 + 1} (-(lam * r) ^ 2 / 4))) r := by
  rw [besselZonal_eq_fun]
  convert ((hasDerivAt_regularizedHGFun_zero_singleton_mul_sq ((n : ℂ) / 2)
    (-(lam ^ 2) / 4) r).comp_ofReal.const_mul (Gamma (n / 2))) using 1
  rw [neg_mul_sq_div_four]
  ring

/-- The derivative of the zonal function in `r`, as a function. -/
theorem deriv_besselZonal (n : ℕ) (lam : ℂ) :
    deriv (besselZonal n lam) = fun t : ℝ ↦ -(lam ^ 2 * t) / 2 *
      (Gamma (n / 2) * regularizedHGFun 0 {(n : ℂ) / 2 + 1} (-(lam * t) ^ 2 / 4)) :=
  funext fun t ↦ (hasDerivAt_besselZonal n lam t).deriv

/-- `Ω'_n(λ, 0) = 0`. -/
@[simp]
theorem deriv_besselZonal_zero (n : ℕ) (lam : ℂ) : deriv (besselZonal n lam) 0 = 0 := by
  simp [deriv_besselZonal]

/-- The second derivative of `Ω_n(λ, ·)`, with `A = -λ²/4`, from the derivative of
`t ↦ 2 A t F(n/2 + 1; A t²)`. -/
private theorem hasDerivAt_deriv_besselZonal (n : ℕ) (lam : ℂ) (r : ℝ) :
    HasDerivAt (deriv (besselZonal n lam))
      (Gamma (n / 2) * (2 * (-(lam ^ 2) / 4) *
          regularizedHGFun 0 {(n : ℂ) / 2 + 1} (-(lam ^ 2) / 4 * (r : ℂ) ^ 2) +
        2 * (-(lam ^ 2) / 4) * r * (2 * (-(lam ^ 2) / 4) * r *
          regularizedHGFun 0 {(n : ℂ) / 2 + 2} (-(lam ^ 2) / 4 * (r : ℂ) ^ 2)))) r := by
  have hd : deriv (besselZonal n lam) = fun t : ℝ ↦ Gamma (n / 2) * (2 * (-(lam ^ 2) / 4) * t *
      regularizedHGFun 0 {(n : ℂ) / 2 + 1} (-(lam ^ 2) / 4 * (t : ℂ) ^ 2)) := by
    rw [deriv_besselZonal]
    funext t
    rw [neg_mul_sq_div_four]
    ring
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (-(lam ^ 2) / 4) * (t : ℂ)) (2 * (-(lam ^ 2) / 4)) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul (2 * (-(lam ^ 2) / 4))).comp_ofReal
  have h := (hlin.mul (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq
    ((n : ℂ) / 2 + 1) (-(lam ^ 2) / 4) r).comp_ofReal).const_mul (Gamma (n / 2))
  -- normalize the parameter `n / 2 + 1 + 1` of the second factor to `n / 2 + 2`
  rw [add_assoc, one_add_one_eq_two] at h
  rw [hd]
  exact h

/-- **The dimension ladder of the zonal functions**: for `n ≥ 1`, the function
`r ↦ rⁿ Ω_{n+2}(λ, r)` has derivative `n r^{n-1} Ω_n(λ, r)` at every real `r`. -/
theorem hasDerivAt_pow_mul_besselZonal {n : ℕ} (hn : n ≠ 0) (lam : ℂ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ n * besselZonal (n + 2) lam t)
      (n * (r : ℂ) ^ (n - 1) * besselZonal n lam r) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hc : ((m + 1 : ℕ) : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hn) two_ne_zero
  have hc' : ((m + 1 + 2 : ℕ) : ℂ) / 2 = ((m + 1 : ℕ) : ℂ) / 2 + 1 := by
    push_cast
    ring
  refine ((hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal.mul
    (hasDerivAt_besselZonal (m + 1 + 2) lam r)).congr_deriv ?_
  -- the contiguous relation `F(c; w) = c F(c + 1; w) + w F(c + 2; w)` at `c = n / 2`
  rw [besselZonal_eq_gamma_mul_regularizedHGFun, besselZonal_eq_gamma_mul_regularizedHGFun,
    regularizedHGFun_zero_singleton_eq_mul_add_mul (((m + 1 : ℕ) : ℂ) / 2), hc',
    Gamma_add_one _ hc, add_assoc _ (1 : ℂ) 1, one_add_one_eq_two, Nat.add_sub_cancel]
  ring

/-- `Ω''_n(λ, 0) = -λ²/n`: for `n ≥ 1`, with `Ω_n(λ, 0) = 1`, the radial equation at the origin
reads `n Ω''(0) = -λ²`; for `n = 0` both sides are `0`, since `Ω_0 = 0` and division by zero
gives `0`. -/
@[simp]
theorem deriv_deriv_besselZonal_zero (n : ℕ) (lam : ℂ) :
    deriv (deriv (besselZonal n lam)) 0 = -lam ^ 2 / n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : besselZonal 0 lam = fun _ ↦ 0 := funext (besselZonal_zero lam)
    simp [h0]
  have hn' : (n : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero
  have hG := Gamma_natCast_div_two_ne_zero hn
  rw [(hasDerivAt_deriv_besselZonal n lam 0).deriv]
  simp only [ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero,
    regularizedHGFun_zero, regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero,
    Nat.cast_one, Nat.cast_zero, one_mul, Gamma_add_one _ hn']
  field_simp
  ring

/-- For `n ≥ 1` the zonal Bessel function determines its parameter up to sign.
`Ω_n(λ, ·) = Ω_n(μ, ·)` exactly when `λ² = μ²`. -/
@[simp]
theorem besselZonal_eq_besselZonal_iff {n : ℕ} (hn : 1 ≤ n) {lam mu : ℂ} :
    besselZonal n lam = besselZonal n mu ↔ lam ^ 2 = mu ^ 2 := by
  refine ⟨fun h => ?_, besselZonal_congr_sq n⟩
  -- the second derivatives at `0` are `-λ²/n` and `-μ²/n`
  have h2 := congrArg (fun f : ℝ → ℂ => deriv (deriv f) 0) h
  simp only [deriv_deriv_besselZonal_zero] at h2
  rwa [div_left_inj₀ (Nat.cast_ne_zero.2 (by omega)), neg_inj] at h2

/-- **Radial equation**, without denominators: `r Ω'' + (n - 1) Ω' = -λ² r Ω` for every real
`r`. -/
theorem besselZonal_ode_mul (n : ℕ) (lam : ℂ) (r : ℝ) :
    r * deriv (deriv (besselZonal n lam)) r + ((n : ℂ) - 1) * deriv (besselZonal n lam) r =
      -lam ^ 2 * r * besselZonal n lam r := by
  have hj := regularizedHGFun_zero_singleton_eq_mul_add_mul ((n : ℂ) / 2)
    (-(lam ^ 2) / 4 * (r : ℂ) ^ 2)
  rw [(hasDerivAt_deriv_besselZonal n lam r).deriv, (hasDerivAt_besselZonal n lam r).deriv,
    congrFun (besselZonal_eq_fun n lam) r, neg_mul_sq_div_four, hj]
  ring

/-- **Radial equation**: `Ω'' + ((n - 1)/r) Ω' = -λ² Ω` for `r ≠ 0`. -/
theorem besselZonal_ode (n : ℕ) (lam : ℂ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (besselZonal n lam)) r + ((n : ℂ) - 1) / r * deriv (besselZonal n lam) r =
      -lam ^ 2 * besselZonal n lam r := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have h := besselZonal_ode_mul n lam r
  field_simp
  linear_combination h

/-- The zonal Bessel function depends only on the absolute value of the radius. -/
@[simp]
theorem besselZonal_abs (n : ℕ) (lam : ℂ) (r : ℝ) :
    besselZonal n lam |r| = besselZonal n lam r := by
  rcases abs_choice r with h | h <;> simp [h]

/-- The zonal Bessel function depends on the frequency and the radius only through their product.
`Ω_n(λ, rs) = Ω_n(λr, s)`. -/
theorem besselZonal_mul_right (n : ℕ) (lam : ℂ) (r s : ℝ) :
    besselZonal n lam (r * s) = besselZonal n (lam * r) s := by
  rw [besselZonal_eq_gamma_mul_regularizedHGFun, besselZonal_eq_gamma_mul_regularizedHGFun,
    ofReal_mul, mul_assoc]

end TauCeti
