/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Epsilon.Basic
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.LogDeriv.Symmetry
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition.Tau
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Zeros
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Topology.Separation.Hausdorff

/-!
# The addition theorems of Jacobi's zeta and epsilon functions

For `k = thetaModulus τ`, Jacobi's zeta function `Z = θ_n′/θ_n` and epsilon function `ℰ`
(`TauCeti.jacobiZetaTau`, `TauCeti.jacobiEpsilonTau`) satisfy

  `Z(u + v) = Z(u) + Z(v) - k² sn u sn v sn(u + v)`,
  `ℰ(u + v) = ℰ(u) + ℰ(v) - k² sn u sn v sn(u + v)`

wherever `θ_n` does not vanish at `u`, `v` and `u + v`. With `v = K` they give the translations by a
quarter period

  `Z(u + K) = Z(u) - k² sn u cd u`, `ℰ(u + K) = ℰ(u) + E - k² sn u cd u`

wherever `θ_n(u)` and `θ_d(u)` do not vanish.

## Main results

* `TauCeti.jacobiZetaTau_add`, `TauCeti.jacobiEpsilonTau_add`: the addition theorems.
* `TauCeti.jacobiZetaTau_add_jacobiK`, `TauCeti.jacobiEpsilonTau_add_jacobiK`: the translations by
  `K`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (3.5.14), p. 65.
* J. V. Armitage, W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, (5.54),
  p. 132.
* W. Magnus, F. Oberhettinger, R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §10.4, p. 386.
* NIST *Digital Library of Mathematical Functions*, 22.16.27, 22.16.28, 22.16.33.
-/

public section

open Filter Topology

namespace TauCeti

variable {τ u v : ℂ}

/-- The logarithmic derivative in `u` of the right-hand side of
`θ_n(u + v) θ_n(u - v) = θ_n²(u) θ_n²(v) - k² θ_s²(u) θ_s²(v)`. -/
private theorem logDeriv_nevilleTheta_n_sq_mul_sub (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0)
    (hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0) :
    logDeriv (fun x ↦ nevilleTheta .n τ x ^ 2 * nevilleTheta .n τ v ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ x ^ 2 * nevilleTheta .s τ v ^ 2) u =
      2 * (jacobiZetaTau τ u - thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau τ v *
        (jacobiSnTau τ v * jacobiCnTau τ u * jacobiDnTau τ u) /
          (1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2)) := by
  -- near `u` the function is `θ_n²(x) θ_n²(v) (1 - k² sn²x sn²v)`
  have heq : (fun x ↦ nevilleTheta .n τ x ^ 2 * nevilleTheta .n τ v ^ 2 -
      thetaModulus τ ^ 2 * nevilleTheta .s τ x ^ 2 * nevilleTheta .s τ v ^ 2) =ᶠ[𝓝 u]
      fun x ↦ nevilleTheta .n τ x ^ 2 * (nevilleTheta .n τ v ^ 2 *
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ x ^ 2 * jacobiSnTau τ v ^ 2)) := by
    filter_upwards [(differentiable_nevilleTheta .n τ u).continuousAt.eventually_ne hu] with x hx
    simp only [jacobiGlaisherTau_def]
    field_simp
  have hd := ((((hasDerivAt_jacobiSnTau hu).fun_pow 2).const_mul (thetaModulus τ ^ 2)).mul_const
    (jacobiSnTau τ v ^ 2)).const_sub 1
  have hdn := differentiable_nevilleTheta .n τ u
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun x ↦ nevilleTheta .n τ x ^ 2) (g := fun x ↦ nevilleTheta .n τ v ^ 2 *
        (1 - thetaModulus τ ^ 2 * jacobiSnTau τ x ^ 2 * jacobiSnTau τ v ^ 2)) u (pow_ne_zero 2 hu)
      (mul_ne_zero (pow_ne_zero 2 hv) hD) (hdn.fun_pow 2) (hd.differentiableAt.const_mul _),
    logDeriv_fun_pow hdn, logDeriv_const_mul u _ (pow_ne_zero 2 hv), ← jacobiZetaTau_def,
    logDeriv_apply, hd.deriv]
  push_cast
  ring

/-- The addition theorem of `Z` where moreover `θ_n(u - v) ≠ 0`: half the sum of the logarithmic
derivatives in `u` and in `v` of the product formula for `θ_n(u + v) θ_n(u - v)`. -/
private theorem jacobiZetaTau_add_of_sub_ne_zero (hu : nevilleTheta .n τ u ≠ 0)
    (hv : nevilleTheta .n τ v ≠ 0) (huv : nevilleTheta .n τ (u + v) ≠ 0)
    (huv' : nevilleTheta .n τ (u - v) ≠ 0) :
    jacobiZetaTau τ (u + v) = jacobiZetaTau τ u + jacobiZetaTau τ v -
      thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau τ v * jacobiSnTau τ (u + v) := by
  have hdiff := differentiable_nevilleTheta .n τ
  have hD : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 ≠ 0 := by
    have h := nevilleTheta_n_add_mul_nevilleTheta_n_sub τ u v ▸ mul_ne_zero huv huv'
    refine fun h0 ↦ h ?_
    simp only [jacobiGlaisherTau_def] at h0
    field_simp at h0
    linear_combination h0
  have hDu := logDeriv_nevilleTheta_n_sq_mul_sub hu hv hD
  have hDv := logDeriv_nevilleTheta_n_sq_mul_sub hv hu (by simpa only [mul_right_comm] using hD)
  -- the derivative in `u`
  have h₁ : jacobiZetaTau τ (u + v) + jacobiZetaTau τ (u - v) = logDeriv (fun x ↦
      nevilleTheta .n τ x ^ 2 * nevilleTheta .n τ v ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ x ^ 2 * nevilleTheta .s τ v ^ 2) u := by
    simp only [← nevilleTheta_n_add_mul_nevilleTheta_n_sub]
    rw [logDeriv_fun_mul u huv huv' (by fun_prop) (by fun_prop)]
    simp only [jacobiZetaTau_def,
      logDeriv_fun_comp (x := u) (g := (· + v)) (hdiff _) (by fun_prop),
      logDeriv_fun_comp (x := u) (g := (· - v)) (hdiff _) (by fun_prop),
      deriv_add_const, deriv_sub_const, deriv_id'', mul_one]
  -- the derivative in `v`
  have h₂ : jacobiZetaTau τ (u + v) - jacobiZetaTau τ (u - v) = logDeriv (fun x ↦
      nevilleTheta .n τ x ^ 2 * nevilleTheta .n τ u ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ x ^ 2 * nevilleTheta .s τ u ^ 2) v := by
    have hfun : (fun x ↦ nevilleTheta .n τ x ^ 2 * nevilleTheta .n τ u ^ 2 -
        thetaModulus τ ^ 2 * nevilleTheta .s τ x ^ 2 * nevilleTheta .s τ u ^ 2) =
        fun x ↦ nevilleTheta .n τ (u + x) * nevilleTheta .n τ (u - x) := by
      funext x
      rw [nevilleTheta_n_add_mul_nevilleTheta_n_sub]
      ring
    rw [hfun, logDeriv_fun_mul v huv huv' (by fun_prop) (by fun_prop), logDeriv_comp_const_sub]
    simp only [jacobiZetaTau_def,
      logDeriv_fun_comp (x := v) (g := (u + ·)) (hdiff _) (by fun_prop),
      deriv_const_add_id, mul_one, sub_eq_add_neg]
  rw [hDu] at h₁
  rw [hDv] at h₂
  rw [jacobiSnTau_add hu hv hD]
  have hD' : 1 - thetaModulus τ ^ 2 * jacobiSnTau τ v ^ 2 * jacobiSnTau τ u ^ 2 =
      1 - thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 * jacobiSnTau τ v ^ 2 := by ring
  rw [hD'] at h₂
  linear_combination (h₁ + h₂) / 2

/-- **The addition theorem of Jacobi's zeta function**: where `θ_n` does not vanish at `u`, `v` and
`u + v`, `Z(u + v) = Z(u) + Z(v) - k² sn u sn v sn(u + v)`, with `k = thetaModulus τ`. -/
theorem jacobiZetaTau_add (hu : nevilleTheta .n τ u ≠ 0) (hv : nevilleTheta .n τ v ≠ 0)
    (huv : nevilleTheta .n τ (u + v) ≠ 0) :
    jacobiZetaTau τ (u + v) = jacobiZetaTau τ u + jacobiZetaTau τ v -
      thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau τ v * jacobiSnTau τ (u + v) := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hu (nevilleTheta_undef .n h u)
  have hdiff := differentiable_nevilleTheta .n τ
  -- `θ_n(x - v)` does not vanish for `x ≠ u` near `u`, and both sides are continuous at `u`
  have hsub : ∀ᶠ x in 𝓝[≠] u, nevilleTheta .n τ (x - v) ≠ 0 := by
    have han := Complex.analyticOnNhd_univ_iff_differentiable.2
      (show Differentiable ℂ fun x ↦ nevilleTheta .n τ (x - v) by fun_prop)
    exact han.eventually_ne_zero_nhdsNE_of_preconnected isPreconnected_univ (Set.mem_univ v)
      (by simp [nevilleTheta_n_zero hτ]) (Set.mem_univ u)
  have hadd : ContinuousAt (· + v) u := by fun_prop
  have hZ : ContinuousAt (fun x ↦ jacobiZetaTau τ (x + v)) u :=
    ContinuousAt.comp (f := (· + v)) (hasDerivAt_jacobiZetaTau huv).continuousAt hadd
  have hS : ContinuousAt (fun x ↦ jacobiSnTau τ (x + v)) u :=
    ContinuousAt.comp (f := (· + v)) (hasDerivAt_jacobiSnTau huv).continuousAt hadd
  have hZu := (hasDerivAt_jacobiZetaTau hu).continuousAt
  have hSu := (hasDerivAt_jacobiSnTau hu).continuousAt
  refine hZ.eq_of_eventuallyEq_nhdsNE (g := fun x ↦
    jacobiZetaTau τ x + jacobiZetaTau τ v -
      thetaModulus τ ^ 2 * jacobiSnTau τ x * jacobiSnTau τ v * jacobiSnTau τ (x + v))
    (by fun_prop) ?_
  filter_upwards [hsub, eventually_nhdsWithin_of_eventually_nhds
    (hdiff.continuous.continuousAt.eventually_ne hu), eventually_nhdsWithin_of_eventually_nhds
    ((hdiff.continuous.comp (continuous_add_const v)).continuousAt.eventually_ne huv)]
    with x hx hxu hxv
  exact jacobiZetaTau_add_of_sub_ne_zero hxu hv hxv hx

/-- **The addition theorem of Jacobi's epsilon function** (DLMF 22.16.27): where `θ_n` does not
vanish at `u`, `v` and `u + v`, `ℰ(u + v) = ℰ(u) + ℰ(v) - k² sn u sn v sn(u + v)`, with
`k = thetaModulus τ`. -/
theorem jacobiEpsilonTau_add (hu : nevilleTheta .n τ u ≠ 0) (hv : nevilleTheta .n τ v ≠ 0)
    (huv : nevilleTheta .n τ (u + v) ≠ 0) :
    jacobiEpsilonTau τ (u + v) = jacobiEpsilonTau τ u + jacobiEpsilonTau τ v -
      thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiSnTau τ v * jacobiSnTau τ (u + v) := by
  simp only [jacobiEpsilonTau_def]
  linear_combination jacobiZetaTau_add hu hv huv

/-- **Translation of Jacobi's zeta function by `K`** (DLMF 22.16.33): where `θ_n(u)` and `θ_d(u)` do
not vanish, `Z(u + K) = Z(u) - k² sn u cd u`, with `k = thetaModulus τ`. -/
theorem jacobiZetaTau_add_jacobiK (hn : nevilleTheta .n τ u ≠ 0) (hd : nevilleTheta .d τ u ≠ 0) :
    jacobiZetaTau τ (u + jacobiK τ) = jacobiZetaTau τ u -
      thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiGlaisherTau .c .d τ u := by
  have hτ : 0 < τ.im := not_le.1 fun h ↦ hn (nevilleTheta_undef .n h u)
  have hK : nevilleTheta .n τ (u + jacobiK τ) ≠ 0 := by
    rw [nevilleTheta_n_add_jacobiK]
    exact mul_ne_zero (div_ne_zero (jacobiThetaThree_zero_ne_zero hτ)
      (jacobiThetaFour_zero_ne_zero hτ)) hd
  rw [jacobiZetaTau_add hn (nevilleTheta_n_jacobiK_ne_zero hτ) hK, jacobiZetaTau_jacobiK,
    jacobiSnTau_jacobiK hτ, jacobiSnTau_add_jacobiK, add_zero, mul_one]

/-- **Translation of Jacobi's epsilon function by `K`** (DLMF 22.16.28): where `θ_n(u)` and `θ_d(u)`
do not vanish, `ℰ(u + K) = ℰ(u) + E - k² sn u cd u`, with `k = thetaModulus τ` and
`E = jacobiETau τ`. -/
theorem jacobiEpsilonTau_add_jacobiK (hn : nevilleTheta .n τ u ≠ 0)
    (hd : nevilleTheta .d τ u ≠ 0) :
    jacobiEpsilonTau τ (u + jacobiK τ) = jacobiEpsilonTau τ u + jacobiETau τ -
      thetaModulus τ ^ 2 * jacobiSnTau τ u * jacobiGlaisherTau .c .d τ u := by
  simp only [jacobiEpsilonTau_def, jacobiETau_eq_jacobiK_mul]
  linear_combination jacobiZetaTau_add_jacobiK hn hd

end TauCeti
