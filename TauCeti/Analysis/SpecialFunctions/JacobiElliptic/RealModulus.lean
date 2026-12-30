/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Epsilon
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Conjugation
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.AGM

/-!
# Jacobi's elliptic functions at a real modulus

There are two constructions of the Jacobian elliptic functions. For a real modulus `k` with
`k² < 1` and real `u`, the functions `TauCeti.Real.jacobiSn k u`, `TauCeti.Real.jacobiCn k u` and
`TauCeti.Real.jacobiDn k u` come from the amplitude, the inverse of the elliptic integral of the
first kind. For `0 < τ.im`, the functions `sn(·|τ)`, `cn(·|τ)`, `dn(·|τ)` are quotients of theta
functions, with the modulus `thetaModulus τ`. This file proves that they agree: if
`(thetaModulus τ)² = k²` with `k` real and `k² < 1`, then for every real `u`

`sn(u|τ) = sn(u, k)`, `cn(u|τ) = cn(u, k)`, `dn(u|τ) = dn(u, k)`, `ℰ(u|τ) = E(am(u, k), k)`,

where `ℰ` is Jacobi's epsilon function and `E(φ, k)` is Legendre's integral of the second kind. The
main case is `τ = it` with `t > 0`, where the modulus is real and lies between `0` and `1`. There
the quarter period `K(it)` and the complete integral of the second kind `E(it)`, which are defined
by theta functions, are Legendre's complete integrals `K(k)` and `E(k)`.

## The proof

Since `k²` is real, `sn(·|τ)`, `cn(·|τ)` and `dn(·|τ)` have no real poles
(`TauCeti.nevilleTheta_n_ofReal_ne_zero`). Both triples `(sn, cn, dn)` solve the autonomous system
`y₁′ = y₂y₃`, `y₂′ = -y₁y₃`, `y₃′ = -k²y₁y₂` on `ℝ` with the initial value `(0, 1, 1)`, and the
solution is unique. Finally `ℰ(u|τ)` and `E(am(u, k), k)` both have the derivative `dn²` and vanish
at `u = 0`.

## Main results

* `TauCeti.jacobiSnTau_ofReal`, `TauCeti.jacobiCnTau_ofReal`, `TauCeti.jacobiDnTau_ofReal`,
  `TauCeti.jacobiEpsilonTau_ofReal`: the four equations above.
* `TauCeti.jacobiSnTau_imaginaryAxis_ofReal`, `TauCeti.jacobiCnTau_imaginaryAxis_ofReal`,
  `TauCeti.jacobiDnTau_imaginaryAxis_ofReal`, `TauCeti.jacobiEpsilonTau_imaginaryAxis_ofReal`:
  the case `τ = it`.
* `TauCeti.jacobiK_I_mul`, `TauCeti.jacobiETau_I_mul`: `K(it) = K(k)` and `E(it) = E(k)`.
* `TauCeti.Real.hasDerivAt_legendreE_jacobiAm`: `E(am(u, k), k)` has the derivative `dn²(u, k)`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, §2.7, (2.7.16), p. 41, and
  §3.5, pp. 63-64.
* J. V. Armitage and W. F. Eberlein, *Elliptic Functions*, Cambridge University Press, 2006, §2.5.
* NIST *Digital Library of Mathematical Functions*, §22.2 and §22.16(ii),
  <https://dlmf.nist.gov/22.2> and <https://dlmf.nist.gov/22.16.ii>.

The proof by the differential system follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/JacobiElliptic/SpecialValues/RealBridges.lean`.
-/

public section

open Complex Set

namespace TauCeti

/-! ### The real integral of the second kind along the amplitude -/

/-- For `k² < 1`, the function `u ↦ E(am(u, k), k)` has the derivative `dn²(u, k)`
(DLMF 22.16.14 and 22.16.31). -/
theorem Real.hasDerivAt_legendreE_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun v ↦ Real.legendreE (Real.jacobiAm k v) k) (Real.jacobiDn k u ^ 2) u := by
  refine ((Real.hasDerivAt_legendreE k _).comp u (Real.hasDerivAt_jacobiAm hk u)).congr_deriv ?_
  rw [← _root_.Real.sqrt_eq_rpow, ← Real.jacobiSn_def, ← Real.jacobiDn_def, sq]

/-! ### Real modulus -/

/-- For real `k` with `k² < 1`, the triple `(sn, cn, dn)(·|τ)` and the triple of the real functions
`(sn, cn, dn)(·, k)` solve the same initial value problem. -/
private theorem jacobiTau_ofReal {τ : ℂ} (hτ : 0 < τ.im) {k : ℝ}
    (hk : thetaModulus τ ^ 2 = (k : ℂ) ^ 2) (hk₁ : k ^ 2 < 1) (u : ℝ) :
    jacobiSnTau τ u = Real.jacobiSn k u ∧ jacobiCnTau τ u = Real.jacobiCn k u ∧
      jacobiDnTau τ u = Real.jacobiDn k u := by
  let v : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ := fun y ↦
    (y.2.1 * y.2.2, -(y.1 * y.2.2), -((k : ℂ) ^ 2 * y.1 * y.2.1))
  have hv : ContDiff ℝ 1 v := by fun_prop
  have hτv : IsIntegralCurveOn (fun u : ℝ ↦ (jacobiSnTau τ u, jacobiCnTau τ u, jacobiDnTau τ u))
      (fun _ ↦ v) univ := by
    intro u _
    have hn := nevilleTheta_n_ofReal_ne_zero hτ (by rw [hk, ofReal_pow]) u
    have hd := (hasDerivAt_jacobiDnTau hn).comp_ofReal
    rw [hk] at hd
    exact (HasDerivAt.prodMk (hasDerivAt_jacobiSnTau hn).comp_ofReal
      (HasDerivAt.prodMk (hasDerivAt_jacobiCnTau hn).comp_ofReal hd)).hasDerivWithinAt
  have hℝ : IsIntegralCurveOn (fun u : ℝ ↦ ((Real.jacobiSn k u : ℂ), (Real.jacobiCn k u : ℂ),
      (Real.jacobiDn k u : ℂ))) (fun _ ↦ v) univ := by
    intro u _
    refine ((HasDerivAt.prodMk (Real.hasDerivAt_jacobiSn hk₁ u).ofReal_comp
      (HasDerivAt.prodMk (Real.hasDerivAt_jacobiCn hk₁ u).ofReal_comp
        (Real.hasDerivAt_jacobiDn hk₁ u).ofReal_comp)).congr_deriv ?_).hasDerivWithinAt
    simp [v]
  have h := hτv.eqOn_of_contDiffAt hℝ isPreconnected_univ (fun _ _ ↦ hv.contDiffAt) (mem_univ 0)
    (by simp [hτ]) (mem_univ u)
  simpa only [Prod.mk.injEq] using h

/-- **The two constructions of `sn` agree**: if `0 < τ.im` and the modulus `k` of `τ` is real with
`k² < 1`, then `sn(u|τ) = sn(u, k)` for every real `u`. -/
theorem jacobiSnTau_ofReal {τ : ℂ} (hτ : 0 < τ.im) {k : ℝ}
    (hk : thetaModulus τ ^ 2 = (k : ℂ) ^ 2) (hk₁ : k ^ 2 < 1) (u : ℝ) :
    jacobiSnTau τ u = Real.jacobiSn k u :=
  (jacobiTau_ofReal hτ hk hk₁ u).1

/-- **The two constructions of `cn` agree**: if `0 < τ.im` and the modulus `k` of `τ` is real with
`k² < 1`, then `cn(u|τ) = cn(u, k)` for every real `u`. -/
theorem jacobiCnTau_ofReal {τ : ℂ} (hτ : 0 < τ.im) {k : ℝ}
    (hk : thetaModulus τ ^ 2 = (k : ℂ) ^ 2) (hk₁ : k ^ 2 < 1) (u : ℝ) :
    jacobiCnTau τ u = Real.jacobiCn k u :=
  (jacobiTau_ofReal hτ hk hk₁ u).2.1

/-- **The two constructions of `dn` agree**: if `0 < τ.im` and the modulus `k` of `τ` is real with
`k² < 1`, then `dn(u|τ) = dn(u, k)` for every real `u`. -/
theorem jacobiDnTau_ofReal {τ : ℂ} (hτ : 0 < τ.im) {k : ℝ}
    (hk : thetaModulus τ ^ 2 = (k : ℂ) ^ 2) (hk₁ : k ^ 2 < 1) (u : ℝ) :
    jacobiDnTau τ u = Real.jacobiDn k u :=
  (jacobiTau_ofReal hτ hk hk₁ u).2.2

/-- **Jacobi's epsilon function is the integral of the second kind along the amplitude**: if
the modulus `k` of `τ` is real with `k² < 1`, then `ℰ(u|τ) = E(am(u, k), k)` for every real `u`
(DLMF 22.16.14 and 22.16.31). For `τ.im ≤ 0`, where `k = 0`, both sides are `u`. -/
theorem jacobiEpsilonTau_ofReal {τ : ℂ} {k : ℝ}
    (hk : thetaModulus τ ^ 2 = (k : ℂ) ^ 2) (hk₁ : k ^ 2 < 1) (u : ℝ) :
    jacobiEpsilonTau τ u = Real.legendreE (Real.jacobiAm k u) k := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · obtain rfl : k = 0 := by simpa [thetaModulus_undef hτ] using hk.symm
    simp [jacobiEpsilonTau_undef hτ]
  have h (v : ℝ) : HasDerivAt (fun v : ℝ ↦
      jacobiEpsilonTau τ v - (Real.legendreE (Real.jacobiAm k v) k : ℂ)) 0 v := by
    refine ((hasDerivAt_jacobiEpsilonTau
      (nevilleTheta_n_ofReal_ne_zero hτ (by rw [hk, ofReal_pow]) v)).1.comp_ofReal.sub
        (Real.hasDerivAt_legendreE_jacobiAm hk₁ v).ofReal_comp).congr_deriv ?_
    rw [jacobiDnTau_ofReal hτ hk hk₁, ofReal_pow, sub_self]
  have h0 := is_const_of_deriv_eq_zero (fun v ↦ (h v).differentiableAt) (fun v ↦ (h v).deriv) u 0
  simpa [sub_eq_zero, Real.legendreE_zero] using h0

/-! ### The imaginary axis -/

private theorem thetaModulus_I_mul_sq (t : ℝ) :
    thetaModulus (I * t) ^ 2 = ((thetaModulus (I * t)).re : ℂ) ^ 2 := by
  rw [Real.ofReal_re_thetaModulus_I_mul]

private theorem thetaModulus_I_mul_re_sq_lt_one (t : ℝ) : (thetaModulus (I * t)).re ^ 2 < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [thetaModulus_undef (τ := I * t) (by simpa using ht)]
  · exact pow_lt_one₀ (thetaModulus_I_mul_re_pos ht).le (Real.thetaModulus_I_mul_re_lt_one t)
      two_ne_zero

/-- `sn(u|it) = sn(u, k)` for `t > 0` and real `u`, with the modulus `k = thetaModulus (it)`. -/
theorem jacobiSnTau_imaginaryAxis_ofReal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    jacobiSnTau (I * t) u = Real.jacobiSn (thetaModulus (I * t)).re u :=
  jacobiSnTau_ofReal (by simpa using ht) (thetaModulus_I_mul_sq t)
    (thetaModulus_I_mul_re_sq_lt_one t) u

/-- `cn(u|it) = cn(u, k)` for `t > 0` and real `u`, with the modulus `k = thetaModulus (it)`. -/
theorem jacobiCnTau_imaginaryAxis_ofReal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    jacobiCnTau (I * t) u = Real.jacobiCn (thetaModulus (I * t)).re u :=
  jacobiCnTau_ofReal (by simpa using ht) (thetaModulus_I_mul_sq t)
    (thetaModulus_I_mul_re_sq_lt_one t) u

/-- `dn(u|it) = dn(u, k)` for `t > 0` and real `u`, with the modulus `k = thetaModulus (it)`. -/
theorem jacobiDnTau_imaginaryAxis_ofReal {t : ℝ} (ht : 0 < t) (u : ℝ) :
    jacobiDnTau (I * t) u = Real.jacobiDn (thetaModulus (I * t)).re u :=
  jacobiDnTau_ofReal (by simpa using ht) (thetaModulus_I_mul_sq t)
    (thetaModulus_I_mul_re_sq_lt_one t) u

/-- `ℰ(u|it) = E(am(u, k), k)` for real `t` and `u`, with the modulus `k = thetaModulus (it)`. -/
theorem jacobiEpsilonTau_imaginaryAxis_ofReal (t u : ℝ) :
    jacobiEpsilonTau (I * t) u =
      Real.legendreE (Real.jacobiAm (thetaModulus (I * t)).re u) (thetaModulus (I * t)).re :=
  jacobiEpsilonTau_ofReal (thetaModulus_I_mul_sq t) (thetaModulus_I_mul_re_sq_lt_one t) u

/-- **`K(it) = K(k)`** for `t > 0`: the quarter period `K(it) = (π/2) θ₃²(0|it)` is Legendre's
complete integral of the first kind at the modulus `k = thetaModulus (it)`. -/
theorem jacobiK_I_mul {t : ℝ} (ht : 0 < t) :
    jacobiK (I * t) = Real.legendreK (thetaModulus (I * t)).re := by
  rw [jacobiK_def, (legendreK_thetaModulus ht).1]

/-- **`E(it) = E(k)`** for `t > 0`: the complete integral of the second kind defined by theta
functions is Legendre's complete integral at the modulus `k = thetaModulus (it)`. -/
theorem jacobiETau_I_mul {t : ℝ} (ht : 0 < t) :
    jacobiETau (I * t) = Real.legendreEc (thetaModulus (I * t)).re := by
  rw [jacobiETau_def, jacobiK_I_mul ht, jacobiEpsilonTau_imaginaryAxis_ofReal,
    Real.jacobiAm_legendreK (thetaModulus_I_mul_re_sq_lt_one t), Real.legendreEc_def]

end TauCeti
