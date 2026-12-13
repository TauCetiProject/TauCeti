/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TauCeti.Analysis.Normed.Operator.LeadingFactor
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Leading factors of real-linear maps out of `ℂ` under a change of coordinates

A family `z ↦ L z` of real-linear maps out of `ℂ` factors near `a` through a power of `z - a`
when `L z = F z ∘ (z - a) ^ k`, multiplication by `(z - a) ^ k` followed by `F z`, with `F`
continuous and nonzero at `a`. This is the shape of the derivative of a pseudoholomorphic curve
at a critical point of order `k`: `F z` spans the tangent line of the curve, including at the
critical point itself. Off `a`, the exponent `k` and the leading value `F a` of such a
factorization are unique (`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`, in
`TauCeti.Analysis.Normed.Operator.LeadingFactor`).

A holomorphic change of coordinates `φ` with `φ b = a` transports a factorization of the
derivative of `u` at `a` to one of the derivative of `u ∘ φ` at `b` with the same exponent
(`TauCeti.eventually_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt`). When `φ' b ≠ 0`, every
factorization of the derivative of `u ∘ φ` at `b` therefore has the exponent `k` and the leading
value `F a ∘ φ' b ^ (k + 1)` (`TauCeti.eq_and_eq_of_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt`),
whose range is the range of `F a` (`ContinuousLinearMap.range_comp_lsmul`). So both the order of a
critical point and its tangent line are independent of the holomorphic coordinate.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in
  dimension four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the order of a critical point and
  the generalized tangent bundle).
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace TauCeti

/-- **Reparametrizing a factorization of a derivative.** If the derivative of `u` factors near `a`
as `F z ∘ (z - a) ^ k` and `φ` is holomorphic at `b` with `φ b = a`, then the derivative of
`u ∘ φ` factors near `b` as `(F (φ w) ∘ h w) ∘ (w - b) ^ k`, with the holomorphic multiplier
`h w = (dslope φ b w) ^ k * φ' w`. -/
theorem eventually_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt {u : ℂ → V} {F : ℂ → ℂ →L[ℝ] V}
    {φ : ℂ → ℂ} {a b : ℂ} {k : ℕ}
    (hu : ∀ᶠ z in 𝓝 a, HasFDerivAt u (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) z)
    (hφ : AnalyticAt ℂ φ b) (hφb : φ b = a) :
    ∀ᶠ w in 𝓝 b, HasFDerivAt (u ∘ φ)
      ((F (φ w) ∘L lsmul ℝ ℂ (dslope φ b w ^ k * deriv φ w)) ∘L lsmul ℝ ℂ ((w - b) ^ k)) w := by
  subst hφb
  have hu' : ∀ᶠ w in 𝓝 b, HasFDerivAt u (F (φ w) ∘L lsmul ℝ ℂ ((φ w - φ b) ^ k)) (φ w) :=
    hφ.continuousAt.tendsto.eventually hu
  filter_upwards [hu', hφ.eventually_analyticAt] with w huw hφw
  refine (huw.comp w
    (hφw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
  have hsub : φ w - φ b = (w - b) * dslope φ b w := by
    rw [← sub_smul_dslope φ b w, smul_eq_mul]
  ext x
  simp only [comp_apply, lsmul_apply, smul_eq_mul, coe_restrictScalars', toSpanSingleton_apply,
    hsub, mul_pow]
  congr 1
  ring

/-- **The order and leading value of a factorization are independent of the coordinate.**
Let the derivative of `u` factor near `a` as `F z ∘ (z - a) ^ k` with `F` continuous and nonzero at
`a`, and let `φ` be holomorphic at `b` with `φ b = a` and `φ' b ≠ 0`. Then every factorization
`G w ∘ (w - b) ^ n` off `b` of the derivative of `u ∘ φ`, with `G` continuous and nonzero at `b`,
has the same exponent `n = k` and the leading value `G b = F a ∘ φ' b ^ (k + 1)`, which has the
range of `F a` by `ContinuousLinearMap.range_comp_lsmul`. -/
theorem eq_and_eq_of_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt {u : ℂ → V}
    {F G : ℂ → ℂ →L[ℝ] V} {φ : ℂ → ℂ} {a b : ℂ} {k n : ℕ}
    (hu : ∀ᶠ z in 𝓝 a, HasFDerivAt u (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) z)
    (hF : ContinuousAt F a) (hF₀ : F a ≠ 0)
    (hφ : AnalyticAt ℂ φ b) (hφb : φ b = a) (hφ' : deriv φ b ≠ 0)
    (huφ : ∀ᶠ w in 𝓝[≠] b, HasFDerivAt (u ∘ φ) (G w ∘L lsmul ℝ ℂ ((w - b) ^ n)) w)
    (hG : ContinuousAt G b) (hG₀ : G b ≠ 0) :
    n = k ∧ G b = F a ∘L lsmul ℝ ℂ (deriv φ b ^ (k + 1)) := by
  set h : ℂ → ℂ := fun w ↦ dslope φ b w ^ k * deriv φ w with hh
  have hh_cont : ContinuousAt h b :=
    ((continuousAt_dslope_same.mpr hφ.differentiableAt).pow k).mul hφ.deriv.continuousAt
  have hhb : h b = deriv φ b ^ (k + 1) := by
    simp only [hh, dslope_same, pow_succ]
  have hF' : ContinuousAt (fun w ↦ F (φ w) ∘L lsmul ℝ ℂ (h w)) b :=
    ((hφb ▸ hF).comp hφ.continuousAt).clm_comp
      ((lsmul ℝ ℂ).continuous.continuousAt.comp hh_cont)
  have hFb : F (φ b) ∘L lsmul ℝ ℂ (h b) = F a ∘L lsmul ℝ ℂ (deriv φ b ^ (k + 1)) := by
    rw [hφb, hhb]
  have hF'₀ : F (φ b) ∘L lsmul ℝ ℂ (h b) ≠ 0 := by
    rw [hFb]
    intro h0
    have h1 := eq_comp_lsmul_of_comp_lsmul_eq (G := (0 : ℂ →L[ℝ] V)) (d := (1 : ℂ))
      (pow_ne_zero (k + 1) hφ') (by simpa using h0)
    exact hF₀ (by simpa using h1)
  have hcomp := eventually_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt hu hφ hφb
  obtain ⟨hk, hb⟩ := hF'.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow hG hF'₀ hG₀
    (L := fun w ↦ fderiv ℝ (u ∘ φ) w)
    ((hcomp.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ hw.fderiv)
    (huφ.mono fun w hw ↦ hw.fderiv)
  exact ⟨hk.symm, hb.symm.trans hFb⟩

end TauCeti
