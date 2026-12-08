/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Leading factors of real-linear maps out of `ℂ`

A family `z ↦ L z` of real-linear maps out of `ℂ` factors near `a` through a power of `z - a`
when `L z = F z ∘ (z - a) ^ k`, multiplication by `(z - a) ^ k` followed by `F z`, with `F`
continuous and nonzero at `a`. This is the shape of the derivative of a pseudoholomorphic curve
at a critical point of order `k`: `F z` spans the tangent line of the curve, including at the
critical point itself.

Off `a`, the exponent `k` and the leading value `F a` of such a factorization are unique
(`ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow`); this is the analogue for
precomposition of `ContinuousAt.eq_and_eq_of_eventuallyEq_sub_zpow_smul`. A holomorphic change
of coordinates `φ` with `φ b = a` transports a factorization of the derivative of `u` at `a` to one
of the derivative of `u ∘ φ` at `b` with the same exponent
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

/-- Precomposing a real-linear map out of `ℂ` with multiplication by a nonzero `c` does not change
its range. -/
theorem ContinuousLinearMap.range_comp_lsmul (F : ℂ →L[ℝ] V) {c : ℂ} (hc : c ≠ 0) :
    LinearMap.range (F ∘L lsmul ℝ ℂ c : ℂ →ₗ[ℝ] V) = LinearMap.range (F : ℂ →ₗ[ℝ] V) := by
  rw [ContinuousLinearMap.toLinearMap_comp]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fun w ↦ ⟨c⁻¹ * w, ?_⟩)
  simp [hc]

namespace TauCeti

/-- Cancelling a nonzero multiplier `c` from `F ∘ c = G ∘ (c * d)`, for real-linear maps `F` and
`G` out of `ℂ`, leaves `F = G ∘ d`. -/
theorem eq_comp_lsmul_of_comp_lsmul_eq {F G : ℂ →L[ℝ] V} {c d : ℂ}
    (hc : c ≠ 0) (h : F ∘L lsmul ℝ ℂ c = G ∘L lsmul ℝ ℂ (c * d)) :
    F = G ∘L lsmul ℝ ℂ d := by
  ext w
  have hw := congrArg (fun L : ℂ →L[ℝ] V ↦ L (c⁻¹ * w)) h
  simp only [comp_apply, lsmul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc] at hw
  rw [hw, comp_apply, lsmul_apply, smul_eq_mul]
  congr 1
  field_simp

end TauCeti

/-- Two factorizations `F z ∘ (z - a) ^ m` and `G z ∘ (z - a) ^ n` off `a` of the same family of
real-linear maps out of `ℂ`, with `F` and `G` continuous and nonzero at `a`, have the same exponent
and the same leading value. -/
theorem ContinuousAt.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow {a : ℂ}
    {L F G : ℂ → ℂ →L[ℝ] V} {m n : ℕ} (hF : ContinuousAt F a) (hG : ContinuousAt G a)
    (hF₀ : F a ≠ 0) (hG₀ : G a ≠ 0)
    (hLF : L =ᶠ[𝓝[≠] a] fun z ↦ F z ∘L lsmul ℝ ℂ ((z - a) ^ m))
    (hLG : L =ᶠ[𝓝[≠] a] fun z ↦ G z ∘L lsmul ℝ ℂ ((z - a) ^ n)) :
    m = n ∧ F a = G a := by
  wlog hmn : m ≤ n generalizing m n F G
  · obtain ⟨h₁, h₂⟩ := this hG hF hG₀ hF₀ hLG hLF (le_of_not_ge hmn)
    exact ⟨h₁.symm, h₂.symm⟩
  -- Off `a`, cancelling `(z - a) ^ m` gives `F z = G z ∘ (z - a) ^ (n - m)`.
  have hcancel : ∀ᶠ z in 𝓝[≠] a, F z = G z ∘L lsmul ℝ ℂ ((z - a) ^ (n - m)) := by
    filter_upwards [hLF, hLG, self_mem_nhdsWithin] with z hzF hzG hz
    refine TauCeti.eq_comp_lsmul_of_comp_lsmul_eq
      (pow_ne_zero m (sub_ne_zero.mpr hz)) ?_
    rw [← pow_add, Nat.add_sub_cancel' hmn, ← hzF, hzG]
  have hlim : Tendsto (fun z ↦ G z ∘L lsmul ℝ ℂ ((z - a) ^ (n - m))) (𝓝[≠] a) (𝓝 (F a)) :=
    (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hcancel
  have hcont : ContinuousAt (fun z ↦ G z ∘L lsmul ℝ ℂ ((z - a) ^ (n - m))) a :=
    hG.clm_comp ((lsmul ℝ ℂ).continuous.continuousAt.comp
      ((continuousAt_id.sub continuousAt_const).pow _))
  have hval := tendsto_nhds_unique hlim (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  obtain rfl : m = n := by
    by_contra hne
    apply hF₀
    rw [hval, sub_self, zero_pow (by omega), map_zero, comp_zero]
  refine ⟨rfl, ?_⟩
  rw [hval, Nat.sub_self, pow_zero]
  ext
  simp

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
    apply hF₀
    ext w
    have hc : deriv φ b ^ (k + 1) ≠ 0 := pow_ne_zero _ hφ'
    have hw := congrArg (fun L : ℂ →L[ℝ] V ↦ L ((deriv φ b ^ (k + 1))⁻¹ * w)) h0
    simpa [mul_inv_cancel_left₀ hc] using hw
  have hcomp := eventually_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt hu hφ hφb
  obtain ⟨hk, hb⟩ := hF'.eq_and_eq_of_eventuallyEq_comp_lsmul_sub_pow hG hF'₀ hG₀
    (L := fun w ↦ fderiv ℝ (u ∘ φ) w)
    ((hcomp.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ hw.fderiv)
    (huφ.mono fun w hw ↦ hw.fderiv)
  exact ⟨hk.symm, hb.symm.trans hFb⟩

end TauCeti
