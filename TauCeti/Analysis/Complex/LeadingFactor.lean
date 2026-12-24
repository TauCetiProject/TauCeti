/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Order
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

Composing with a holomorphic map `φ` that has local degree `e ≥ 1` at `b`, with `φ b = a`, turns a
factorization with exponent `k` at `a` into one with exponent `(e - 1) + e * k` at `b`
(`TauCeti.exists_hasFDerivAt_comp_comp_lsmul_sub_pow_of_analyticOrderAt`,
`TauCeti.leadingOrder_fderiv_comp_of_analyticOrderAt`): a critical point of order `k` pulled back
by a branch point of multiplicity `e` has order `(e - 1) + e * k`. The leading range does not change
(`TauCeti.leadingRange_fderiv_comp_of_analyticOrderAt`): the tangent line of the curve at the branch
point is that at its image.

For a holomorphic map `f : ℂ → W` into a complex normed space, the derivative is
`df_z w = w • f' z`, and a factorization `f' z = (z - a) ^ n • g z` with `g a ≠ 0` is one of `df`.
So the leading order of `df` at `a` is the order of vanishing of `f'` at `a`
(`TauCeti.leadingOrder_fderiv_eq_analyticOrderNatAt_deriv`).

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

/-- **Composing a factorization of a derivative with a holomorphic map.** Let the derivative of
`u` factor near `a` as `F z ∘ (z - a) ^ k`, with `F` continuous at `a`, and let `φ - a` vanish to
order `e ≥ 1` at `b`, so that `φ` is analytic at `b` with `φ b = a`. Then the derivative of
`u ∘ φ` factors near `b` as `G w ∘ (w - b) ^ ((e - 1) + e * k)`, with `G` continuous at `b` and
leading value `G b = F a ∘ c` for a nonzero complex number `c`. -/
theorem exists_hasFDerivAt_comp_comp_lsmul_sub_pow_of_analyticOrderAt {u : ℂ → V}
    {F : ℂ → ℂ →L[ℝ] V} {φ : ℂ → ℂ} {a b : ℂ} {k e : ℕ}
    (hu : ∀ᶠ z in 𝓝 a, HasFDerivAt u (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) z)
    (hF : ContinuousAt F a) (he : analyticOrderAt (fun w ↦ φ w - a) b = e) (he₀ : e ≠ 0) :
    ∃ G : ℂ → ℂ →L[ℝ] V, ContinuousAt G b ∧ (∃ c : ℂ, c ≠ 0 ∧ G b = F a ∘L lsmul ℝ ℂ c) ∧
      ∀ᶠ w in 𝓝 b, HasFDerivAt (u ∘ φ) (G w ∘L lsmul ℝ ℂ ((w - b) ^ (e - 1 + e * k))) w := by
  -- A positive order forces `φ - a` to be analytic at `b` and to vanish there.
  have hφa : AnalyticAt ℂ (fun w ↦ φ w - a) b := by
    by_contra h
    rw [analyticOrderAt_of_not_analyticAt h] at he
    exact he₀ (by exact_mod_cast he.symm)
  have hφ : AnalyticAt ℂ φ b := by simpa using hφa.fun_add (analyticAt_const (v := a))
  obtain rfl : φ b = a :=
    sub_eq_zero.1 (hφa.analyticOrderAt_ne_zero.1 (by rw [he]; exact_mod_cast he₀))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₀
  -- `φ w - φ b = (w - b) ^ (n + 1) * h w` and `φ' w = (w - b) ^ n * h₂ w`, with `h b` and `h₂ b`
  -- nonzero.
  obtain ⟨h, hh, hh₀, hφh⟩ := hφa.analyticOrderAt_eq_natCast.1 he
  have hd : analyticOrderAt (deriv φ) b = n := by
    simpa using analyticOrderAt_deriv_of_pos hφa (n := n) (by rw [he, Nat.cast_succ])
  obtain ⟨h₂, hh₂, hh₂₀, hφ'⟩ := hφ.deriv.analyticOrderAt_eq_natCast.1 hd
  refine ⟨fun w ↦ F (φ w) ∘L lsmul ℝ ℂ (h w ^ k * h₂ w), ?_,
    ⟨h b ^ k * h₂ b, mul_ne_zero (pow_ne_zero _ hh₀) hh₂₀, rfl⟩, ?_⟩
  · exact (hF.comp hφ.continuousAt).clm_comp ((lsmul ℝ ℂ).continuous.continuousAt.comp
      ((hh.continuousAt.pow k).mul hh₂.continuousAt))
  · have hu' : ∀ᶠ w in 𝓝 b, HasFDerivAt u (F (φ w) ∘L lsmul ℝ ℂ ((φ w - φ b) ^ k)) (φ w) :=
      hφ.continuousAt.tendsto.eventually hu
    -- By the chain rule, the derivative at `w` is `F (φ w)` after multiplication by
    -- `(φ w - φ b) ^ k * φ' w = (w - b) ^ (n + (n + 1) * k) * (h w ^ k * h₂ w)`.
    filter_upwards [hu', hφ.eventually_analyticAt, hφh, hφ'] with w huw hφw hw hw'
    refine (huw.comp w
      (hφw.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
    ext x
    simp only [comp_apply, lsmul_apply, smul_eq_mul, coe_restrictScalars', toSpanSingleton_apply,
      hw, hw', Nat.succ_sub_one]
    congr 1
    ring

/-- **The leading order of a composite with a holomorphic map.** Let the derivative of `u` factor
near `a` as `F z ∘ (z - a) ^ k`, with `F` continuous and nonzero at `a`, and let `φ - a` vanish to
order `e ≥ 1` at `b`. Then the leading order at `b` of the derivative of `u ∘ φ` is
`(e - 1) + e * k`. For `e = 1` the order is unchanged, as in
`TauCeti.eq_and_eq_of_hasFDerivAt_comp_lsmul_sub_pow_of_analyticAt`. -/
theorem leadingOrder_fderiv_comp_of_analyticOrderAt {u : ℂ → V} {F : ℂ → ℂ →L[ℝ] V}
    {φ : ℂ → ℂ} {a b : ℂ} {k e : ℕ}
    (hu : ∀ᶠ z in 𝓝 a, HasFDerivAt u (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) z)
    (hF : ContinuousAt F a) (hF₀ : F a ≠ 0)
    (he : analyticOrderAt (fun w ↦ φ w - a) b = e) (he₀ : e ≠ 0) :
    leadingOrder (fderiv ℝ (u ∘ φ)) b = e - 1 + e * k := by
  obtain ⟨G, hG, ⟨c, hc, hGc⟩, hG'⟩ :=
    exists_hasFDerivAt_comp_comp_lsmul_sub_pow_of_analyticOrderAt hu hF he he₀
  exact leadingOrder_eq hG (hGc ▸ (comp_lsmul_eq_zero_iff _ hc).not.2 hF₀)
    ((hG'.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ hw.fderiv)

/-- **The leading range of a composite with a holomorphic map.** Let the derivative of `u` factor
near `a` as `F z ∘ (z - a) ^ k`, with `F` continuous and nonzero at `a`, and let `φ - a` vanish to
order `e ≥ 1` at `b`. Then the leading range at `b` of the derivative of `u ∘ φ` is the range of
`F a`, the leading range at `a` of the derivative of `u`: composing with a branched holomorphic map
does not change the tangent line of a curve. -/
theorem leadingRange_fderiv_comp_of_analyticOrderAt {u : ℂ → V} {F : ℂ → ℂ →L[ℝ] V}
    {φ : ℂ → ℂ} {a b : ℂ} {k e : ℕ}
    (hu : ∀ᶠ z in 𝓝 a, HasFDerivAt u (F z ∘L lsmul ℝ ℂ ((z - a) ^ k)) z)
    (hF : ContinuousAt F a) (hF₀ : F a ≠ 0)
    (he : analyticOrderAt (fun w ↦ φ w - a) b = e) (he₀ : e ≠ 0) :
    leadingRange (fderiv ℝ (u ∘ φ)) b = (F a).range := by
  obtain ⟨G, hG, ⟨c, hc, hGc⟩, hG'⟩ :=
    exists_hasFDerivAt_comp_comp_lsmul_sub_pow_of_analyticOrderAt hu hF he he₀
  rw [leadingRange_eq hG (hGc ▸ (comp_lsmul_eq_zero_iff _ hc).not.2 hF₀)
    ((hG'.filter_mono nhdsWithin_le_nhds).mono fun w hw ↦ hw.fderiv), hGc]
  exact range_comp_lsmul _ hc

/-- **The leading order of the derivative of a holomorphic map.** Let `f : ℂ → W`, a map into a
complex Banach space, be analytic at `a`. Then the leading order at `a` of the real derivative of
`f` is the order of vanishing of its complex derivative `f'` at `a`; both are `0` when `f'`
vanishes identically near `a`. -/
theorem leadingOrder_fderiv_eq_analyticOrderNatAt_deriv {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {f : ℂ → W} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    leadingOrder (fderiv ℝ f) a = analyticOrderNatAt (deriv f) a := by
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z :=
    hf.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt
  by_cases h : analyticOrderAt (deriv f) a = ⊤
  · -- If `f'` vanishes near `a`, so does the real derivative, and both orders are `0`.
    have h0 : fderiv ℝ f =ᶠ[𝓝[≠] a] 0 := by
      filter_upwards [nhdsWithin_le_nhds (analyticOrderAt_eq_top.1 h), nhdsWithin_le_nhds hd]
        with z hz hdz
      ext w
      rw [hdz.fderiv_restrictScalars ℝ]
      simp [hz]
    rw [leadingOrder_congr h0, leadingOrder_zero, analyticOrderNatAt, h, ENat.toNat_top]
  obtain ⟨g, hg, hg₀, hfg⟩ := hf.deriv.analyticOrderAt_ne_top.mp h
  -- The real derivative at `z` is `w ↦ w • f' z = ((z - a) ^ n * w) • g z`.
  refine leadingOrder_eq (F := fun z ↦ (toSpanSingleton ℂ (g z)).restrictScalars ℝ) ?_ ?_ ?_
  · exact ((continuous_restrictScalars (𝕜 := ℂ) (𝕜' := ℝ)).comp
      (toSpanSingletonCLE (𝕜 := ℂ) (E := W)).continuous).continuousAt.comp hg.continuousAt
  · intro h₀
    exact hg₀ (by simpa using congr($h₀ (1 : ℂ)))
  · filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hd] with z hz hdz
    ext w
    rw [hdz.fderiv_restrictScalars ℝ]
    simp [hz, smul_smul, mul_comm]

end TauCeti
