/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Integrals of rapidly decreasing functions against functions of moderate growth

Let `H` be a real function on a measure space `(X, μ)`, for instance a height on an adelic group,
and let `F` be a function for which `H ^ N • F` is integrable for every natural number `N`. This is
rapid decay of `F` in the mean. Then the product of `F` with every measurable function of moderate
growth with respect to `H` is integrable. If a family `G s` of such functions is holomorphic in `s`
and of moderate growth locally uniformly in `s`, the integral `∫ F • G s ∂μ` is holomorphic in `s`.
No condition on `H` is needed. These statements give the convergence and the continuation of
integrals of cusp forms against Eisenstein series.

## Main results

* `TauCeti.HasModerateGrowth.integrable_smul`: integrability of `F • G` for `G` of moderate growth.
* `TauCeti.analyticOnNhd_integral_smul_of_moderateGrowth`: the integral of `F • G s` is analytic in
  a parameter `s` in an open subset of a finite-dimensional complex vector space.
* `TauCeti.differentiable_integral_smul_of_moderateGrowth`: for a complex parameter the integral is
  entire if the growth of `G s` is uniform in vertical strips.
-/

public section

open MeasureTheory Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ}

/-- If `H ^ N • F` is integrable for every `N`, then `F • G` is integrable for every measurable
function `G` of moderate growth with respect to `H`. -/
theorem HasModerateGrowth.integrable_smul {R E : Type*} [NormedRing R] [NormedSpace ℝ R]
    [NormedAddCommGroup E] [Module R E] [IsBoundedSMul R E] {F : X → R} {G : X → E}
    (hG : HasModerateGrowth H G) (hGm : AEStronglyMeasurable G μ)
    (hF : ∀ N : ℕ, Integrable (fun x ↦ H x ^ N • F x) μ) : Integrable (fun x ↦ F x • G x) μ := by
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 hG
  have hFm : AEStronglyMeasurable F μ := by simpa using (hF 0).aestronglyMeasurable
  refine (((hF 0).norm.add (hF ⌈n⌉₊).norm).const_mul C).mono' (hFm.smul hGm) (.of_forall fun x ↦ ?_)
  have hH : H x ^ n ≤ 1 + |H x| ^ ⌈n⌉₊ := by
    refine (le_abs_self _).trans ((Real.abs_rpow_le_abs_rpow _ _).trans ?_)
    obtain h0 | h0 := (abs_nonneg (H x)).eq_or_lt
    · rw [← h0]
      exact (Real.rpow_le_one le_rfl zero_le_one hn).trans (le_add_of_nonneg_right (by positivity))
    · simpa using Real.rpow_le_rpow_add_rpow_of_mem_Icc h0 ⟨hn, Nat.le_ceil n⟩
  calc ‖F x • G x‖ ≤ ‖F x‖ * (C * (1 + |H x| ^ ⌈n⌉₊)) :=
        (norm_smul_le _ _).trans (by gcongr; exact (h x).trans (by gcongr))
    _ = C * (‖H x ^ 0 • F x‖ + ‖H x ^ ⌈n⌉₊ • F x‖) := by
        simp only [norm_smul, norm_pow, Real.norm_eq_abs, pow_zero]
        ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : X → ℂ}

/-- **Holomorphic dependence of integrals against functions of moderate growth.** Let `H ^ N • F` be
integrable for every `N`, and let `G s` be measurable functions which are holomorphic in `s` and of
moderate growth with respect to `H` locally uniformly in `s`, for `s` in an open subset `U` of a
finite-dimensional complex vector space. Then `∫ F • G s ∂μ` is analytic in `s ∈ U`. -/
theorem analyticOnNhd_integral_smul_of_moderateGrowth {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : V → X → E} {U : Set V} (hU : IsOpen U)
    (hF : ∀ N : ℕ, Integrable (fun x ↦ H x ^ N • F x) μ)
    (hGm : ∀ s ∈ U, AEStronglyMeasurable (G s) μ)
    (hG : ∀ s ∈ U, ∃ t ∈ 𝓝 s, ∃ (C : ℝ) (N : ℕ), ∀ᵐ x ∂μ, ∀ y ∈ t, ‖G y x‖ ≤ C * H x ^ N)
    (hd : ∀ᵐ x ∂μ, DifferentiableOn ℂ (G · x) U) :
    AnalyticOnNhd ℂ (fun s ↦ ∫ x, F x • G s x ∂μ) U := by
  have hFm : AEStronglyMeasurable F μ := by simpa using (hF 0).aestronglyMeasurable
  refine analyticOnNhd_integral_of_dominated hU (fun s hs ↦ hFm.smul (hGm s hs)) (fun s hs ↦ ?_)
    (hd.mono fun x hx ↦ hx.const_smul (F x))
  obtain ⟨t, ht, C, N, h⟩ := hG s hs
  refine ⟨t, ht, _, (hF N).norm.const_mul |C|, h.mono fun x hx y hy ↦ ?_⟩
  calc ‖F x • G y x‖ ≤ ‖F x‖ * |C * H x ^ N| := by
        rw [norm_smul]
        gcongr
        exact (hx y hy).trans (le_abs_self _)
    _ = |C| * ‖H x ^ N • F x‖ := by
        rw [abs_mul, norm_smul, Real.norm_eq_abs]
        ring

/-- If `H ^ N • F` is integrable for every `N`, and `G s` are measurable functions which are, almost
everywhere on `X`, entire in `s ∈ ℂ` and of moderate growth with respect to `H` uniformly for `s` in
vertical strips, then `∫ F • G s ∂μ` is an entire function of `s`. -/
theorem differentiable_integral_smul_of_moderateGrowth {G : ℂ → X → E}
    (hF : ∀ N : ℕ, Integrable (fun x ↦ H x ^ N • F x) μ)
    (hGm : ∀ s, AEStronglyMeasurable (G s) μ)
    (hG : ∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ᵐ x ∂μ, ∀ s : ℂ, s.re ∈ Set.Icc a b →
      ‖G s x‖ ≤ C * H x ^ N)
    (hd : ∀ᵐ x ∂μ, Differentiable ℂ (G · x)) :
    Differentiable ℂ fun s ↦ ∫ x, F x • G s x ∂μ := by
  refine fun s ↦ (analyticOnNhd_integral_smul_of_moderateGrowth isOpen_univ hF (fun s _ ↦ hGm s)
    (fun s _ ↦ ?_) (hd.mono fun x hx ↦ hx.differentiableOn) s trivial).differentiableAt
  obtain ⟨C, N, h⟩ := hG (s.re - 1) (s.re + 1)
  exact ⟨Complex.re ⁻¹' Set.Icc (s.re - 1) (s.re + 1), Complex.continuous_re.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith)), C, N, h.mono fun x hx t ht ↦ hx t ht⟩

end TauCeti
