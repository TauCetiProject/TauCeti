/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy

/-!
# Joint holomorphy of Euler's integral in its parameters

Euler's integral `∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt` (DLMF 15.6.1) is holomorphic in
`(a, b, c, z)` jointly, as a function on `ℂ × ℂ × ℂ × ℂ`, on the region where `0 < re b < re c`
and `1 - z ∈ Complex.slitPlane`. So is its normalization `Complex.eulerIntegral` by
`(Γ(b) Γ(c - b))⁻¹`, whose prefactor is entire. For fixed `b`, `c` the holomorphy in `(a, z)` is
`Complex.analyticOnNhd_eulerIntegral`.

The argument applies to any Beta-weighted integral
`∫₀¹ t^(b q - 1) (1-t)^(c q - b q - 1) K q t dt` whose exponents and kernel depend holomorphically
on a parameter `q`, `Complex.analyticOnNhd_integral_betaIntegrand_mul`, and Euler's integral is
the kernel `(1 - zt)^(-a)`. For each `t ∈ (0, 1)` the integrand is holomorphic in `q`. Near a
point `q₀` of the region it is bounded by `C t^(β-1) (1-t)^(γ-1)`, a Beta integrand, with
`β = re b q₀ / 2`, `γ = re (c q₀ - b q₀) / 2`, and `C` a bound for the kernel on a compact
neighbourhood. Holomorphy then follows from `TauCeti.analyticOnNhd_integral_of_dominated`.

The proof is adapted from the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/ParameterHolomorphy.lean`.

## Main results

* `Complex.analyticOnNhd_integral_betaIntegrand_mul`: a Beta-weighted integral with a continuous
  kernel is holomorphic in parameters on which its exponents and kernel depend holomorphically.
* `Complex.analyticOnNhd_integral_eulerIntegrand_joint`: the unnormalized integral is jointly
  holomorphic in `(a, b, c, z)`.
* `Complex.analyticOnNhd_eulerIntegral_joint`: so is `Complex.eulerIntegral`.

## References

* NIST Digital Library of Mathematical Functions, §15.6, equation 15.6.1.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Complex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- Near a point `q₀` of the region `0 < re b q < re c q`, `q ∈ U`, the Beta-weighted integrand
`t ^ (b q - 1) (1 - t) ^ (c q - b q - 1) K q t` is bounded for `t ∈ (0, 1)`, uniformly in `q`, by
an integrable function of `t`, when the kernel `K` is continuous on `[0, 1] × U`. -/
private theorem exists_bound_betaIntegrand_mul {b c : V → ℂ} (hb : Continuous b)
    (hc : Continuous c) {K : V → ℝ → ℂ} {U : Set V} (hU : IsOpen U)
    (hK : ContinuousOn (fun p : ℝ × V ↦ K p.2 p.1) (Icc 0 1 ×ˢ U)) {q₀ : V}
    (hb₀ : 0 < (b q₀).re) (hbc₀ : (b q₀).re < (c q₀).re) (hq₀ : q₀ ∈ U) :
    ∃ N ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound (volume.restrict (Ioo 0 1)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ q ∈ N,
        ‖(t : ℂ) ^ (b q - 1) * (1 - (t : ℂ)) ^ (c q - b q - 1) * K q t‖ ≤ bound t := by
  have : ProperSpace V := FiniteDimensional.proper_rclike ℂ V
  -- A closed ball around `q₀` inside `U`, on which the kernel is bounded.
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  have hρ : closedBall q₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall q₀ (ε / 2)))
    |>.exists_bound_of_continuousOn (hK.mono (prod_mono subset_rfl hρ))
  set β := (b q₀).re / 2
  set γ := (c q₀ - b q₀).re / 2
  have hβ : 0 < β := half_pos hb₀
  have hγ : 0 < γ := half_pos (by simpa using sub_pos.mpr hbc₀)
  -- Lower exponents bound complex powers of numbers in `(0, 1)`.
  have hpow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {w : ℂ} {δ : ℝ} (hw : δ ≤ w.re) :
      ‖(x : ℂ) ^ (w - 1)‖ ≤ ‖(x : ℂ) ^ ((δ : ℂ) - 1)‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by simpa using hw)
  refine ⟨{q | β ≤ (b q).re ∧ γ ≤ (c q - b q).re ∧ q ∈ closedBall q₀ (ε / 2)}, ?_,
    fun t ↦ ‖(t : ℂ) ^ ((β : ℂ) - 1) * (1 - (t : ℂ)) ^ ((γ : ℂ) - 1)‖ * C, ?_, ?_⟩
  · have h1 : ∀ᶠ q in 𝓝 q₀, β < (b q).re :=
      ((continuous_re.comp hb).tendsto _).eventually_const_lt (half_lt_self hb₀)
    have h2 : ∀ᶠ q in 𝓝 q₀, γ < (c q - b q).re :=
      ((continuous_re.comp (hc.sub hb)).tendsto _).eventually_const_lt
        (half_lt_self (by simpa using sub_pos.mpr hbc₀))
    filter_upwards [h1, h2, closedBall_mem_nhds q₀ (half_pos hε)] with q hq1 hq2 hq3
    exact ⟨hq1.le, hq2.le, hq3⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent (by simpa using hβ) (by simpa using hγ))).norm.mul_const C
  · rintro t ht q ⟨hqb, hqc, hq⟩
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hone : 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    dsimp only
    rw [norm_mul, norm_mul, hone, norm_mul (_ ^ ((β : ℂ) - 1))]
    gcongr
    · exact hpow ht hqb
    · exact hpow ht' hqc
    · exact hC (t, q) ⟨Ioo_subset_Icc_self ht, hq⟩

/-- **Holomorphy of Beta-weighted integrals in parameters.** Let the exponents `b`, `c` depend
holomorphically on `q` in a finite-dimensional space, and let the kernel `K` be continuous on
`[0, 1] × U`, `U` open, and holomorphic in `q ∈ U` for each `t ∈ (0, 1)`. Then
`q ↦ ∫₀¹ t ^ (b q - 1) (1 - t) ^ (c q - b q - 1) K q t dt` is analytic on the region
`0 < re b q < re c q`, `q ∈ U`. -/
theorem analyticOnNhd_integral_betaIntegrand_mul {b c : V → ℂ} (hb : Differentiable ℂ b)
    (hc : Differentiable ℂ c) {K : V → ℝ → ℂ} {U : Set V} (hU : IsOpen U)
    (hK : ContinuousOn (fun p : ℝ × V ↦ K p.2 p.1) (Icc 0 1 ×ˢ U))
    (hKd : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableOn ℂ (K · t) U) :
    AnalyticOnNhd ℂ (fun q ↦ ∫ t : ℝ in 0..1,
        (t : ℂ) ^ (b q - 1) * (1 - (t : ℂ)) ^ (c q - b q - 1) * K q t)
      {q | 0 < (b q).re ∧ (b q).re < (c q).re ∧ q ∈ U} := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine TauCeti.analyticOnNhd_integral_of_dominated ?_ ?_ ?_ ?_
  · have hb' : Continuous fun q ↦ (b q).re := continuous_re.comp hb.continuous
    have hc' : Continuous fun q ↦ (c q).re := continuous_re.comp hc.continuous
    exact (isOpen_lt continuous_const hb').inter ((isOpen_lt hb' hc').inter hU)
  · rintro q ⟨hq0, hqc, hq⟩
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((betaIntegral_convergent hq0 (by simpa using sub_pos.mpr hqc)).mul_continuousOn
        ?_)).aestronglyMeasurable
    rw [uIcc_of_le zero_le_one]
    exact hK.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hq⟩
  · rintro q ⟨hq0, hqc, hq⟩
    obtain ⟨N, hN, bound, hbi, hbound⟩ :=
      exists_bound_betaIntegrand_mul hb.continuous hc.continuous hU hK hq0 hqc hq
    exact ⟨N, hN, bound, hbi, (ae_restrict_mem measurableSet_Ioo).mono hbound⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have h1 : 1 - (t : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith [ht.2]
    refine (Differentiable.differentiableOn ?_).mul ((hKd t ht).mono fun q hq ↦ hq.2.2)
    exact ((hb.sub_const 1).const_cpow (Or.inl h0)).mul
      (((hc.sub hb).sub_const 1).const_cpow (Or.inl h1))

/-- Euler's integral `∫₀¹ t^(b-1) (1-t)^(c-b-1) (1-zt)^(-a) dt` is jointly holomorphic in
`(a, b, c, z)` on the region `0 < re b < re c`, `1 - z ∈ slitPlane`. -/
theorem analyticOnNhd_integral_eulerIntegrand_joint :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ ↦ ∫ t : ℝ in 0..1, (t : ℂ) ^ (q.2.1 - 1) *
        (1 - (t : ℂ)) ^ (q.2.2.1 - q.2.1 - 1) * (1 - q.2.2.2 * t) ^ (-q.1))
      {q | 0 < q.2.1.re ∧ q.2.1.re < q.2.2.1.re ∧ 1 - q.2.2.2 ∈ slitPlane} := by
  refine analyticOnNhd_integral_betaIntegrand_mul (b := fun q : ℂ × ℂ × ℂ × ℂ ↦ q.2.1)
    (c := fun q ↦ q.2.2.1) (K := fun q t ↦ (1 - q.2.2.2 * t) ^ (-q.1))
    (U := {q | 1 - q.2.2.2 ∈ slitPlane})
    (by fun_prop) (by fun_prop) (isOpen_slitPlane.preimage (by fun_prop)) ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
    exact ContinuousAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_mul_ofReal_mem_slitPlane hp.2 hp.1)
  · intro t ht q hq
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.cpow (by fun_prop) (by fun_prop)
      (one_sub_mul_ofReal_mem_slitPlane hq (Ioo_subset_Icc_self ht))

/-- Euler's normalized integral `Complex.eulerIntegral` is jointly holomorphic in `(a, b, c, z)`
on the region `0 < re b < re c`, `1 - z ∈ slitPlane`. -/
theorem analyticOnNhd_eulerIntegral_joint :
    AnalyticOnNhd ℂ (fun q : ℂ × ℂ × ℂ × ℂ ↦ eulerIntegral q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | 0 < q.2.1.re ∧ q.2.1.re < q.2.2.1.re ∧ 1 - q.2.2.2 ∈ slitPlane} := by
  have hG : Differentiable ℂ fun q : ℂ × ℂ × ℂ × ℂ ↦ (Gamma q.2.1 * Gamma (q.2.2.1 - q.2.1))⁻¹ := by
    simp only [mul_inv]
    exact (differentiable_one_div_Gamma.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.comp (by fun_prop))
  simp only [eulerIntegral_def]
  exact ((hG.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ).mono
    (subset_univ _)).mul analyticOnNhd_integral_eulerIntegrand_joint

end Complex
