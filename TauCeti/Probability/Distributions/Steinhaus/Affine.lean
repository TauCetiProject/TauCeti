/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Asymptotics.SecondOrder
import TauCeti.Analysis.Complex.OneAddOfRealMul.Rpow
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Distributions.Steinhaus.Holomorphic
import TauCeti.RingTheory.Binomial

/-!
# Affine functions of one uniform phase

For a uniform phase `z` (`TauCeti.Probability.phaseLaw`) and vectors `x`, `y` of a nonzero
complex normed space, the dilation `x + z • y ↦ x + ρ z • y` is contractive from `Lᵖ` to `L^q`,
`0 < p ≤ q`, exactly when `ρ ^ 2 * q ≤ p`
(`TauCeti.Probability.forall_eLpNorm_add_mul_smul_phaseLaw_le_iff`). The sufficiency
(`TauCeti.Probability.eLpNorm_add_mul_smul_phaseLaw_le`) is the contractivity of dilations of
holomorphic functions on the unit disc, applied to `x + z • y`. The rest of the file proves the
necessity.

The case `p = q` extends to random vectors `Y` and `N` that need not be independent. If the `Lᵖ`
norm of `Y + c • N` depends only on `‖c‖`, then it is nondecreasing in `‖c‖`
(`MeasureTheory.AEStronglyMeasurable.eLpNorm_add_smul_mono_of_phase_invariant`).

On the complex line through a unit vector the affine function `1 + t z` has moments
`𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)`
(`TauCeti.Probability.isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub`), so its `Lᵖ` norm is
`1 + p / 4 * t ^ 2 + o(t ^ 2)` (`TauCeti.Probability.isLittleO_eLpNorm_one_add_mul_phaseLaw_sub`).
Comparing these expansions at `ρ t` and `t` for small `t` gives the threshold
`TauCeti.Probability.sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le`.

The moment expansion comes from `|1 + t z| ^ 2 = 1 + u` with `u = 2 t Re z + t ^ 2`, the
binomial expansion of `(1 + u) ^ (p / 2)` to second order
(`Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le`), and the moments
`𝔼 Re z = 0` and `𝔼 (Re z) ^ 2 = 1 / 2`. The passage to the `Lᵖ` norm and the comparison of the
two expansions use `Asymptotics.IsLittleO.rpow_sub_one_add_mul` and
`Asymptotics.IsLittleO.sq_mul_le_of_le`. The argument adapts the sharpness proof of Bonami's
two-point inequality for a random sign (`TauCeti.isLittleO_twoPointNorm_one_sub` and
`TauCeti.twoPointNorm_mul_le_iff`) to a uniform phase.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.6.4 and Theorem 6.6.5, pp. 50–51.
-/

public section

open Asymptotics Filter MeasureTheory Topology

namespace TauCeti.Probability

/-- A quadratic polynomial in the real part of a uniform phase is integrable. -/
private lemma integrable_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    Integrable (fun z : ℂ ↦ α + β * z.re + γ * z.re ^ 2) phaseLaw :=
  memLp_one_iff_integrable.1 (ContinuousOn.memLp_phaseLaw (by fun_prop) 1)

/-- The mean of a quadratic polynomial in the real part of a uniform phase. -/
private lemma integral_add_mul_re_add_mul_re_sq_phaseLaw (α β γ : ℝ) :
    ∫ z, (α + β * z.re + γ * z.re ^ 2) ∂phaseLaw = α + γ / 2 := by
  have hre := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 1 0
  have hre2 := integrable_add_mul_re_add_mul_re_sq_phaseLaw 0 0 1
  simp only [zero_add, one_mul, zero_mul, add_zero] at hre hre2
  have hlin : Integrable (fun z : ℂ ↦ α + β * z.re) phaseLaw :=
    (integrable_const α).add (hre.const_mul β)
  rw [integral_add hlin (hre2.const_mul γ),
    integral_add (integrable_const α) (hre.const_mul β), integral_const_mul,
    integral_const_mul, integral_re_phaseLaw, integral_re_sq_phaseLaw]
  simp
  ring

/-- Pointwise second-order Taylor bound on the unit circle. With `u = 2 t Re z + t ^ 2`, the
quadratic Taylor polynomial `1 + (p / 2) u + p (p - 2) / 8 u ^ 2` of
`|1 + t z| ^ p = (1 + u) ^ (p / 2)` from
`Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le` is written as a polynomial in
`Re z`. -/
private lemma exists_abs_norm_one_add_mul_rpow_sub_le (p : ℝ) :
    ∃ C δ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ z : ℂ, ‖z‖ = 1 →
      |‖1 + (t : ℂ) * z‖ ^ p - ((1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
        (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2)| ≤
        C * |t| ^ 3 := by
  obtain ⟨C, δ, hδ, hC⟩ := Real.exists_abs_norm_one_add_ofReal_mul_rpow_sub_sum_le p 3
  refine ⟨C, δ, hδ, fun t ht z hz ↦ ?_⟩
  convert hC t ht z hz.le using 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Ring.choose_zero_right, Ring.choose_one_right, TauCeti.Ring.choose_two_right, hz]
  ring

/-- **Second-order expansion of the moments of an affine function of a uniform phase.** For
every real exponent `p`, `𝔼 |1 + t z| ^ p = 1 + p ^ 2 / 4 * t ^ 2 + O(t ^ 3)` as `t → 0`. -/
theorem isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub (p : ℝ) :
    (fun t : ℝ ↦ ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw - (1 + p ^ 2 / 4 * t ^ 2)) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  obtain ⟨C, δ, hδ, hC⟩ := exists_abs_norm_one_add_mul_rpow_sub_le p
  refine IsBigO.of_bound (C + |p * (p - 2) / 8|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ)] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at ht
  -- Split the moment into the mean of the Taylor polynomial `g` and the remainder `R`.
  set g : ℂ → ℝ := fun z ↦ (1 + p / 2 * t ^ 2 + p * (p - 2) / 8 * t ^ 4) +
    (p * t + p * (p - 2) / 2 * t ^ 3) * z.re + (p * (p - 2) / 2 * t ^ 2) * z.re ^ 2 with hg
  set R := ∫ z, (‖1 + (t : ℂ) * z‖ ^ p - g z) ∂phaseLaw with hR
  have hrem (z : ℂ) (hz : ‖z‖ = 1) : ‖‖1 + (t : ℂ) * z‖ ^ p - g z‖ ≤ C * |t| ^ 3 :=
    (Real.norm_eq_abs _).trans_le (hC t ht.2 z hz)
  have hRle : |R| ≤ C * |t| ^ 3 := by
    simpa [probReal_univ] using
      norm_integral_le_of_norm_le_const (ae_norm_eq_one_phaseLaw.mono hrem)
  have hint : ∫ z, ‖1 + (t : ℂ) * z‖ ^ p ∂phaseLaw = ∫ z, g z ∂phaseLaw + R := by
    rw [hR, ← integral_add (integrable_add_mul_re_add_mul_re_sq_phaseLaw _ _ _)
      (.of_bound (by fun_prop) _ (ae_norm_eq_one_phaseLaw.mono hrem))]
    exact integral_congr_ae (.of_forall fun z ↦ (add_sub_cancel _ _).symm)
  have h43 : |t| ^ 4 ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3, ht.1]
  rw [hint, hg, integral_add_mul_re_add_mul_re_sq_phaseLaw, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow]
  calc _ = |p * (p - 2) / 8 * t ^ 4 + R| := by ring_nf
    _ ≤ |p * (p - 2) / 8| * |t| ^ 4 + C * |t| ^ 3 := by
      rw [← abs_pow, ← abs_mul]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hRle)
    _ ≤ |p * (p - 2) / 8| * |t| ^ 3 + C * |t| ^ 3 := by gcongr
    _ = (C + |p * (p - 2) / 8|) * |t| ^ 3 := by ring

/-- **Second-order expansion of the `Lᵖ` norm of an affine function of a uniform phase.** For
`0 < p`, the `Lᵖ` norm of `1 + t z` is `1 + p / 4 * t ^ 2 + o(t ^ 2)` as `t → 0`. For `p < 1`
this is the `Lᵖ` quasinorm. -/
theorem isLittleO_eLpNorm_one_add_mul_phaseLaw_sub {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal -
      (1 + p / 4 * t ^ 2)) =o[𝓝 0] fun t ↦ t ^ 2 := by
  -- The `p`-th moment is `1 + p ^ 2 / 4 * t ^ 2 + o(t ^ 2)`; take its `p`-th root.
  have hF := (isBigO_integral_norm_one_add_mul_rpow_phaseLaw_sub p).trans_isLittleO
    (isLittleO_pow_pow (by norm_num) : (fun t : ℝ ↦ t ^ 3) =o[𝓝 0] fun t ↦ t ^ 2)
  refine (hF.rpow_sub_one_add_mul
    ((isBigO_refl (fun t : ℝ ↦ t ^ 2) _).const_mul_left (p ^ 2 / 4))
    (by simpa using (continuous_pow 2).tendsto (0 : ℝ)) p⁻¹).congr_left fun t ↦ ?_
  have hLp := ContinuousOn.memLp_phaseLaw (f := fun z : ℂ ↦ 1 + (t : ℂ) * z) (by fun_prop)
  rw [(hLp _).eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hp.le]
  field_simp

/-- **Necessity of the affine phase threshold.** If, on a complex seminormed space with a vector
of nonzero seminorm (for instance a nonzero normed space), the
dilation `x + z • y ↦ x + ρ z • y` of affine functions of a uniform phase `z` does not increase
norms from `Lᵖ` to `L^q`, `0 < p`, then `ρ ^ 2 * q ≤ p`. -/
theorem sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NontrivialTopology E] {p q ρ : ℝ} (hp : 0 < p)
    (h : ∀ x y : E, eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) (ENNReal.ofReal q) phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) (ENNReal.ofReal p) phaseLaw) :
    ρ ^ 2 * q ≤ p := by
  rcases le_or_gt q 0 with hq | hq
  · nlinarith [sq_nonneg ρ]
  -- Test `x = v` and `y = t • v` for a unit vector `v`: both sides are norms of `1 + s z`.
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  have hline (s r : ℝ) (z : ℂ) :
      ‖v + ((s : ℂ) * z) • ((r : ℂ) • v)‖ = ‖1 + ((s * r : ℝ) : ℂ) * z‖ := by
    have hvec : v + ((s : ℂ) * z) • ((r : ℂ) • v) = (1 + ((s * r : ℝ) : ℂ) * z) • v := by
      rw [smul_smul, add_smul, one_smul]
      congr 2
      push_cast
      ring
    rw [hvec, norm_smul, hv, mul_one]
  have hle (t : ℝ) :
      (eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw).toReal ≤
        (eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw).toReal := by
    have hL : eLpNorm (fun z : ℂ ↦ v + ((ρ : ℂ) * z) • ((t : ℂ) • v)) (ENNReal.ofReal q)
        phaseLaw = eLpNorm (fun z : ℂ ↦ 1 + ((ρ * t : ℝ) : ℂ) * z) (ENNReal.ofReal q) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (hline ρ t z))
    have hR : eLpNorm (fun z : ℂ ↦ v + z • ((t : ℂ) • v)) (ENNReal.ofReal p) phaseLaw =
        eLpNorm (fun z : ℂ ↦ 1 + (t : ℂ) * z) (ENNReal.ofReal p) phaseLaw :=
      eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop)
        (.of_forall fun z ↦ eNorm_eq_iff_norm_eq.2 (by simpa using hline 1 t z))
    have hvt := h v ((t : ℂ) • v)
    rw [hL, hR] at hvt
    refine ENNReal.toReal_mono ?_ hvt
    exact (ContinuousOn.memLp_phaseLaw (by fun_prop) _).eLpNorm_ne_top
  -- Compare the second-order expansions at `ρ t` and `t`.
  have := (isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hp).sq_mul_le_of_le
    (isLittleO_eLpNorm_one_add_mul_phaseLaw_sub hq) (.of_forall hle)
  linarith

/-- **Affine phase estimate.** For vectors `x`, `y` of a complex seminormed space, a uniform phase
`z`, and `p ≠ 0`, `‖c‖ ≤ 1`, `q ‖c‖ ^ 2 ≤ p`, the `L^q` norm of `x + (c z) • y` is at most the `Lᵖ`
norm of `x + z • y`. -/
theorem eLpNorm_add_mul_smul_phaseLaw_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {p q : ENNReal} (hp : p ≠ 0) {c : ℂ} (hc1 : ‖c‖ ≤ 1)
    (hc : q * ‖c‖ₑ ^ 2 ≤ p) (x y : E) :
    eLpNorm (fun z : ℂ ↦ x + (c * z) • y) q phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) p phaseLaw := by
  let L := SeparationQuotient.mkCLM ℂ E
  have heq (a : ℂ) (r : ENNReal) :
      eLpNorm (fun z : ℂ ↦ x + (a * z) • y) r phaseLaw =
        eLpNorm (fun z : ℂ ↦ L x + (a * z) • L y) r phaseLaw := by
    refine eLpNorm_congr_eNorm_ae (by fun_prop) (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [← map_smul, ← map_add, eNorm_eq_iff_norm_eq]
    exact (SeparationQuotient.norm_mk _).symm
  have h := heq 1 p
  simp only [one_mul] at h
  rw [heq, h]
  exact (show Differentiable ℂ fun z : ℂ ↦ L x + z • L y by
    fun_prop).diffContOnCl.eLpNorm_comp_mul_phaseLaw_le hp hc1 hc

/-- **The affine phase threshold.** Let `E` be a complex seminormed space with a vector of nonzero
seminorm (for instance a nonzero normed space) and let `0 < p ≤ q`. The dilation
`x + z • y ↦ x + ρ z • y` of affine functions of a uniform phase `z` with coefficients in `E` does
not increase norms from `Lᵖ` to `L^q` if and only if `ρ ^ 2 * q ≤ p`. Since `p ≤ q`, this condition
contains `ρ ^ 2 ≤ 1`, which is necessary for any two exponents. -/
theorem forall_eLpNorm_add_mul_smul_phaseLaw_le_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NontrivialTopology E] {p q ρ : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∀ x y : E, eLpNorm (fun z : ℂ ↦ x + ((ρ : ℂ) * z) • y) (ENNReal.ofReal q) phaseLaw ≤
      eLpNorm (fun z : ℂ ↦ x + z • y) (ENNReal.ofReal p) phaseLaw) ↔ ρ ^ 2 * q ≤ p := by
  refine ⟨sq_mul_le_of_eLpNorm_add_mul_smul_phaseLaw_le hp, fun h ↦
    eLpNorm_add_mul_smul_phaseLaw_le (ENNReal.ofReal_pos.2 hp).ne' ?_ ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    nlinarith
  · rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg ρ),
      sq_abs, ← ENNReal.ofReal_mul (hp.le.trans hpq), mul_comm]
    exact ENNReal.ofReal_le_ofReal h

/-- **Monotonicity in the modulus of a coefficient.** Let `Y` and `N` be random vectors in a complex
seminormed space, which need not be independent. If multiplying the coefficient `c` by a complex
number of modulus one never changes the `Lᵖ` norm of `Y + c • N`, then this norm is nondecreasing in
`‖c‖`. Every exponent `p` is allowed, and the norms may be infinite. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.eLpNorm_add_smul_mono_of_phase_invariant
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {Y N : Ω → E}
    (hY : AEStronglyMeasurable Y μ) (hN : AEStronglyMeasurable N μ) {p : ENNReal}
    (hphase : ∀ c z : ℂ, ‖z‖ = 1 →
      eLpNorm (fun ω ↦ Y ω + (z * c) • N ω) p μ = eLpNorm (fun ω ↦ Y ω + c • N ω) p μ)
    {a b : ℂ} (hab : ‖a‖ ≤ ‖b‖) :
    eLpNorm (fun ω ↦ Y ω + a • N ω) p μ ≤ eLpNorm (fun ω ↦ Y ω + b • N ω) p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hm : AEStronglyMeasurable (fun ω ↦ Y ω + a • N ω) μ := hY.add (hN.const_smul a)
    rw [eLpNorm_exponent_zero hm]
    exact zero_le
  have hF (c : ℂ) : AEStronglyMeasurable (fun q : ℂ × Ω ↦ Y q.2 + (q.1 * c) • N q.2)
      (phaseLaw.prod μ) :=
    hY.comp_snd.add ((measurable_fst.mul_const c).aestronglyMeasurable.smul hN.comp_snd)
  -- Averaging over the phase of `c` does not change the norm.
  have havg (c : ℂ) : eLpNorm (fun ω ↦ Y ω + c • N ω) p μ =
      eLpNorm (fun ω ↦ eLpNorm (fun z : ℂ ↦ Y ω + (z * c) • N ω) p phaseLaw) p μ := by
    rw [← eLpNorm_prod_eq_eLpNorm_eLpNorm_left (hF c), eLpNorm_prod_eq_eLpNorm_eLpNorm (hF c),
      eLpNorm_congr_ae (ae_norm_eq_one_phaseLaw.mono fun z hz ↦ hphase c z hz)]
    simpa using (eLpNorm_const (eLpNorm (fun ω ↦ Y ω + c • N ω) p μ) hp
      (IsProbabilityMeasure.ne_zero phaseLaw)).symm
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * b = a := by
    by_cases hb : b = 0
    · exact ⟨0, by simp, by simpa [hb, eq_comm] using hab⟩
    · exact ⟨a / b, by simpa using div_le_one_of_le₀ hab (norm_nonneg _), div_mul_cancel₀ a hb⟩
  rw [havg, havg]
  refine eLpNorm_mono_eNorm (hF (c * b)).eLpNorm_prod_left fun ω ↦ ?_
  simpa [smul_smul, mul_assoc, mul_left_comm c] using
    eLpNorm_add_mul_smul_phaseLaw_le hp hc
      (mul_le_of_le_one_right' (pow_le_one₀ zero_le (by simpa [← ofReal_norm] using hc)))
      (Y ω) (b • N ω)

end TauCeti.Probability
