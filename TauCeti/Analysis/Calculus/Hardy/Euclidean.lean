/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Calculus.Hardy.Radial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Hardy's inequality in a Euclidean space

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure. For a
compactly supported `C¹` function `ζ` on `E` and `n ≥ 3`,

`((n - 2) / 2)² ∫ |x|⁻² ζ(x)² dx ≤ ∫ |Dζ(x)|² dx`,

with the left side read as an extended integral. In polar coordinates `x = rω` this is the
weighted radial Hardy inequality on each ray. In dimension at most two the inequality fails
because the weighted integral is infinite as soon as `ζ(0) ≠ 0`.

## Main results

* `TauCeti.lintegral_eq_lintegral_sphere_lintegral_Ioi`: polar coordinates for extended integrals,
  `∫ g dμ = ∫_{Sⁿ⁻¹} ∫_0^∞ r^(n-1) g(rω) dr dσ(ω)` with `σ = μ.toSphere`.
* `TauCeti.ofReal_mul_lintegral_inv_enorm_sq_le`: Hardy's inequality in dimension `n ≥ 3`.
* `TauCeti.lintegral_inv_enorm_sq_mul_sq_eq_top`: `∫ |x|⁻² ζ² = ∞` in dimension at most two
  when `ζ(0) ≠ 0`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  Theorem 330.
* O. Chodosh, *Introduction to minimal surfaces*, Proposition 26.1.
-/

public section

open MeasureTheory Set Metric Module
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Polar coordinates for extended integrals.** For an additive Haar measure `μ` on a
nontrivial finite-dimensional real normed space, a measurable nonnegative function
integrates as `∫ g dμ = ∫_{Sⁿ⁻¹} ∫_0^∞ r^(n-1) g(rω) dr dσ(ω)`, where `σ = μ.toSphere`. -/
theorem lintegral_eq_lintegral_sphere_lintegral_Ioi (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∫⁻ ω : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g (r • (ω : E))) ∂μ.toSphere := by
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  have h1 : ∫⁻ x, g x ∂μ = ∫⁻ x : ({0}ᶜ : Set E), g x ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hG : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g (p.2.val • (p.1 : E)) := by
    fun_prop
  have h2 := hm.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding
    (fun p ↦ g (p.2.val • (p.1 : E)))
  have h3 : ∫⁻ x : ({0}ᶜ : Set E), g x ∂(μ.comap (↑)) =
      ∫⁻ x : ({0}ᶜ : Set E), g ((homeomorphUnitSphereProd E x).2.val •
        ((homeomorphUnitSphereProd E x).1 : E)) ∂(μ.comap (↑)) := by
    congr 1
    ext x
    rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
  rw [h1, h3, h2, lintegral_prod _ hG.aemeasurable]
  congr 1
  ext ω
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_subtype_comap measurableSet_Ioi]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem radial_integral_inv_enorm_sq {ω : E} (hω : ‖ω‖ = 1) {n : ℕ} (hn : 3 ≤ n)
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (n - 1)) * (‖r • ω‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (f r ^ 2)) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (n - 3) * f r ^ 2) := by
  have hA : Integrable (fun r ↦ r ^ (n - 3) * f r ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (hfc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)).mul_left
  rw [ofReal_integral_eq_lintegral_ofReal hA.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
      have : (0 : ℝ) < r := hr
      positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrω : ‖r • ω‖ₑ = ENNReal.ofReal r := by
    rw [← ofReal_norm, norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le]
  have hpow : r ^ (n - 1) = r ^ (n - 3) * r ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [hrω, ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hpow]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem hardy_ray {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ)
    {ω : E} (hω : ‖ω‖ = 1) {n : ℕ} (hn : 3 ≤ n) :
    ENNReal.ofReal ((((n : ℝ) - 2) / 2) ^ 2) * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * (‖r • ω‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ (r • ω) ^ 2)) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (‖fderiv ℝ ζ (r • ω)‖ ^ 2) := by
  set f : ℝ → ℝ := fun r ↦ ζ (r • ω) with hf_def
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hf : ContDiff ℝ 1 f := hζ.comp (contDiff_id.smul contDiff_const)
  have hfc : HasCompactSupport f := hc.comp_isClosedEmbedding (isClosedEmbedding_smul_left hω0)
  have hderiv (r : ℝ) : deriv f r = fderiv ℝ ζ (r • ω) ω := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r • ω) ω r := by
      simpa using (hasDerivAt_id r).smul_const ω
    exact ((hζ.differentiable one_ne_zero (r • ω)).hasFDerivAt.comp_hasDerivAt r h1).deriv
  have hD : Integrable (fun r ↦ r ^ (n - 1) * deriv f r ^ 2) := by
    have hd : Continuous (fun r ↦ r ^ (n - 1) * deriv f r ^ 2) :=
      (continuous_id.pow (n - 1)).mul ((hf.continuous_deriv le_rfl).pow 2)
    exact hd.integrable_of_hasCompactSupport
      (hfc.deriv.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)).mul_left
  have hR : ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * deriv f r ^ 2) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (‖fderiv ℝ ζ (r • ω)‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hD.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        have : (0 : ℝ) < r := hr
        positivity)]
    refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hderiv]
    have hbound := (fderiv ℝ ζ (r • ω)).le_opNorm ω
    rw [hω, mul_one] at hbound
    exact sq_le_sq.mpr (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound)
  rw [radial_integral_inv_enorm_sq hω hn hf.continuous hfc,
    ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal (radialHardy hf hfc hn)).trans hR

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- **Hardy's inequality in `ℝⁿ`, `n ≥ 3`.** For a compactly supported `C¹` function `ζ` on a
finite-dimensional real normed space of dimension `n ≥ 3` and an additive Haar measure,
`((n - 2) / 2)² ∫ |x|⁻² ζ² ≤ ∫ |Dζ|²`, as extended integrals. -/
theorem ofReal_mul_lintegral_inv_enorm_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : 3 ≤ finrank ℝ E) {ζ : E → ℝ} (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) :
    ENNReal.ofReal ((((finrank ℝ E : ℝ) - 2) / 2) ^ 2) *
        ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) ∂μ := by
  have hd : 0 < finrank ℝ E := by omega
  have : FiniteDimensional ℝ E := .of_finrank_pos hd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hζm : Measurable ζ := hζ.continuous.measurable
  have hgm : Measurable fun x ↦ ENNReal.ofReal (‖fderiv ℝ ζ x‖ ^ 2) :=
    ((hζ.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  rw [lintegral_eq_lintegral_sphere_lintegral_Ioi μ (by fun_prop),
    lintegral_eq_lintegral_sphere_lintegral_Ioi μ hgm,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ω ↦ hardy_ray hζ hc (norm_eq_of_mem_sphere ω) hn

/-- The integral of `1 / x` over `(0, t)` diverges. -/
private theorem lintegral_Ioo_ofReal_inv_eq_top {t : ℝ} (ht : 0 < t) :
    ∫⁻ r in Ioo (0 : ℝ) t, ENNReal.ofReal r⁻¹ = ∞ := by
  by_contra h
  have hi : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le]
    refine ⟨measurable_inv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2
      (lt_top_iff_ne_top.2 h)⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact inv_nonneg.2 hx.1.le
  simp [ht.ne] at hi

private theorem lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  set c : ℝ := ζ 0 ^ 2 / 4 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ x ∈ ball (0 : E) δ, c ≤ ζ x ^ 2 := by
    have hlim : Filter.Tendsto (fun x ↦ ζ x ^ 2) (𝓝 0) (𝓝 (ζ 0 ^ 2)) := (hζ.pow 2).tendsto
    have hlt : c < ζ 0 ^ 2 := by rw [hc_def]; linarith [pow_pos (abs_pos.2 h0) 2, sq_abs (ζ 0)]
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (hlim.eventually (lt_mem_nhds hlt))
    exact ⟨δ, hδ, fun x hx ↦ (h x hx).le⟩
  set t := min δ 1
  have ht : 0 < t := lt_min hδ one_pos
  let g : E → ℝ≥0∞ := (ball (0 : E) t).indicator fun x ↦ ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal c
  have hg : Measurable g := (by fun_prop : Measurable fun x : E ↦ ‖x‖ₑ⁻¹ ^ 2 *
    ENNReal.ofReal c).indicator measurableSet_ball
  refine eq_top_mono (lintegral_mono (f := g) fun x ↦ ?_) ?_
  · by_cases hx : x ∈ ball (0 : E) t
    · simp only [g, indicator_of_mem hx]
      gcongr
      exact hball x (ball_subset_ball (min_le_left _ _) hx)
    · simp [g, indicator_of_notMem hx]
  rw [lintegral_eq_lintegral_sphere_lintegral_Ioi μ hg]
  have hray (ω : sphere (0 : E) 1) : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * g (r • (ω : E)) = ∞ := by
    refine eq_top_mono ?_ (ENNReal.mul_eq_top.2 (Or.inr ⟨lintegral_Ioo_ofReal_inv_eq_top ht,
      (ENNReal.ofReal_pos.2 hc).ne'⟩))
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) t ⊆ Ioi 0))
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    have hrω : ‖r • (ω : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]
    have hmem : r • (ω : E) ∈ ball (0 : E) t := by rw [mem_ball_zero_iff, hrω]; exact hr.2
    simp only [g, indicator_of_mem hmem, ← ofReal_norm, hrω]
    rw [← ENNReal.ofReal_inv_of_pos hr0, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [← mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hc.le)
    have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
    calc r⁻¹ = r ^ 1 * r⁻¹ ^ 2 := by field_simp
      _ ≤ r ^ (finrank ℝ E - 1) * r⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le hr1 (by omega)) (by positivity)
  simp only [hray, lintegral_const, ENNReal.top_mul (Measure.measure_univ_ne_zero.2
    (Measure.toSphere_ne_zero μ))]

omit [Nontrivial E] in
/-- **Failure of Hardy's inequality in dimension at most two.** If `ζ` is continuous at the
origin with `ζ 0 ≠ 0`, then `∫ |x|⁻² ζ² = ∞` in a space of dimension at most two. -/
theorem lintegral_inv_enorm_sq_mul_sq_eq_top (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : finrank ℝ E ≤ 2) {ζ : E → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ∫⁻ x, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) ∂μ = ∞ := by
  by_cases hE : Nontrivial E
  · exact lintegral_inv_enorm_sq_mul_sq_eq_top_of_nontrivial μ hn hζ h0
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hpos : 0 < ENNReal.ofReal (ζ 0 ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero h0)
    have heq : ∀ x : E, ‖x‖ₑ⁻¹ ^ 2 * ENNReal.ofReal (ζ x ^ 2) = ∞ := by
      intro x
      rw [Subsingleton.elim x 0, eNorm_zero, ENNReal.inv_zero, ENNReal.top_pow (by decide),
        ENNReal.top_mul hpos.ne']
    simpa only [heq, lintegral_const] using
      ENNReal.top_mul (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))

end TauCeti
