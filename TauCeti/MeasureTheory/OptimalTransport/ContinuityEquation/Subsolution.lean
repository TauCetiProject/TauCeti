/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Hamilton–Jacobi subsolutions along the continuity equation

Let `t ↦ νₜ` be a curve of finite measures on a finite-dimensional real normed space `E`, narrowly
continuous on `[a, b]`, solving the continuity equation `∂ₜ νₜ + div (vₜ νₜ) = 0` on `(a, b)`, and
let `L : E → ℝ` be a Lagrangian. A function `u : ℝ × E → ℝ` is a *subsolution* of the
Hamilton–Jacobi equation `∂ₜ u + H (∇ₓ u) = 0`, with `H` the convex conjugate of `L`, when
`∂ₜ u (t, x) + ⟨∇ₓ u (t, x), w⟩ ≤ L w` for every velocity `w`. Testing the continuity equation
against a subsolution bounds its boundary terms by the action of the velocity field:

`∫ u (b, ·) dν_b - ∫ u (a, ·) dν_a ≤ ∫_a^b ∫ L (vₜ x) dνₜ(x) dt`.

The left side is a Kantorovich dual value when `u (a, ·)` and `u (b, ·)` are dual potentials for a
transport cost, and for `L w = ‖w‖ ^ p` the right side is the `p`-action of `v`. This is the
inequality behind the lower bound `W_p (ν_a, ν_b) ^ p ≤ ∫_a^b ∫ ‖vₜ‖ ^ p dνₜ dt` of the
Benamou–Brenier formula, whose subsolutions are Hopf–Lax functions.

For a `C¹` subsolution with bounded values and derivative, the inequality is the integrated
continuity equation `TauCeti.IsContinuityEquation.intervalIntegral_integral_fderiv_eq_sub`. Hopf–Lax
functions are not differentiable, and satisfy the subsolution inequality only in the difference
form `u (q + s • (1, w)) ≤ u q + s * L w` for `s > 0`. The inequality still holds for a bounded
measurable `u` satisfying this difference form on a strip `(a - r, b + r) × E`, provided `u` is
upper semicontinuous at almost every point of the initial slice `{a} × E` and lower
semicontinuous at almost every point of the final slice `{b} × E`. Its space-time mollifications
are bounded `C¹` subsolutions with bounded derivative
(`HasCompactSupport.fderiv_convolution_left_apply_le`). As the mollifier shrinks, they are
eventually almost below `u` on the initial slice and almost above `u` on the final slice
(`MeasureTheory.eventually_convolution_lsmul_lt_of_upperSemicontinuousAt` and
`MeasureTheory.eventually_lt_convolution_lsmul_of_lowerSemicontinuousAt`), which is the direction
the inequality needs. Hopf–Lax functions satisfy the difference form only at positive times, and
this is proved for the Lagrangian `‖·‖ ^ p` with `1 ≤ p` and a bounded-below initial datum
(`TauCeti.hopfLax_norm_rpow_add_add_smul_le`). They are upper semicontinuous at positive times when
the initial datum and the Lagrangian are bounded below and the Lagrangian is continuous
(`TauCeti.upperSemicontinuousOn_hopfLax`). So they must be shifted in time, to make the strip lie
in positive times, before this theorem applies to them. Lower semicontinuity on the final slice
needs more: in a finite-dimensional space a continuous bounded initial datum makes them continuous
at positive times (`TauCeti.continuousOn_hopfLax_norm_rpow`), which is how the lower bound of the
Benamou–Brenier formula is proved (`TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le`).

The right side is the `ℝ≥0∞`-valued integral of the positive part of `L (vₜ x)`, so neither the
integrability of the action nor a sign condition on `L` is assumed.

The derivative of a `C¹` subsolution need not be bounded. The function is cut off by a bump
`χ (s • ·)` with `s → 0`; the derivative of the cut-off in the direction `(1, v)` adds an error of
at most a multiple of `s (1 + ‖v‖)`, and `1 + ‖v‖` has a finite integral along the curve.

## Main results

* `TauCeti.IsContinuityEquation.ofReal_integral_sub_integral_le_lintegral_of_fderiv_le`: the action
  bounds the boundary terms of a bounded `C¹` subsolution.
* `TauCeti.IsContinuityEquation.integral_sub_integral_le_of_fderiv_le`: if the derivative of `u`
  along the field is at most `c ≥ 0`, its integral grows at most at the rate `c` times the total
  mass.
* `TauCeti.IsContinuityEquation.ofReal_integral_sub_integral_le_lintegral_of_add_smul_le`: the same
  bound for a bounded measurable subsolution in difference form, upper semicontinuous almost
  everywhere on the initial slice and lower semicontinuous almost everywhere on the final one.

## References

* L. Ambrosio, N. Gigli and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2nd ed. 2008, §8.1.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Chapter 7.
-/

public section

open MeasureTheory Set Function Filter Topology ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {v : ℝ → E → E} {a b : ℝ} {u : ℝ × E → ℝ} {M M' : ℝ}
  {L : E → ℝ} {ν : ℝ → FiniteMeasure E} {m : Measure (ℝ × E)} [m.IsAddHaarMeasure]

namespace IsContinuityEquation

/-- The bound for a subsolution with bounded derivative, from the identity with boundary terms. -/
private theorem ofReal_integral_sub_integral_le_lintegral_of_norm_fderiv_le
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : ContDiff ℝ 1 u) (huM : ∀ q, ‖u q‖ ≤ M) (hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M')
    (hsub : ∀ t ∈ Ioo a b, ∀ x, fderiv ℝ u (t, x) (1, v t x) ≤ L (v t x)) :
    ENNReal.ofReal (∫ x, u (b, x) ∂(ν b : Measure E) - ∫ x, u (a, x) ∂(ν a : Measure E)) ≤
      ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E) := by
  rw [← h.intervalIntegral_integral_fderiv_eq_sub hν hu huM hDu (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab), intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
  exact MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
    (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hsub t ht x))

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The derivative in the direction `(1, w)` of the cut-off `q ↦ χ (s • q) * u q` of a bounded
function `u`, whose own derivative in this direction is at most `l`. -/
private theorem fderiv_cutoff_mul_apply_le [HasContDiffBump (ℝ × E)] (χ : ContDiffBump (0 : ℝ × E))
    {D s l : ℝ} (hD : ∀ q, ‖fderiv ℝ χ q‖ ≤ D) (hs : 0 ≤ s) (hu : ContDiff ℝ 1 u)
    (huM : ∀ q, ‖u q‖ ≤ M) {q : ℝ × E} {w : E} (hl : fderiv ℝ u q (1, w) ≤ l) :
    fderiv ℝ (fun p ↦ χ (s • p) * u p) q (1, w) ≤ max l 0 + M * D * s * (1 + ‖w‖) := by
  have hc : HasFDerivAt (fun p : ℝ × E ↦ χ (s • p))
      ((fderiv ℝ χ (s • q)).comp (s • ContinuousLinearMap.id ℝ (ℝ × E))) q :=
    ((χ.contDiff (n := 1)).differentiable_one _).hasFDerivAt.comp q
      ((hasFDerivAt_id q).const_smul s)
  have hw : ‖((1 : ℝ), w)‖ ≤ 1 + ‖w‖ := norm_prod_le_iff.2 ⟨by simp, by simp⟩
  have h₁ : χ (s • q) * fderiv ℝ u q (1, w) ≤ max l 0 :=
    (mul_le_mul_of_nonneg_left (hl.trans (le_max_left _ _)) χ.nonneg).trans
      (mul_le_of_le_one_left (le_max_right _ _) χ.le_one)
  have h₂ : u q * (s * fderiv ℝ χ (s • q) (1, w)) ≤ M * (s * (D * (1 + ‖w‖))) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    have hM : 0 ≤ M := (norm_nonneg _).trans (huM q)
    have hχ : |fderiv ℝ χ (s • q) (1, w)| ≤ D * (1 + ‖w‖) :=
      ((fderiv ℝ χ (s • q)).le_opNorm _).trans
        (mul_le_mul (hD _) hw (norm_nonneg _) ((norm_nonneg _).trans (hD 0)))
    exact mul_le_mul (huM q) (mul_le_mul_of_nonneg_left hχ hs) (by positivity) hM
  rw [fderiv_fun_mul hc.differentiableAt (hu.differentiable_one q), hc.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  linarith

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A cut-off of a function bounded by `M` is bounded by `M`. -/
private theorem norm_cutoff_mul_le [HasContDiffBump (ℝ × E)] (χ : ContDiffBump (0 : ℝ × E))
    (huM : ∀ q, ‖u q‖ ≤ M) (s : ℝ) (q : ℝ × E) : ‖χ (s • q) * u q‖ ≤ M := by
  rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (huM q)

/-- The bound for the cut-off `q ↦ χ (s • q) * u q`. The cut-off is a subsolution up to
`M * D * s * (1 + ‖v‖)`. -/
private theorem ofReal_integral_cutoff_sub_le
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : ContDiff ℝ 1 u) (huM : ∀ q, ‖u q‖ ≤ M)
    (hsub : ∀ t ∈ Ioo a b, ∀ x, fderiv ℝ u (t, x) (1, v t x) ≤ L (v t x))
    (χ : ContDiffBump (0 : ℝ × E)) {D s : ℝ} (hD : ∀ q, ‖fderiv ℝ χ q‖ ≤ D) (hs : 0 < s) :
    ENNReal.ofReal (∫ x, χ (s • (b, x)) * u (b, x) ∂(ν b : Measure E) -
      ∫ x, χ (s • (a, x)) * u (a, x) ∂(ν a : Measure E)) ≤
        (∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E)) +
          ENNReal.ofReal (M * D * s) *
            ∫⁻ t in Ioo a b, ∫⁻ x, (1 + ‖v t x‖ₑ) ∂(ν t : Measure E) := by
  have hψ : ContDiff ℝ 1 fun q ↦ χ (s • q) * u q :=
    (χ.contDiff.comp (contDiff_id.const_smul s)).mul hu
  have hψc : HasCompactSupport fun q ↦ χ (s • q) * u q :=
    (χ.hasCompactSupport.comp_smul hs.ne').mul_right
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  have hMD : 0 ≤ M * D := mul_nonneg ((norm_nonneg _).trans (huM 0)) ((norm_nonneg _).trans (hD 0))
  have hF : Measurable fun q : ℝ × E ↦ 1 + ‖uncurry v q‖ₑ :=
    measurable_const.add h.measurable_velocity.eNorm
  have hvm : AEMeasurable (fun t ↦ ∫⁻ x, (1 + ‖v t x‖ₑ) ∂(ν t : Measure E))
      (volume.restrict (Ioo a b)) :=
    hF.aemeasurable_lintegral_measure h.measurable (ae_of_all _ fun _ ↦ measure_ne_top _ _)
  have hv (t : ℝ) : Measurable fun x ↦ 1 + ‖v t x‖ₑ :=
    measurable_const.add (h.measurable_velocity.comp measurable_prodMk_left).eNorm
  refine (h.ofReal_integral_sub_integral_le_lintegral_of_norm_fderiv_le hν hab hψ
    (fun q ↦ norm_cutoff_mul_le χ huM _ q) hC (L := fun w ↦ max (L w) 0 + M * D * s * (1 + ‖w‖))
      fun t ht x ↦ fderiv_cutoff_mul_apply_le χ hD hs.le hu huM (hsub t ht x)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right' _ (hvm.const_mul _)]
  refine lintegral_mono fun t ↦ ?_
  rw [← lintegral_const_mul _ (hv t), ← lintegral_add_right _ ((hv t).const_mul _)]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_add_le.trans (add_le_add (by simp) ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg hMD hs.le),
    ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one, ofReal_norm]

/-- **Smooth subsolutions.** Let `t ↦ νₜ` be a curve of finite measures, narrowly continuous on
`[a, b]`, solving the continuity equation with velocity `v` on `(a, b)`. For a bounded `C¹`
function `u` of time and space such that
`∂ₜ u (t, x) + ⟨∇ₓ u (t, x), v t x⟩ ≤ L (v t x)` for every `t ∈ (a, b)` and every `x`,
the boundary terms are bounded by the action of `v`:
`∫ u (b, ·) dν_b - ∫ u (a, ·) dν_a ≤ ∫_a^b ∫ L (vₜ x) dνₜ(x) dt`, in the positive-part form. The
derivative of `u` need not be bounded. -/
theorem ofReal_integral_sub_integral_le_lintegral_of_fderiv_le
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : ContDiff ℝ 1 u) (huM : ∀ q, ‖u q‖ ≤ M)
    (hsub : ∀ t ∈ Ioo a b, ∀ x, fderiv ℝ u (t, x) (1, v t x) ≤ L (v t x)) :
    ENNReal.ofReal (∫ x, u (b, x) ∂(ν b : Measure E) - ∫ x, u (a, x) ∂(ν a : Measure E)) ≤
      ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E) := by
  -- Cut `u` off by `χ (s n • q)` with `s n = 1 / (n + 1)`.
  let χ : ContDiffBump (0 : ℝ × E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨D, hD⟩ := ((χ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- The error terms tend to `0`, as `1 + ‖v‖` has a finite integral.
  have hKtop : ∫⁻ t in Ioo a b, ∫⁻ x, (1 + ‖v t x‖ₑ) ∂(ν t : Measure E) ≠ ∞ := by
    have hm : Measurable fun t ↦ (ν t : Measure E) univ :=
      (Measure.measurable_coe .univ).comp h.measurable
    simp only [lintegral_add_left measurable_const, lintegral_one]
    rw [lintegral_add_left hm]
    exact ENNReal.add_ne_top.2 ⟨h.lintegral_measure_univ_lt_top.ne,
      h.lintegral_lintegral_enorm_lt_top.ne⟩
  have hK₀ : Tendsto (fun n ↦ ENNReal.ofReal (M * D * s n) *
      ∫⁻ t in Ioo a b, ∫⁻ x, (1 + ‖v t x‖ₑ) ∂(ν t : Measure E)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (hs.const_mul (M * D)))
      (.inr hKtop)
  have hlim (t : ℝ) : Tendsto (fun n ↦ ∫ x, χ (s n • (t, x)) * u (t, x) ∂(ν t : Measure E)) atTop
      (𝓝 (∫ x, u (t, x) ∂(ν t : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (((χ.continuous.comp (continuous_const_smul (s n))).mul hu.continuous).comp
        (Continuous.prodMk_right t)).aestronglyMeasurable)
      (integrable_const M) (fun n ↦ .of_forall fun x ↦ norm_cutoff_mul_le χ huM _ _)
      (.of_forall fun x ↦ ?_)
    have h₁ : Tendsto (fun n ↦ χ (s n • (t, x))) atTop (𝓝 1) := by
      have h₀ := (χ.continuous.tendsto _).comp (hs.smul_const (t, x))
      rwa [zero_smul, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] at h₀
    simpa only [one_mul] using h₁.mul_const (u (t, x))
  simpa only [add_zero] using le_of_tendsto_of_tendsto'
    (ENNReal.tendsto_ofReal ((hlim b).sub (hlim a))) (tendsto_const_nhds.add hK₀) fun n ↦
      h.ofReal_integral_cutoff_sub_le hν hab hu huM hsub χ hD (by positivity : 0 < s n)

/-- If the derivative of a bounded `C¹` function along the field is at most `c`, then its integral
against a solution grows at most at the rate `c` times the total mass. -/
theorem integral_sub_integral_le_of_fderiv_le
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : ContDiff ℝ 1 u) (huM : ∀ q, ‖u q‖ ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (huc : ∀ t ∈ Ioo a b, ∀ x, fderiv ℝ u (t, x) (1, v t x) ≤ c) :
    ∫ x, u (b, x) ∂(ν b : Measure E) - ∫ x, u (a, x) ∂(ν a : Measure E) ≤
      c * ((ν a : Measure E).real univ * (b - a)) := by
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc (mul_nonneg measureReal_nonneg (sub_nonneg.2 hab)))).1
    ((h.ofReal_integral_sub_integral_le_lintegral_of_fderiv_le (L := fun _ ↦ c) hν hab hu huM
      huc).trans_eq ?_)
  rw [setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal c * (ν a : Measure E) univ)
    measurableSet_Ioo fun t ht ↦ by
      simp only [lintegral_const,
        h.measure_univ_eq hν (left_mem_Icc.2 hab) (Ioo_subset_Icc_self ht)],
    setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_assoc]

/-- One mollification step: if `u` is a bounded measurable subsolution in difference form on the
strip `(a - r, b + r) × E` and the bump `β` has radius `β.rOut < r`, then the mollification
`β ⋆ u` is a bounded `C¹` subsolution on `(a, b) × E`, so the action bounds its boundary terms. -/
private theorem ofReal_integral_convolution_sub_le_lintegral
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : LocallyIntegrable u m) (huM : ∀ q, ‖u q‖ ≤ M) {r : ℝ}
    (hsub : ∀ w, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : ℝ × E, q.1 ∈ Ioo (a - r) (b + r) →
      u (q + s • (1, w)) ≤ u q + s * L w)
    (β : ContDiffBump (0 : ℝ × E)) (hβ : β.rOut < r) :
    ENNReal.ofReal (∫ x, (β.normed m ⋆[lsmul ℝ ℝ, m] u) (b, x) ∂(ν b : Measure E) -
        ∫ x, (β.normed m ⋆[lsmul ℝ ℝ, m] u) (a, x) ∂(ν a : Measure E)) ≤
      ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E) := by
  refine h.ofReal_integral_sub_integral_le_lintegral_of_fderiv_le hν hab
    (β.hasCompactSupport_normed.contDiff_convolution_left _ β.contDiff_normed hu)
    (fun _ ↦ norm_convolution_lsmul_le_of_forall_norm_le β.support_normed_eq.subset
      β.nonneg_normed β.integral_normed fun q _ ↦ huM q)
    fun t ht x ↦ β.hasCompactSupport_normed.fderiv_convolution_left_apply_le β.contDiff_normed
      β.nonneg_normed β.integral_normed hu ?_
  -- The points `(t, x) - y` averaged by the mollifier stay in the strip.
  filter_upwards [hsub (v t x)] with s hs y hy
  refine hs _ ?_
  rw [β.support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
  have hy1 : |y.1| < r := (norm_fst_le y).trans_lt (hy.trans hβ)
  rw [abs_lt] at hy1
  constructor <;> simp only [Prod.fst_sub] <;> linarith [ht.1, ht.2]

/-- **Subsolutions in difference form.** Let `t ↦ νₜ` be a curve of finite measures, narrowly
continuous on `[a, b]`, solving the continuity equation with velocity `v` on `(a, b)`. Let `u` be
a bounded measurable function of time and space, upper semicontinuous at almost every point of the
initial slice `{a} × E` and lower semicontinuous at almost every point of the final slice
`{b} × E`, such that for some `r > 0` and every velocity `w`, for all small `s > 0`,
`u (q + s • (1, w)) ≤ u q + s * L w` at every point `q` of the strip `(a - r, b + r) × E`.
Then the boundary terms are bounded by the action of `v`:
`∫ u (b, ·) dν_b - ∫ u (a, ·) dν_a ≤ ∫_a^b ∫ L (vₜ x) dνₜ(x) dt`, in the positive-part form. -/
theorem ofReal_integral_sub_integral_le_lintegral_of_add_smul_le
    (h : IsContinuityEquation (fun t ↦ (ν t : Measure E)) v a b) (hν : ContinuousOn ν (Icc a b))
    (hab : a ≤ b) (hu : Measurable u) (huM : ∀ q, ‖u q‖ ≤ M)
    (hua : ∀ᵐ x ∂(ν a : Measure E), UpperSemicontinuousAt u (a, x))
    (hub : ∀ᵐ x ∂(ν b : Measure E), LowerSemicontinuousAt u (b, x)) {r : ℝ} (hr : 0 < r)
    (hsub : ∀ w, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : ℝ × E, q.1 ∈ Ioo (a - r) (b + r) →
      u (q + s • (1, w)) ≤ u q + s * L w) :
    ENNReal.ofReal (∫ x, u (b, x) ∂(ν b : Measure E) - ∫ x, u (a, x) ∂(ν a : Measure E)) ≤
      ∫⁻ t in Ioo a b, ∫⁻ x, ENNReal.ofReal (L (v t x)) ∂(ν t : Measure E) := by
  let m : Measure (ℝ × E) := Measure.addHaar
  have hloc : LocallyIntegrable u m :=
    (locallyIntegrable_const M).mono hu.aestronglyMeasurable
      (ae_of_all _ fun q ↦ (huM q).trans (le_abs_self M))
  -- Normalized bumps of radius `r / (n + 2) < r`, shrinking to `0`.
  let β (n : ℕ) : ContDiffBump (0 : ℝ × E) :=
    ⟨r / (n + 2) / 2, r / (n + 2), by positivity, half_lt_self (by positivity)⟩
  have hrOut : Tendsto (fun n ↦ (β n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ψ (n : ℕ) : ℝ × E → ℝ := (β n).normed m ⋆[lsmul ℝ ℝ, m] u
  have hψM (n : ℕ) (q : ℝ × E) : |ψ n q| ≤ M := by
    simpa [Real.norm_eq_abs] using norm_convolution_lsmul_le_of_forall_norm_le
      (β n).support_normed_eq.subset (β n).nonneg_normed (β n).integral_normed
      fun q _ ↦ huM q
  have huM' (q : ℝ × E) : |u q| ≤ M := by simpa [Real.norm_eq_abs] using huM q
  have hψmeas (n : ℕ) (t : ℝ) : Measurable fun x : E ↦ ψ n (t, x) :=
    (((β n).hasCompactSupport_normed.continuous_convolution_left _ (β n).continuous_normed
      hloc).comp (Continuous.prodMk_right t)).measurable
  have hmeas (t : ℝ) : Measurable fun x : E ↦ u (t, x) := hu.comp measurable_prodMk_left
  -- The normalized bumps are mollifiers whose supports shrink to `0`.
  have hρ0 : ∀ᶠ n in atTop, ∀ y, 0 ≤ (β n).normed m y := .of_forall fun n ↦ (β n).nonneg_normed
  have hρ1 : ∀ᶠ n in atTop, ∫ y, (β n).normed m y ∂m = 1 :=
    .of_forall fun n ↦ (β n).integral_normed
  have hconv (q : ℝ × E) : ∀ᶠ n in atTop, ConvolutionExistsAt ((β n).normed m) u q (lsmul ℝ ℝ) m :=
    .of_forall fun n ↦
      (β n).hasCompactSupport_normed.convolutionExists_left _ (β n).continuous_normed hloc q
  have hρs := ContDiffBump.tendsto_support_normed_smallSets (μ := m) hrOut
  -- Integrate over the boundary slices, by dominated convergence.
  have hbM (n : ℕ) (x : E) : ‖min (ψ n (b, x)) (u (b, x))‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨le_min (abs_le.1 (hψM n _)).1 (abs_le.1 (huM' _)).1,
      (min_le_right _ _).trans (abs_le.1 (huM' _)).2⟩
  have haM (n : ℕ) (x : E) : ‖max (ψ n (a, x)) (u (a, x))‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨(abs_le.1 (huM' _)).1.trans (le_max_right _ _),
      max_le (abs_le.1 (hψM n _)).2 (abs_le.1 (huM' _)).2⟩
  have hlimb := tendsto_integral_of_dominated_convergence (μ := (ν b : Measure E)) (fun _ ↦ M)
    (fun n ↦ ((hψmeas n b).min (hmeas b)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ ae_of_all _ (hbM n))
    (hub.mono fun _ hx ↦
      tendsto_min_convolution_lsmul_of_lowerSemicontinuousAt hρ0 hρ1 hρs (hconv _) hx)
  have hlima := tendsto_integral_of_dominated_convergence (μ := (ν a : Measure E)) (fun _ ↦ M)
    (fun n ↦ ((hψmeas n a).max (hmeas a)).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ ae_of_all _ (haM n))
    (hua.mono fun _ hx ↦
      tendsto_max_convolution_lsmul_of_upperSemicontinuousAt hρ0 hρ1 hρs (hconv _) hx)
  refine le_of_tendsto (ENNReal.tendsto_ofReal (hlimb.sub hlima)) (.of_forall fun n ↦ ?_)
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub ?_ ?_)).trans
    (ofReal_integral_convolution_sub_le_lintegral h hν hab hloc huM hsub (β n)
      (div_lt_self hr (by linarith [n.cast_nonneg (α := ℝ)])))
  · exact MeasureTheory.integral_min_le_left
      (.of_bound (hψmeas n b).aestronglyMeasurable M (ae_of_all _ fun _ ↦ hψM n _))
      (.of_bound (hmeas b).aestronglyMeasurable M (ae_of_all _ fun _ ↦ huM' _))
  · exact MeasureTheory.integral_le_integral_max
      (.of_bound (hψmeas n a).aestronglyMeasurable M (ae_of_all _ fun _ ↦ hψM n _))
      (.of_bound (hmeas a).aestronglyMeasurable M (ae_of_all _ fun _ ↦ huM' _))

end IsContinuityEquation

end TauCeti
