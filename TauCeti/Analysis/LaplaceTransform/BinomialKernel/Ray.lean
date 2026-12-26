/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.LaplaceTransform.Ray
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Laplace integrals of a binomial kernel along rotated rays

For `Re a > 0` and complex `c`, the function `q (t) = t^{a - 1} (1 + t)^c` is holomorphic on the
slit plane, so its Laplace integral

`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt`

may be taken along every ray with `|θ| < π`. For `θ = 0` it is `Γ(a) U(a, a + c + 1, z)`, with
Tricomi's function `U` (DLMF 13.4.4). The integral along the ray `θ` converges for
`|arg z + θ| < π / 2`, where the argument of `z` is continued beyond the principal range. The
integrals along the rays `θ` and `θ'` agree where the strips `|Im ζ + θ| < π / 2` and
`|Im ζ + θ'| < π / 2` meet, and they all have the asymptotic expansion

`∑ (c choose k) Γ(a + k) z^{-a-k}` as `z → ∞`,

uniformly in `|arg z + θ| ≤ π / 2 - δ`. Together the rays cover `|arg z| < 3π / 2`, which is the
sector of DLMF 13.7.3. As in `TauCeti.rayLaplace`, `z = exp ζ` is given by its logarithmic
coordinate `ζ`.

`TauCeti.Analysis.LaplaceTransform.BinomialKernel.Basic` treats the rescaled integral
`∫₀^∞ e^{-t} t^{a - 1} (1 + t / z)^c dt`, which for `|arg z| < π / 2` is `z^a` times the integral
along the positive axis, and which converges and has the expansion in `|arg z| ≤ π - δ`.
For natural `a - 1`, `Complex.kummerLaplace` is the integral along the ray bisecting the sector,
continued across the slit plane.

## Main results

* `TauCeti.integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow`: the integral along a ray
  converges.
* `TauCeti.differentiableOn_rayLaplace_cpow_mul_one_add_cpow`: the integral along a ray is
  holomorphic.
* `TauCeti.eqOn_rayLaplace_cpow_mul_one_add_cpow`: the integrals along the rays `θ` and `θ'`
  agree where the strips `|Im ζ + θ| < π / 2` and `|Im ζ + θ'| < π / 2` meet.
* `TauCeti.hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow`: the expansion.

## References

* *NIST Digital Library of Mathematical Functions*, 2.4(i), 13.4.4 and 13.7.3,
  <https://dlmf.nist.gov/2.4.i>, <https://dlmf.nist.gov/13>.
-/

public section

open Asymptotics Bornology Complex Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-- The kernel `t^{a - 1} (1 + t)^c` is holomorphic on the slit plane. -/
private theorem differentiableOn_kernel (a c : ℂ) :
    DifferentiableOn ℂ (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c)
      {t | t ≠ 0 ∧ -π < arg t ∧ arg t < π} := by
  rintro t ⟨ht0, -, ht⟩
  have hts : t ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨ht.ne, ht0⟩
  have h1 : 1 + t ∈ slitPlane := by simpa using ofReal_add_mem_slitPlane hts zero_le_one
  exact ((differentiableAt_id.cpow_const hts).mul
    ((differentiableAt_id.const_add 1).cpow_const h1)).differentiableWithinAt

/-- The remainder of the kernel after `N` terms of its expansion at `0`, bounded on a sector. -/
private theorem exists_norm_kernel_sub_sum_le (a c : ℂ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℂ, t ≠ 0 → |arg t| ≤ π - δ →
      ‖t ^ (a - 1) * (1 + t) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * t ^ (a + k - 1)‖ ≤
        C * (‖t‖ ^ (a.re + N - 1) * (1 + ‖t‖) ^ max 0 c.re) := by
  obtain ⟨C, hC, h⟩ := exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le c N hδ
  refine ⟨Real.exp (π * |(a - 1).im|) * C, by positivity, fun t ht0 ht ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.range N, Ring.choose c k * t ^ (a + k - 1) =
      t ^ (a - 1) * ∑ k ∈ Finset.range N, Ring.choose c k * t ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_sub_right_comm, cpow_add _ _ ht0, cpow_natCast]
    ring
  rw [hsum, ← mul_sub, norm_mul, add_sub_right_comm, Real.rpow_add_natCast (norm_ne_zero_iff.2 ht0)]
  calc _ ≤ ‖t‖ ^ (a - 1).re * Real.exp (π * |(a - 1).im|) *
        (C * (‖t‖ ^ N * (1 + ‖t‖) ^ max 0 c.re)) :=
        mul_le_mul (norm_cpow_le_mul_exp t _) (h t ht) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sub_re, one_re]; ring

/-- The expansion of the kernel at `0` on the closed subsectors of the slit plane. -/
private theorem isBigO_kernel_sub_sum (a c : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c -
        ∑ k ∈ Finset.range N, Ring.choose c k * t ^ (a + k - 1))
      =O[𝓝[{t | t ≠ 0 ∧ -π + δ ≤ arg t ∧ arg t ≤ π - δ}] 0] fun t ↦ ‖t‖ ^ ((a + N).re - 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_kernel_sub_sum_le a c N hδ
  refine IsBigO.of_bound (C * 2 ^ max 0 c.re) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
    with t ⟨ht0, ht₁, ht₂⟩ ht
  have ht1 : ‖t‖ ≤ 1 := by simpa using ht
  rw [Real.norm_of_nonneg (by positivity), add_re, natCast_re, mul_assoc,
    mul_comm ((2 : ℝ) ^ _)]
  refine (h t ht0 (abs_le.2 ⟨by linarith, ht₂⟩)).trans ?_
  gcongr
  linarith

/-- The kernel is subexponential at infinity on the closed subsectors of the slit plane. -/
private theorem isBigO_kernel_exp (a c : ℂ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c)
      =O[cobounded ℂ ⊓ 𝓟 {t | -π + δ ≤ arg t ∧ arg t ≤ π - δ}] fun t ↦ Real.exp (σ * ‖t‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_kernel_sub_sum_le a c 0 hδ
  have hexp : (fun t : ℂ ↦ ‖t‖ ^ (a.re - 1 + max 0 c.re))
      =O[cobounded ℂ ⊓ 𝓟 {t | -π + δ ≤ arg t ∧ arg t ≤ π - δ}] fun t ↦ Real.exp (σ * ‖t‖) :=
    ((isLittleO_rpow_exp_pos_mul_atTop _ hσ).isBigO.comp_tendsto
      tendsto_norm_cobounded_atTop).mono inf_le_left
  refine (IsBigO.of_bound (C * 2 ^ max 0 c.re) ?_).trans hexp
  filter_upwards [mem_inf_of_left (tendsto_norm_cobounded_atTop.eventually_ge_atTop 1),
    mem_inf_of_right (mem_principal_self _)] with t ht1 ⟨ht₁, ht₂⟩
  have ht0 : 0 < ‖t‖ := by linarith
  have hb := h t (norm_pos_iff.1 ht0) (abs_le.2 ⟨by linarith, ht₂⟩)
  rw [Finset.sum_range_zero, sub_zero, Nat.cast_zero, add_zero] at hb
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add ht0]
  calc _ ≤ C * (‖t‖ ^ (a.re - 1) * (2 * ‖t‖) ^ max 0 c.re) := by
        refine hb.trans ?_
        gcongr
        linarith
    _ = _ := by rw [Real.mul_rpow zero_le_two ht0.le]; ring

/-- Far out on any ray, also the negative axis, the kernel has polynomial growth, so its product
with `e^{-w r}` is integrable there for `Re w > 0`. -/
private theorem integrableOn_kernel_ray_Ioi_two (a c : ℂ) (θ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 2) := by
  set s : ℝ := |(a - 1).re| + |c.re|
  have hs : -1 < s := by linarith [abs_nonneg (a - 1).re, abs_nonneg c.re]
  have hg : IntegrableOn (fun r : ℝ ↦ r ^ s * Real.exp (-w.re * r)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hw
  refine ((hg.mono_set (Ioi_subset_Ioi zero_le_two)).const_mul
    (Real.exp (π * |(a - 1).im|) * (2 ^ |c.re| * Real.exp (π * |c.im|)))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 2 < r)
  have hr0 : 0 < r := by linarith
  have hnorm : ‖(r : ℂ) * cexp (θ * I)‖ = r := norm_ofReal_mul_exp_mul_I hr0.le θ
  have hlow : 1 ≤ ‖1 + (r : ℂ) * cexp (θ * I)‖ := by
    have := norm_sub_le_norm_add ((r : ℂ) * cexp (θ * I)) 1
    rw [hnorm, norm_one, add_comm] at this
    linarith
  have hup : ‖1 + (r : ℂ) * cexp (θ * I)‖ ≤ 2 * r := by
    refine (norm_one_add_ofReal_mul_exp_mul_I_le θ r).trans ?_
    rw [abs_of_pos hr0]
    linarith
  have h₁ : ‖((r : ℂ) * cexp (θ * I)) ^ (a - 1)‖ ≤
      r ^ |(a - 1).re| * Real.exp (π * |(a - 1).im|) := by
    refine (norm_cpow_le_mul_exp _ _).trans ?_
    rw [hnorm]
    gcongr
    · linarith
    · exact le_abs_self _
  have h₂ : ‖(1 + (r : ℂ) * cexp (θ * I)) ^ c‖ ≤ (2 * r) ^ |c.re| * Real.exp (π * |c.im|) := by
    refine (norm_cpow_le_mul_exp _ _).trans ?_
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hlow (le_abs_self _)).trans (by gcongr)
  have hexp : ‖cexp (-(w * r))‖ = Real.exp (-w.re * r) := by simp [norm_exp]
  rw [norm_smul, norm_mul, hexp]
  calc _ ≤ Real.exp (-w.re * r) * (r ^ |(a - 1).re| * Real.exp (π * |(a - 1).im|) *
        ((2 * r) ^ |c.re| * Real.exp (π * |c.im|))) := by gcongr
    _ = _ := by
        rw [Real.mul_rpow zero_le_two hr0.le, Real.rpow_add hr0]
        ring

/-- Whether the Laplace integral of the kernel along a ray converges at `w`, `Re w > 0`, does not
depend on `w`. -/
private theorem integrableOn_kernel_ray_of_integrableOn {a c : ℂ} {θ : ℝ} {w w' : ℂ}
    (h : IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0)) (hw' : 0 < w'.re) :
    IntegrableOn (fun r : ℝ ↦ cexp (-(w' * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_two]
  refine IntegrableOn.union ?_ (integrableOn_kernel_ray_Ioi_two a c θ hw')
  refine (IntegrableOn.continuousOn_mul_of_subset (g := fun r : ℝ ↦ cexp ((w - w') * r))
    (by fun_prop) (h.mono_set Ioc_subset_Ioi_self) isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).congr_fun (fun r _ ↦ ?_) measurableSet_Ioc
  simp only [smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 3
  ring

/-- For `Re a ≤ 0` the Laplace integral of the kernel diverges at `0` along every ray, so
`rayLaplace` is `0`. -/
private theorem rayLaplace_kernel_eq_zero {a : ℂ} (ha : a.re ≤ 0) (c : ℂ) (θ : ℝ) (ζ : ℂ) :
    rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ ζ = 0 := by
  rw [rayLaplace_def, integral_undef, smul_zero]
  intro h
  set w := cexp (ζ + θ * I)
  -- the integrand is `r^{a - 1} G(r)` with `G` continuous at `0` and `G(0) ≠ 0`
  set G : ℝ → ℂ := fun r ↦ cexp (-(w * r)) * (cexp (θ * I) ^ (a - 1) *
    (1 + r * cexp (θ * I)) ^ c)
  have hG : ContinuousAt G 0 := by
    have h1 : ContinuousAt (fun r : ℝ ↦ (1 + (r : ℂ) * cexp (θ * I)) ^ c) 0 :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (by simp)
    exact ContinuousAt.mul (by fun_prop) (continuousAt_const.mul h1)
  have hG0 : G 0 ≠ 0 := by simp [G]
  have hO : (fun r : ℝ ↦ (r : ℂ) ^ (a - 1)) =O[𝓝[>] 0] fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c) := by
    have h1 := ((hG.inv₀ hG0).isBigO_one ℂ).mono (nhdsWithin_le_nhds (s := Ioi 0))
    refine (((isBigO_refl (fun r : ℝ ↦ cexp (-(w * r)) • ((r * cexp (θ * I)) ^ (a - 1) *
      (1 + r * cexp (θ * I)) ^ c)) _).mul h1).congr' ?_ (by simp))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hG.eventually_ne hG0)] with r (hr : 0 < r) hGr
    have : cexp (-(w * r)) • ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c) =
        (r : ℂ) ^ (a - 1) * G r := by
      simp only [G, ofReal_mul_cpow hr.le, smul_eq_mul]
      ring
    rw [this, Pi.inv_apply, mul_inv_cancel_right₀ hGr]
  obtain ⟨s, hs, hint⟩ := hO.integrableAtFilter
    (Measurable.stronglyMeasurable (by fun_prop)).stronglyMeasurableAtFilter
    ⟨Ioi 0, self_mem_nhdsWithin, h⟩
  obtain ⟨u, hu, hus⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  have := (intervalIntegral.integrableOn_Ioo_cpow_iff hu).1 (hint.mono_set hus)
  rw [sub_re, one_re] at this
  linarith

/-- **Convergence of the Laplace integral of a binomial kernel along a ray.** For `Re a > 0`,
`|θ| < π` and `Re w > 0`, the integrand `e^{-w r} q (r e^{iθ})` of `rayLaplace`, with
`q (t) = t^{a - 1} (1 + t)^c`, is absolutely integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow {a : ℂ} (ha : 0 < a.re) (c : ℂ)
    {θ : ℝ} (hθ : |θ| < π) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0) :=
  integrableOn_cexp_neg_mul_smul_ray (σ := w.re / 2) le_rfl le_rfl
    (differentiableOn_kernel a c).continuousOn ha
    (fun δ hδ ↦ by simpa using isBigO_kernel_sub_sum a c hδ 0)
    (fun _ hδ ↦ isBigO_kernel_exp a c (half_pos hw) hδ) (abs_lt.1 hθ) (half_lt_self hw)

/-- **The Laplace integral of a binomial kernel along a ray is holomorphic.** For every `θ`,
`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt` is a holomorphic function of `ζ` in the strip
`|Im ζ + θ| < π / 2`, where `z = exp ζ`. Where the integral diverges, for instance for `Re a ≤ 0`,
it does so in the whole strip, and `rayLaplace` is `0`. -/
theorem differentiableOn_rayLaplace_cpow_mul_one_add_cpow (a c : ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ)
      {ζ | |ζ.im + θ| < π / 2} := by
  by_cases h : ∃ w : ℂ, IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0)
  · obtain ⟨w, hw⟩ := h
    exact (differentiableOn_rayLaplace (σ := 0) fun w' hw' ↦
      integrableOn_kernel_ray_of_integrableOn hw hw').mono fun ζ hζ ↦
        mem_rayLaplaceDomain.2 ⟨hζ, re_cexp_add_ofReal_mul_I_pos hζ⟩
  · refine (differentiableOn_const 0).congr fun ζ _ ↦ ?_
    rw [rayLaplace_def, integral_undef fun hi ↦ h ⟨_, hi⟩, smul_zero]

/-- **Rotating the ray in the Laplace integral of a binomial kernel.** The integrals of
`e^{-z t} t^{a - 1} (1 + t)^c` along two rays `|θ|, |θ'| < π` agree at `z = exp ζ` when
`|Im ζ + θ| < π / 2` and `|Im ζ + θ'| < π / 2`. For `Re a ≤ 0` both diverge, and `rayLaplace` is
`0`. -/
theorem eqOn_rayLaplace_cpow_mul_one_add_cpow (a c : ℂ) {θ θ' : ℝ} (hθ : |θ| < π)
    (hθ' : |θ'| < π) :
    EqOn (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ)
      (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ')
      {ζ | |ζ.im + θ| < π / 2 ∧ |ζ.im + θ'| < π / 2} := by
  rintro ζ ⟨hζ, hζ'⟩
  rcases le_or_gt a.re 0 with ha | ha
  · rw [rayLaplace_kernel_eq_zero ha, rayLaplace_kernel_eq_zero ha]
  have hpos := lt_min (re_cexp_add_ofReal_mul_I_pos hζ) (re_cexp_add_ofReal_mul_I_pos hζ')
  refine eqOn_rayLaplace (σ := min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re / 2) le_rfl le_rfl
    (differentiableOn_kernel a c) ha
    (fun δ hδ ↦ by simpa using isBigO_kernel_sub_sum a c hδ 0)
    (fun δ hδ ↦ isBigO_kernel_exp a c (half_pos hpos) hδ) (abs_lt.1 hθ) (abs_lt.1 hθ')
    ⟨mem_rayLaplaceDomain.2 ⟨hζ, ?_⟩, mem_rayLaplaceDomain.2 ⟨hζ', ?_⟩⟩
  · exact (half_lt_self hpos).trans_le (min_le_left _ _)
  · exact (half_lt_self hpos).trans_le (min_le_right _ _)

/-- **The expansion of the Laplace integral of a binomial kernel along a ray.** For `Re a > 0`,
`|θ| < π` and `δ > 0`,
`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt ∼ ∑ (c choose k) Γ(a + k) z^{-a-k}` as `z → ∞` in
`|arg z + θ| ≤ π / 2 - δ`, where `z = exp ζ`, `arg z` means `Im ζ`, and `z^{-a-k}` means
`exp (-(a + k) ζ)`. -/
theorem hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow {a : ℂ} (ha : 0 < a.re) (c : ℂ)
    {θ δ : ℝ} (hθ : |θ| < π) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ π / 2 - δ})
      (fun k ζ ↦ cexp (-((a + k) * ζ))) (fun k ↦ Gamma (a + k) * Ring.choose c k)
      (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ) :=
  hasAsymptoticExpansion_rayLaplace (α := fun k ↦ a + k) le_rfl le_rfl
    (differentiableOn_kernel a c).continuousOn
    (fun k ↦ by rw [add_re, natCast_re]; positivity)
    (fun _ hδ N ↦ isBigO_kernel_sub_sum a c hδ N)
    (fun _ hδ ↦ isBigO_kernel_exp a c one_pos hδ) (abs_lt.1 hθ) hδ

end TauCeti
