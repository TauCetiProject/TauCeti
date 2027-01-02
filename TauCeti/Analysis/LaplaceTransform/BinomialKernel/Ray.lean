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
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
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

* `Complex.integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow`: the integral along a ray
  converges.
* `Complex.differentiableOn_rayLaplace_cpow_mul_one_add_cpow`: the integral along a ray is
  holomorphic.
* `Complex.eqOn_rayLaplace_cpow_mul_one_add_cpow`: the integrals along the rays `θ` and `θ'`
  agree where the strips `|Im ζ + θ| < π / 2` and `|Im ζ + θ'| < π / 2` meet.
* `Complex.rayLaplace_cpow_mul_one_add_cpow_eq_integral`: for `|Im ζ| < π` the integral along a ray
  is `z^{-a}` times the rescaled integral.
* `Complex.hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow`: the expansion.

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

/-- The expansion of the kernel at `0`, from every direction. -/
private theorem isBigO_kernel_sub_sum (a c : ℂ) (N : ℕ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c -
        ∑ k ∈ Finset.range N, Ring.choose c k * t ^ (a + k - 1))
      =O[𝓝[≠] 0] fun t ↦ ‖t‖ ^ ((a + N).re - 1) := by
  have ha : (fun t : ℂ ↦ t ^ (a - 1)) =O[𝓝[≠] 0] fun t ↦ ‖t‖ ^ (a.re - 1) := by
    simpa using isBigO_cpow_rpow (l := 𝓝[≠] 0) (f := fun t : ℂ ↦ t) (g := fun _ ↦ a - 1)
      isBoundedUnder_const
  refine (ha.mul ((isBigO_one_add_cpow_sub_sum c N).mono nhdsWithin_le_nhds).norm_right).congr'
    ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  · rw [mul_sub, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [add_sub_right_comm, cpow_add _ _ ht, cpow_natCast]
    ring
  · rw [norm_pow, add_re, natCast_re, add_sub_right_comm,
      Real.rpow_add_natCast (norm_ne_zero_iff.2 ht)]

/-- The size of the kernel at `0`: the expansion with no terms. -/
private theorem isBigO_kernel_zero (a c : ℂ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c) =O[𝓝[≠] 0] fun t ↦ ‖t‖ ^ (a.re - 1) := by
  simpa using isBigO_kernel_sub_sum a c 0

/-- A polynomial bound for the kernel outside the disc of radius `2`. -/
private theorem norm_kernel_le (a c : ℂ) {t : ℂ} (ht : 2 ≤ ‖t‖) :
    ‖t ^ (a - 1) * (1 + t) ^ c‖ ≤
      Real.exp (π * |(a - 1).im|) * (2 ^ |c.re| * Real.exp (π * |c.im|)) *
        ‖t‖ ^ (|(a - 1).re| + |c.re|) := by
  have ht0 : 0 < ‖t‖ := by linarith
  have hlow : 1 ≤ ‖1 + t‖ := by
    have := norm_sub_le_norm_add t 1
    rw [norm_one, add_comm] at this
    linarith
  have hup : ‖1 + t‖ ≤ 2 * ‖t‖ := by
    have := norm_add_le 1 t
    rw [norm_one] at this
    linarith
  have h₁ : ‖t ^ (a - 1)‖ ≤ ‖t‖ ^ |(a - 1).re| * Real.exp (π * |(a - 1).im|) := by
    refine (norm_cpow_le_mul_exp _ _).trans ?_
    gcongr
    · linarith
    · exact le_abs_self _
  have h₂ : ‖(1 + t) ^ c‖ ≤ (2 * ‖t‖) ^ |c.re| * Real.exp (π * |c.im|) := by
    refine (norm_cpow_le_mul_exp _ _).trans ?_
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hlow (le_abs_self _)).trans (by gcongr)
  rw [norm_mul]
  calc _ ≤ ‖t‖ ^ |(a - 1).re| * Real.exp (π * |(a - 1).im|) *
        ((2 * ‖t‖) ^ |c.re| * Real.exp (π * |c.im|)) := by gcongr
    _ = _ := by
        rw [Real.mul_rpow zero_le_two ht0.le, Real.rpow_add ht0]
        ring

/-- The kernel is subexponential at infinity. -/
private theorem isBigO_kernel_exp (a c : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    (fun t : ℂ ↦ t ^ (a - 1) * (1 + t) ^ c)
      =O[cobounded ℂ] fun t ↦ Real.exp (σ * ‖t‖) := by
  have hexp : (fun t : ℂ ↦ ‖t‖ ^ (|(a - 1).re| + |c.re|))
      =O[cobounded ℂ] fun t ↦ Real.exp (σ * ‖t‖) :=
    (isLittleO_rpow_exp_pos_mul_atTop _ hσ).isBigO.comp_tendsto tendsto_norm_cobounded_atTop
  refine (IsBigO.of_bound
    (Real.exp (π * |(a - 1).im|) * (2 ^ |c.re| * Real.exp (π * |c.im|))) ?_).trans hexp
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 2] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_kernel_le a c ht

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
  have hnorm : ‖(r : ℂ) * cexp (θ * I)‖ = r :=
    norm_ofReal_mul_exp_mul_I (zero_le_two.trans hr.le) θ
  have hexp : ‖cexp (-(w * r))‖ = Real.exp (-w.re * r) := by simp [norm_exp]
  have hk := norm_kernel_le a c (t := r * cexp (θ * I)) (hr.le.trans hnorm.ge)
  rw [hnorm] at hk
  rw [norm_smul, hexp]
  exact (mul_le_mul_of_nonneg_left hk (Real.exp_nonneg _)).trans_eq (by ring)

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
theorem _root_.Complex.integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow
    {a : ℂ} (ha : 0 < a.re) (c : ℂ) {θ : ℝ} (hθ : |θ| < π) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0) :=
  integrableOn_cexp_neg_mul_smul_ray (σ := w.re / 2) le_rfl le_rfl
    (differentiableOn_kernel a c).continuousOn ha
    (fun _ _ ↦ (isBigO_kernel_zero a c).mono (nhdsWithin_mono _ fun _ ht ↦ ht.1))
    (fun _ _ ↦ (isBigO_kernel_exp a c (half_pos hw)).mono inf_le_left)
    (abs_lt.1 hθ) (half_lt_self hw)

/-- For any real `s` and `Re z > 0`, the kernel `e^{−zt} (1 + s i t)^{a−1}` is integrable
on `(0, ∞)`. -/
theorem _root_.Complex.integrableOn_exp_neg_mul_one_add_cpow (s : ℝ) (a : ℂ) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) * (1 + s * I * t) ^ (a - 1)) (Ioi 0) := by
  by_cases hs : s = 0
  · simpa [hs] using integrableOn_cpow_mul_exp_neg_mul_Ioi (s := 1) (by simp) hz
  have hp := abs_pos.mpr hs
  have hsign : s / |s| = 1 ∨ s / |s| = -1 := by
    rcases lt_or_gt_of_ne hs with h | h
    · right
      rw [abs_of_neg h, div_neg_eq_neg_div, div_self hs]
    · left
      rw [abs_of_pos h, div_self hs]
  have hθ : |s / |s| * (π / 2)| < π := by
    rcases hsign with h | h <;> simp [h, abs_of_pos Real.pi_div_two_pos, Real.pi_pos]
  have hw : 0 < (z / (|s| : ℝ)).re := by
    rw [div_ofReal_re]
    exact div_pos hz hp
  have h := integrableOn_cexp_neg_mul_smul_ray_cpow_mul_one_add_cpow (a := 1) (by simp)
    (a - 1) hθ hw
  have hrot : cexp ((s / |s| * (π / 2) : ℝ) * I) = (s / |s| : ℝ) * I := by
    rw [ofReal_mul, ofReal_div π, ofReal_ofNat]
    exact exp_sign_mul_pi_div_two_mul_I hsign
  rw [← mul_zero |s|] at h
  refine ((integrableOn_Ioi_comp_mul_left_iff _ 0 hp).2 h).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  simp only [hrot, sub_self, cpow_zero, one_mul, smul_eq_mul]
  push_cast
  have hn : (↑|s| : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [show z / ↑|s| * (↑|s| * t) = z * t by field_simp,
    show (↑|s| * (t : ℂ)) * (s / ↑|s| * I) = s * I * t by field_simp]

/-- **The Laplace integral of a binomial kernel along a ray is holomorphic.** For every `θ`,
`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt` is a holomorphic function of `ζ` in the strip
`|Im ζ + θ| < π / 2`, where `z = exp ζ`. Where the integral diverges, for instance for `Re a ≤ 0`,
it does so in the whole strip, and `rayLaplace` is `0`. -/
theorem _root_.Complex.differentiableOn_rayLaplace_cpow_mul_one_add_cpow (a c : ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ)
      {ζ | |ζ.im + θ| < π / 2} := by
  by_cases h : ∃ w : ℂ, IntegrableOn (fun r : ℝ ↦ cexp (-(w * r)) •
      ((r * cexp (θ * I)) ^ (a - 1) * (1 + r * cexp (θ * I)) ^ c)) (Ioi 0)
  · obtain ⟨w, hw⟩ := h
    exact (differentiableOn_rayLaplace (σ := 0) fun w' hw' ↦
      integrableOn_kernel_ray_of_integrableOn hw hw').mono fun ζ hζ ↦
        mem_rayLaplaceDomain.2 ⟨hζ, re_exp_pos_of_abs_im_lt (by simpa using hζ)⟩
  · refine (differentiableOn_const 0).congr fun ζ _ ↦ ?_
    rw [rayLaplace_def, integral_undef fun hi ↦ h ⟨_, hi⟩, smul_zero]

/-- **Rotating the ray in the Laplace integral of a binomial kernel.** The integrals of
`e^{-z t} t^{a - 1} (1 + t)^c` along two rays `|θ|, |θ'| < π` agree at `z = exp ζ` when
`|Im ζ + θ| < π / 2` and `|Im ζ + θ'| < π / 2`. For `Re a ≤ 0` both diverge, and `rayLaplace` is
`0`. -/
theorem _root_.Complex.eqOn_rayLaplace_cpow_mul_one_add_cpow (a c : ℂ) {θ θ' : ℝ} (hθ : |θ| < π)
    (hθ' : |θ'| < π) :
    EqOn (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ)
      (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ')
      {ζ | |ζ.im + θ| < π / 2 ∧ |ζ.im + θ'| < π / 2} := by
  rintro ζ ⟨hζ, hζ'⟩
  rcases le_or_gt a.re 0 with ha | ha
  · rw [rayLaplace_kernel_eq_zero ha, rayLaplace_kernel_eq_zero ha]
  have hpos : 0 < min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re :=
    lt_min (re_exp_pos_of_abs_im_lt (by simpa using hζ))
      (re_exp_pos_of_abs_im_lt (by simpa using hζ'))
  refine eqOn_rayLaplace (σ := min (cexp (ζ + θ * I)).re (cexp (ζ + θ' * I)).re / 2) le_rfl le_rfl
    (differentiableOn_kernel a c) ha
    (fun _ _ ↦ (isBigO_kernel_zero a c).mono (nhdsWithin_mono _ fun _ ht ↦ ht.1))
    (fun _ _ ↦ (isBigO_kernel_exp a c (half_pos hpos)).mono inf_le_left)
    (abs_lt.1 hθ) (abs_lt.1 hθ')
    ⟨mem_rayLaplaceDomain.2 ⟨hζ, ?_⟩, mem_rayLaplaceDomain.2 ⟨hζ', ?_⟩⟩
  · exact (half_lt_self hpos).trans_le (min_le_left _ _)
  · exact (half_lt_self hpos).trans_le (min_le_right _ _)

/-- **The Laplace integral of a binomial kernel along a ray as a rescaled integral.** For `|θ| < π`,
`|Im ζ| < π` and `|Im ζ + θ| < π / 2`, with `z = exp ζ`,
`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt = z^{-a} ∫₀^∞ e^{-t} t^{a - 1} (1 + t / z)^c dt`.
The right-hand side is `z^{-a} F(1 / z)`, where `F` is the integral of
`TauCeti.Analysis.LaplaceTransform.BinomialKernel.Basic`; the integrals along the rays continue
`z^{-a} F(1 / z)` from `|Im ζ| < π` to `|Im ζ| < 3π / 2`. -/
theorem _root_.Complex.rayLaplace_cpow_mul_one_add_cpow_eq_integral (a c : ℂ) {θ : ℝ}
    (hθ : |θ| < π) {ζ : ℂ} (hζ : |ζ.im| < π) (hζθ : |ζ.im + θ| < π / 2) :
    rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ ζ = cexp (-(a * ζ)) *
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (1 + cexp (-ζ) * t) ^ c := by
  -- rotate to the ray `-Im ζ`, along which `z t` is positive
  have hζ' := abs_lt.1 hζ
  have hexp : cexp (-(a * ζ)) = cexp (-ζ) * cexp ((a - 1) * -ζ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.eqOn_rayLaplace_cpow_mul_one_add_cpow a c hθ (θ' := -ζ.im) (by rwa [abs_neg])
    ⟨hζθ, by simpa using Real.pi_pos⟩, rayLaplace_neg_im, smul_eq_mul, hexp, mul_assoc,
    ← integral_const_mul (cexp ((a - 1) * -ζ))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hpow : (cexp (-ζ) * t) ^ (a - 1) = (t : ℂ) ^ (a - 1) * cexp ((a - 1) * -ζ) := by
    rw [mul_comm, ofReal_mul_cpow ht.le,
      exp_cpow (by rw [neg_im]; linarith) (by rw [neg_im]; linarith)]
  simp only [smul_eq_mul]
  rw [hpow]
  ring

/-- **The expansion of the Laplace integral of a binomial kernel along a ray.** For `Re a > 0`,
`|θ| < π` and `δ > 0`,
`∫₀^{∞ e^{iθ}} e^{-z t} t^{a - 1} (1 + t)^c dt ∼ ∑ (c choose k) Γ(a + k) z^{-a-k}` as `z → ∞` in
`|arg z + θ| ≤ π / 2 - δ`, where `z = exp ζ`, `arg z` means `Im ζ`, and `z^{-a-k}` means
`exp (-(a + k) ζ)`. -/
theorem _root_.Complex.hasAsymptoticExpansion_rayLaplace_cpow_mul_one_add_cpow
    {a : ℂ} (ha : 0 < a.re) (c : ℂ) {θ δ : ℝ} (hθ : |θ| < π) (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {ζ | |ζ.im + θ| ≤ π / 2 - δ})
      (fun k ζ ↦ cexp (-((a + k) * ζ))) (fun k ↦ Gamma (a + k) * Ring.choose c k)
      (rayLaplace (fun t ↦ t ^ (a - 1) * (1 + t) ^ c) θ) :=
  hasAsymptoticExpansion_rayLaplace (α := fun k ↦ a + k) le_rfl le_rfl
    (differentiableOn_kernel a c).continuousOn
    (fun k ↦ by rw [add_re, natCast_re]; positivity)
    (fun _ _ N ↦ (isBigO_kernel_sub_sum a c N).mono (nhdsWithin_mono _ fun _ ht ↦ ht.1))
    (fun _ _ ↦ (isBigO_kernel_exp a c one_pos).mono inf_le_left) (abs_lt.1 hθ) hδ

end TauCeti
