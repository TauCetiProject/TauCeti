/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Mild solutions of the stochastic heat equation on the line

Let `ξ` be a space-time white noise on `ℝ × ℝ`. This file defines the mild solutions of the
stochastic heat equation

`∂_t Z = (κ/2) ∂²_x Z + β Z ξ` on `(t₀, t₀ + T] × ℝ`

with a random initial measure `Z₀` of Gaussian growth: almost surely `∫ exp (-c y²) Z₀(dy) < ∞` for
every `c > 0`. This class contains the point masses and the measures `exp (h₀ y) dy` for functions
`h₀` of less than quadratic growth. The diffusivity `κ` is meant to be positive, and this overview
assumes `κ > 0`; a theorem states the hypothesis where it needs it.

The kernel is `p_t(x, y) = (2πκt)^(-1/2) exp (-(x - y)² / (2κt))`, which is
`TauCeti.heatKernel (κ t / 2) (x - y)`, because `TauCeti.heatKernel` is the kernel of `∂_t = Δ`; it
is also the density of the Gaussian law of variance `κ t`
(`TauCeti.heatKernel_real_eq_gaussianPDFReal`). So the flow of the initial datum is
`TauCeti.gaussWeierstrass (Z₀ ω) (κ r / 2) x`.

The kernel has the finite energy `∫_(0,r) ∫ p_(r-s)(x, y)² dy ds = √(r / (πκ))`. Hence a solution
with bounded second moments has the mean `∫ p_r(x, y) Z₀(dy)` for a deterministic datum. For the
initial datum `δ_{x₀}` bounded second moments would therefore force the mean `(2πκr)^(-1/2)` at
`x₀`, which is unbounded as `r → 0`. So, for `T > 0`, no solution from a point mass has bounded
second moments: uniqueness classes for such data have to allow a singularity at `r = 0`. The mean of
a solution from a point mass is not computed here.

## Main definitions

* `TauCeti.IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z`: the field `Z` is a mild solution on the
  line.

## Main results

* `TauCeti.isLineWalshMildSolution_iff`: the definition in terms of the Gauss–Weierstrass integral.
* `TauCeti.IsLineWalshMildSolution.add`, `TauCeti.IsLineWalshMildSolution.mul_of_measurable_zero`,
  `TauCeti.IsLineWalshMildSolution.const_smul` and
  `TauCeti.isLineWalshMildSolution_translateTime_iff`: superposition, random factors
  known at the initial time, and translation in time.
* `TauCeti.isLineWalshMildSolution_smul_noise_iff`: a factor of the noise is a factor of the
  coupling.
* `TauCeti.lintegral_enorm_heatKernel_sub_sq_timeMeasure`: the energy of the kernel.
* `TauCeti.IsLineWalshMildSolution.integral_eq_integral_gaussWeierstrass`: the mean of a solution
  for which the stochastic convolution has finite mean energy, which holds for almost everywhere
  bounded second moments (`TauCeti.lintegral_fieldEnergy_duhamelField_heatKernel_ne_top`).
* `TauCeti.IsLineWalshMildSolution.not_hasSecondMomentBigO_one_of_dirac`: solutions from a
  point mass have unbounded second moments, for `κ > 0` and `T > 0`.
* `TauCeti.lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure` and
  `TauCeti.lintegral_enorm_heatKernel_mul_gaussWeierstrass_sq_timeMeasure_le`: the energy of the
  kernel against a heat flow, computed for a point mass and bounded for a measure.
* `TauCeti.isLineWalshMildSolution_gaussWeierstrass`: for `β = 0` the heat flow of a deterministic
  datum of Gaussian growth is a solution; for `κ > 0`, a nonnegative constant is a solution
  (`TauCeti.isLineWalshMildSolution_const`).

## References

* G. Amir, I. Corwin, J. Quastel, *Probability distribution of the free energy of the continuum
  directed random polymer in 1+1 dimensions*, Comm. Pure Appl. Math. 64 (2011), arXiv:1003.0443,
  (1.5).
* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, (14) and (18).
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ β t₀ : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {r T : ℝ≥0} {x : ℝ} {Z₀ Z₀' : Ω → Measure ℝ} {Z Z' : ℝ≥0 → ℝ → Ω → ℝ} {μ₀ : Measure ℝ}

/-- **Mild solutions on the line.** The random field `Z` is a mild solution on `(t₀, t₀ + T] × ℝ`,
with times counted from `t₀`, of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` driven
by the space-time noise `W`, with initial datum the random measure `Z₀`, which has Gaussian growth.
It is meant for `κ > 0`. -/
structure IsLineWalshMildSolution (κ β : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) (Z₀ : Ω → Measure ℝ) (Z : ℝ≥0 → ℝ → Ω → ℝ) : Prop
    extends
      IsWalshMildSolution (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) univ β ℱ t₀ W P T Z₀ Z where
  /-- The initial datum has Gaussian growth, at every rate. -/
  ae_integrable_exp : ∀ᵐ ω ∂P, ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) (Z₀ ω)

/-- A random field is a mild solution on the line when it is predictable, the initial datum is known
at the initial time and has Gaussian growth, and almost surely `Z(r, x)` is the heat flow of the
initial datum plus `β` times the stochastic convolution. -/
theorem isLineWalshMildSolution_iff : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z ↔
    IsPredictableField ℱ Z ∧ Measurable[ℱ 0] Z₀ ∧
      (∀ᵐ ω ∂P, ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) (Z₀ ω)) ∧
        ∀ r ∈ Ioc 0 T, ∀ x, ∃ I : Ω → ℝ, IsWalshIntegral ℱ t₀ W P r
          (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) I ∧
            Z r x =ᵐ[P] fun ω ↦ gaussWeierstrass (Z₀ ω) (κ * r / 2) x + β * I ω := by
  simp only [gaussWeierstrass_def]
  refine ⟨fun h ↦ ⟨h.isPredictableField, h.measurable_initial, h.ae_integrable_exp,
    fun r hr x ↦ h.exists_isWalshIntegral r hr x (mem_univ x)⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂, fun _ _ x _ ↦ ?_, fun r hr x _ ↦ h₄ r hr x⟩, h₃⟩⟩
  exact h₃.mono fun ω h ↦ integrable_heatKernel_sub_of_forall_real h _ x

/-- **Translation in time.** The mild solutions after `t₀ + c` driven by the noise translated by `c`
are the mild solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isLineWalshMildSolution_translateTime_iff (c : ℝ) :
    IsLineWalshMildSolution κ β ℱ (t₀ + c) (fun φ ↦ W (translateTime volume c φ)) P T Z₀ Z ↔
      IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z :=
  ⟨fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).1 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩,
    fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).2 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩⟩

/-- **Multiples of the noise.** For `c ≠ 0` the solutions with the coupling `β` driven by the noise
`c W` are the solutions with the coupling `β c` driven by the noise `W`. -/
theorem isLineWalshMildSolution_smul_noise_iff {c : ℝ} (hc : c ≠ 0) :
    IsLineWalshMildSolution κ β ℱ t₀ (c • W) P T Z₀ Z ↔
      IsLineWalshMildSolution κ (β * c) ℱ t₀ W P T Z₀ Z :=
  ⟨fun h ↦ ⟨(isWalshMildSolution_smul_noise_iff hc).1 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩,
    fun h ↦ ⟨(isWalshMildSolution_smul_noise_iff hc).2 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩⟩

namespace IsLineWalshMildSolution

/-- A solution up to the time `T` is a solution up to every earlier time. -/
theorem mono (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z) {S : ℝ≥0} (hS : S ≤ T) :
    IsLineWalshMildSolution κ β ℱ t₀ W P S Z₀ Z :=
  ⟨hZ.toIsWalshMildSolution.mono hS Subset.rfl, hZ.ae_integrable_exp⟩

/-- **Modifications.** A predictable field that agrees with a solution almost surely at every time
in `(0, T]` and every point is a solution. -/
theorem congr [SFinite P] (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsPredictableField ℱ Z') (h : ∀ r ∈ Ioc 0 T, ∀ x, Z r x =ᵐ[P] Z' r x) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z' :=
  ⟨hZ.toIsWalshMildSolution.congr
    (fun x _ ↦ .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)) (.of_forall mem_univ) hZ'
    fun r hr x _ ↦ h r hr x, hZ.ae_integrable_exp⟩

/-- **Superposition.** The sum of two solutions driven by the same noise is a solution, whose
initial datum is the sum of the initial data. -/
protected theorem add (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀' Z') :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (Z₀ + Z₀') (Z + Z') :=
  ⟨hZ.toIsWalshMildSolution.add hZ'.toIsWalshMildSolution, by
    filter_upwards [hZ.ae_integrable_exp, hZ'.ae_integrable_exp] with ω h h' c hc
    exact (h c hc).add_measure (h' c hc)⟩

/-- **Random factors.** A nonnegative factor `c` known at the initial time may multiply a solution
and its initial datum. -/
theorem mul_of_measurable_zero (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω) (fun s y ω ↦ c ω * Z s y ω) :=
  ⟨hZ.toIsWalshMildSolution.mul_of_measurable_zero hW hc,
    hZ.ae_integrable_exp.mono fun _ h a ha ↦ (h a ha).smul_measure_nnreal⟩

/-- Nonnegative multiples of a solution are solutions. -/
protected theorem const_smul (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z) (c : ℝ≥0) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (c • Z₀) (c • Z) :=
  ⟨hZ.toIsWalshMildSolution.const_smul c,
    hZ.ae_integrable_exp.mono fun _ h a ha ↦ (h a ha).smul_measure_nnreal⟩

end IsLineWalshMildSolution

/-! ### The energy of the kernel and the mean of solutions -/

/-- **The energy of the heat kernel.** The kernel `p_t(x, y)` of `∂_t = (κ/2) ∂²_x` satisfies
`∫_(0,r) ∫ p_(r-s)(x, y)² dy ds = √(r / (πκ))`. For `κ ≤ 0` both sides are zero by convention. -/
theorem lintegral_enorm_heatKernel_sub_sq_timeMeasure (κ : ℝ) (r : ℝ≥0) (x : ℝ) :
    ∫⁻ z, ‖heatKernel (κ * (r - z.1) / 2) (x - z.2)‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume : Measure ℝ) = ENNReal.ofReal √(r / (π * κ)) := by
  have hm : Measurable fun z : ℝ≥0 × ℝ ↦ ‖heatKernel (κ * (r - z.1) / 2) (x - z.2)‖ₑ ^ 2 :=
    (Measurable.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)).eNorm.pow_const 2
  -- integrate over space, at every time, and reverse the time
  rw [lintegral_prod _ hm.aemeasurable, Probability.lintegral_sub_coe_timeMeasure r
    fun u ↦ ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y)‖ₑ ^ 2]
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos r.coe_nonneg
      (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hκ)), ENNReal.ofReal_zero]
    refine setLIntegral_eq_zero measurableSet_Ioo fun u hu ↦ ?_
    have hu' : κ * u / 2 ≤ 0 := by linarith [mul_nonpos_of_nonpos_of_nonneg hκ hu.1.le]
    simp [hu']
  · have hspace : ∀ u ∈ Ioo 0 (r : ℝ), ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y)‖ₑ ^ 2 =
        ENNReal.ofReal (2 * √(π * κ))⁻¹ * ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) := fun u hu ↦ by
      have hu₀ := hu.1
      have hsqrt : √(4 * π * (2 * (κ * u / 2))) = 2 * √(π * κ) * √u := by
        rw [show 4 * π * (2 * (κ * u / 2)) = 2 ^ 2 * (π * κ) * u by ring, sqrt_mul (by positivity),
          sqrt_mul (by positivity), sqrt_sq zero_le_two]
      rw [lintegral_enorm_heatKernel_sub_sq (by positivity), heatKernel_real_zero, hsqrt, mul_inv,
        ENNReal.ofReal_mul (by positivity), inv_sqrt_eq_rpow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hspace, lintegral_const_mul _ (by fun_prop),
      lintegral_ofReal_rpow_Ioo (by norm_num) r.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow, sqrt_div r.coe_nonneg]
    congr 1
    field_simp

/-- **The energy of a product of heat kernels.** For the kernel `p_t(x, y)` of `∂_t = (κ/2) ∂²_x`,
`∫_(0,r) ∫ (p_(r-s)(x, y) p_s(y, z))² dy ds = (1/2) √(π r / κ) p_r(x, z)²`. For `κ ≤ 0` both sides
are zero by convention. -/
theorem lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure (κ : ℝ) (r : ℝ≥0) (x z : ℝ) :
    ∫⁻ p, ‖heatKernel (κ * (r - p.1) / 2) (x - p.2) * heatKernel (κ * p.1 / 2) (p.2 - z)‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume : Measure ℝ) =
      ENNReal.ofReal (√(π * r / κ) / 2) * ‖heatKernel (κ * r / 2) (x - z)‖ₑ ^ 2 := by
  have hm : Measurable fun p : ℝ≥0 × ℝ ↦
      ‖heatKernel (κ * (r - p.1) / 2) (x - p.2) * heatKernel (κ * p.1 / 2) (p.2 - z)‖ₑ ^ 2 :=
    ((Measurable.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)).mul
      (Measurable.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop))).eNorm.pow_const 2
  -- integrate over space, at every time, and reverse the time
  have hrev := Probability.lintegral_sub_coe_timeMeasure r fun u ↦
    ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y) * heatKernel (κ * (r - u) / 2) (y - z)‖ₑ ^ 2
  simp only [sub_sub_cancel] at hrev
  rw [lintegral_prod _ hm.aemeasurable, hrev]
  rcases le_or_gt κ 0 with hκ | hκ
  · have hneg {u : ℝ} (hu : 0 ≤ u) : κ * u / 2 ≤ 0 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hκ hu]
    rw [heatKernel_real_of_nonpos (hneg r.coe_nonneg)]
    simpa using setLIntegral_eq_zero measurableSet_Ioo fun u hu ↦ by simp [hneg hu.1.le]
  have hspace : ∀ u ∈ Ioo 0 (r : ℝ),
      ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y) * heatKernel (κ * (r - u) / 2) (y - z)‖ₑ ^ 2 =
        ‖heatKernel (κ * r / 2) (x - z)‖ₑ ^ 2 * (ENNReal.ofReal (√(4 * π * κ / r))⁻¹ *
          ENNReal.ofReal (1 / √((u - 0) * (r - u)))) := fun u ⟨hu, hur⟩ ↦ by
    have hr : (0 : ℝ) < r := hu.trans hur
    have := sub_pos.2 hur
    have hsum : κ * u / 2 + κ * (r - u) / 2 = κ * r / 2 := by ring
    rw [lintegral_enorm_heatKernel_sub_mul_heatKernel_sub_sq (by positivity) (by positivity), hsum,
      heatKernel_real_zero,
      ← ENNReal.ofReal_mul (by positivity), one_div, ← mul_inv, ← sqrt_mul (by positivity)]
    congr 4
    field_simp
    rw [sub_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo hspace, lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (by finiteness), mul_comm]
  rcases eq_zero_or_pos r with rfl | hr
  · simp
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr'.le).1
        intervalIntegrable_one_div_sqrt_mul_sub_mul_sub) (.of_forall fun u ↦ by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr'.le,
    integral_one_div_sqrt_mul_sub_mul_sub hr', ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow, inv_pow,
    sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  norm_num

/-- **The energy of the kernel against a heat flow.** If the heat flow `u_r(x) = ∫ p_r(x, z) μ₀(dz)`
of a measure `μ₀` converges at the time `r` and the point `x`, then
`∫_(0,r) ∫ (p_(r-s)(x, y) u_s(y))² dy ds ≤ (1/2) √(π r / κ) u_r(x)²`, with equality for point masses
(`TauCeti.lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure`). -/
theorem lintegral_enorm_heatKernel_mul_gaussWeierstrass_sq_timeMeasure_le {r : ℝ≥0} {x : ℝ}
    (hμ : Integrable (fun z ↦ heatKernel (κ * r / 2) (x - z)) μ₀) :
    ∫⁻ p, ‖heatKernel (κ * (r - p.1) / 2) (x - p.2) * gaussWeierstrass μ₀ (κ * p.1 / 2) p.2‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume : Measure ℝ) ≤
      ENNReal.ofReal (√(π * r / κ) / 2) * ‖gaussWeierstrass μ₀ (κ * r / 2) x‖ₑ ^ 2 := by
  rcases le_or_gt (κ * r / 2) 0 with hR | hR
  · refine (lintegral_eq_zero_of_ae_eq_zero ?_).trans_le zero_le
    filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod volume r] with p hp
    have hr : (0 : ℝ) < r := NNReal.coe_pos.2 (hp.1.trans_le hp.2)
    have hκ : κ ≤ 0 := by by_contra! h; exact hR.not_gt (by positivity)
    have : κ * p.1 / 2 ≤ 0 := by linarith [mul_nonpos_of_nonpos_of_nonneg hκ p.1.coe_nonneg]
    simp [this]
  have : SigmaFinite μ₀ := by
    simp only [heatKernel_apply] at hμ
    exact Measure.sigmaFinite_of_integrable_exp ((integrable_const_mul_iff
      (isUnit_iff_ne_zero.2 (by positivity)) _).1 hμ)
  set k : ℝ → ℝ≥0∞ := fun z ↦ ‖heatKernel (κ * r / 2) (x - z)‖ₑ with hk
  have hk₀ (z : ℝ) : k z ≠ 0 := by simpa [hk] using (heatKernel_pos hR (x - z)).ne'
  have hk_top (z : ℝ) : k z ≠ ∞ := by finiteness
  have hkm : Measurable k :=
    (Measurable.heatKernel_sub measurable_const measurable_const measurable_id).eNorm
  have hkint : ∫⁻ z, k z ∂μ₀ = ‖gaussWeierstrass μ₀ (κ * r / 2) x‖ₑ := by
    rw [gaussWeierstrass_def, Real.eNorm_of_nonneg (integral_nonneg fun z ↦
      (heatKernel_pos hR _).le), ofReal_integral_eq_lintegral_ofReal hμ
      (.of_forall fun z ↦ (heatKernel_pos hR _).le)]
    exact lintegral_congr fun z ↦ Real.eNorm_of_nonneg (heatKernel_pos hR _).le
  set f : (ℝ≥0 × ℝ) → ℝ → ℝ≥0∞ := fun p z ↦
    ‖heatKernel (κ * (r - p.1) / 2) (x - p.2) * heatKernel (κ * p.1 / 2) (p.2 - z)‖ₑ
  have hfm : Measurable (Function.uncurry f) :=
    ((Measurable.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)).mul
      (Measurable.heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop))).eNorm
  -- the Cauchy–Schwarz inequality with the weight `k`
  have hCS (p : ℝ≥0 × ℝ) :
      ‖heatKernel (κ * (r - p.1) / 2) (x - p.2) * gaussWeierstrass μ₀ (κ * p.1 / 2) p.2‖ₑ ^ 2 ≤
        (∫⁻ z, k z ∂μ₀) * ∫⁻ z, (k z)⁻¹ * f p z ^ 2 ∂μ₀ := by
    rw [gaussWeierstrass_def, ← integral_const_mul]
    refine (pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2).trans
      (sq_lintegral_le hkm.aemeasurable
        (hkm.inv.mul (hfm.of_uncurry_left.pow_const 2)).aemeasurable (.of_forall fun z ↦ ?_))
    rw [← mul_assoc, ENNReal.mul_inv_cancel (hk₀ z) (hk_top z), one_mul]
  have hkinv (z : ℝ) : (k z)⁻¹ * (ENNReal.ofReal (√(π * r / κ) / 2) * k z ^ 2) =
      ENNReal.ofReal (√(π * r / κ) / 2) * k z := by
    rw [mul_left_comm, sq, ← mul_assoc (k z)⁻¹, ENNReal.inv_mul_cancel (hk₀ z) (hk_top z), one_mul]
  refine (lintegral_mono hCS).trans_eq ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
  simp only [lintegral_const_mul _ (hfm.of_uncurry_right.pow_const 2), f,
    lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure]
  rw [lintegral_congr hkinv, lintegral_const_mul _ hkm, hkint]
  ring

/-- If the second moments of an almost everywhere jointly measurable field are bounded at almost
every point of `(0, r] × ℝ`, then the integrand of the stochastic integral in the heat equation on
the line has finite mean energy. -/
theorem lintegral_fieldEnergy_duhamelField_heatKernel_ne_top [SFinite P]
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod volume)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ᵐ z ∂(Probability.timeMeasure r).prod volume, ∫⁻ ω, ‖Z z.1 z.2 ω‖ₑ ^ 2 ∂P ≤ M) (x : ℝ) :
    ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞ := by
  have hK : Measurable fun z : ℝ≥0 × ℝ ↦ heatKernel (κ * (r - z.1) / 2) (x - z.2) :=
    .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)
  refine ne_top_of_le_ne_top ?_ (lintegral_fieldEnergy_duhamelField_le (M := fun _ _ ↦ M) hZ
    hK.aemeasurable h)
  rw [lintegral_const_mul _ (hK.eNorm.pow_const 2), lintegral_enorm_heatKernel_sub_sq_timeMeasure]
  exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top

namespace IsLineWalshMildSolution

/-- **The mean of a solution.** If the integrand of the stochastic integral at `(r, x)` has finite
mean energy, then `E Z(r, x)` is the mean of the heat flow of the initial datum. For a deterministic
datum `μ₀` the right-hand side is `gaussWeierstrass μ₀ (κ r / 2) x`. The energy is finite if the
second moments of the solution are bounded at almost every point of `(0, r] × ℝ`, see
`TauCeti.lintegral_fieldEnergy_duhamelField_heatKernel_ne_top`; for bounds that depend on the point
see `TauCeti.lintegral_fieldEnergy_duhamelField_le`. -/
theorem integral_eq_integral_gaussWeierstrass (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hr : r ∈ Ioc 0 T)
    (hfin : ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞) :
    ∫ ω, Z r x ω ∂P = ∫ ω, gaussWeierstrass (Z₀ ω) (κ * r / 2) x ∂P := by
  simpa only [gaussWeierstrass_def] using
    hZ.toIsWalshMildSolution.integral_eq hW hr (mem_univ x) hfin

/-- **Point masses.** Let `κ > 0` and `T > 0`. The second moments of a solution whose initial datum
is the point mass at `x₀` are not uniformly bounded on `(0, T] × ℝ`: a uniform bound would force the
mean of the solution at the time `r` and the point `x₀` to be `(2πκr)^(-1/2)`, whose square exceeds
the bound for small `r`. -/
theorem not_hasSecondMomentBigO_one_of_dirac {x₀ : ℝ}
    (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T (fun _ ↦ .dirac x₀) Z) (hκ : 0 < κ)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hT : 0 < T) : ¬ HasSecondMomentBigO P T univ 1 Z := by
  intro hZT
  obtain ⟨C, hC⟩ := hasSecondMomentBigO_iff.1 hZT
  obtain ⟨M, hM, h⟩ : ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ s ∈ Ioc 0 T, ∀ y, ∫⁻ ω, ‖Z s y ω‖ₑ ^ 2 ∂P ≤ M :=
    ⟨C, ENNReal.coe_ne_top, fun s hs y ↦ by simpa using hC s hs y (mem_univ y)⟩
  have := hW.isProbabilityMeasure
  have key (r : ℝ≥0) (hr : r ∈ Ioc 0 T) : (2 * π * κ * r)⁻¹ ≤ M.toReal := by
    have hr₀ : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
    have hmean := hZ.integral_eq_integral_gaussWeierstrass hW hr
      (lintegral_fieldEnergy_duhamelField_heatKernel_ne_top
        hZ.isPredictableField.measurable.aemeasurable hM
        ((Probability.ae_mem_Ioc_timeMeasure_prod volume r).mono fun z hz ↦
          h _ (Ioc_subset_Ioc_right hr.2 hz) _) x₀)
    have hK : heatKernel (κ * r / 2) (0 : ℝ) ^ 2 = (2 * π * κ * r)⁻¹ := by
      rw [heatKernel_real_zero, inv_pow, sq_sqrt (by positivity)]
      ring
    simp only [gaussWeierstrass_dirac, sub_self, integral_const, probReal_univ, one_smul] at hmean
    rw [← hK, ← ENNReal.ofReal_le_iff_le_toReal hM, ← sq_abs, ← hmean, ← Real.norm_eq_abs,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine le_trans ?_ (h r hr x₀)
    simpa using enorm_integral_rpow_le_measure_univ_rpow_mul (μ := P) (Z r x₀) one_le_two
  -- the bound fails at a time `r ≤ (2πκ(M + 1))⁻¹`
  set m := M.toReal + 1
  have hm₀ : 0 < m := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  set r : ℝ≥0 := min T (2 * π * κ * m)⁻¹.toNNReal
  have hr₀ : 0 < r := lt_min hT (Real.toNNReal_pos.2 (by positivity))
  have hle : (r : ℝ) ≤ (2 * π * κ * m)⁻¹ :=
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hbound : m ≤ (2 * π * κ * r)⁻¹ := by
    rw [le_inv_comm₀ hm₀ (by have := NNReal.coe_pos.2 hr₀; positivity)]
    calc 2 * π * κ * (r : ℝ) ≤ 2 * π * κ * (2 * π * κ * m)⁻¹ := by gcongr
      _ = m⁻¹ := by field_simp
  linarith [key r ⟨hr₀, min_le_left _ _⟩]

end IsLineWalshMildSolution

/-! ### Solutions of the heat equation without noise -/

/-- **Zero coupling.** For `β = 0` and a deterministic initial measure of Gaussian growth, for
instance a point mass, the heat flow of the initial measure is a mild solution. -/
theorem isLineWalshMildSolution_gaussWeierstrass (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (hμ : ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) μ₀) (κ : ℝ) (T : ℝ≥0) :
    IsLineWalshMildSolution κ 0 ℱ t₀ W P T (fun _ ↦ μ₀)
      fun r x _ ↦ gaussWeierstrass μ₀ (κ * r / 2) x := by
  have hpred : IsPredictableField ℱ fun (r : ℝ≥0) x (_ : Ω) ↦ gaussWeierstrass μ₀ (κ * r / 2) x :=
    .of_measurable (f := fun r x ↦ gaussWeierstrass μ₀ (κ * r / 2) x)
      ((measurable_gaussWeierstrass μ₀).comp
        (by fun_prop : Measurable fun z : ℝ≥0 × ℝ ↦ (κ * z.1 / 2, z.2)))
  refine ⟨(isWalshMildSolution_zero_coupling_iff hW fun x _ ↦
    .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)).2 ⟨hpred, measurable_const,
      fun r _ x _ ↦ ⟨.of_forall fun _ ↦ integrable_heatKernel_sub_of_forall_real hμ _ x,
        .of_forall fun ω ↦ ?_, .of_forall fun _ ↦ gaussWeierstrass_def _ _ _⟩⟩,
      .of_forall fun _ ↦ hμ⟩
  rw [Measure.fieldEnergy_def]
  refine ((lintegral_mono fun z ↦ ?_).trans
    (lintegral_enorm_heatKernel_mul_gaussWeierstrass_sq_timeMeasure_le (κ := κ)
      (integrable_heatKernel_sub_of_forall_real hμ _ x))).trans_lt (by finiteness)
  rcases lt_or_ge z.1 r with h | h <;> simp [h]

/-- For `κ > 0`, `β = 0` and the initial datum `C dy` with `C ≥ 0`, the constant `C` is a mild
solution. -/
theorem isLineWalshMildSolution_const (hκ : 0 < κ) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (C T : ℝ≥0) :
    IsLineWalshMildSolution κ 0 ℱ t₀ W P T (fun _ ↦ C • volume) fun _ _ _ ↦ C :=
  have := hW.isProbabilityMeasure
  (isLineWalshMildSolution_gaussWeierstrass hW (fun _ hc ↦
    (integrable_exp_neg_mul_sq hc).smul_measure_nnreal) κ T).congr (.of_measurable measurable_const)
    fun r hr x ↦ .of_forall fun _ ↦ by
      have hr₀ : 0 < κ * r / 2 := by have := NNReal.coe_pos.2 hr.1; positivity
      simp [hr₀]

end TauCeti
