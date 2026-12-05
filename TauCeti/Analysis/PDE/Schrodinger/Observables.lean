/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Homogeneous
public import TauCeti.Analysis.Fourier.LpSpace.Modulation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The momentum and the variance of an `L²` function

For a function `f ∈ L²(E; F)` on a finite-dimensional real inner product space `E`, with values in
a complex Hilbert space `F`, this file defines two quadratic quantities of the Schrödinger
equation `i∂ₜu + Δu = g(u)`:

* the **momentum** `P(f) = Im ∫ ⟪f, ∇f⟫ = ∫ 2π ‖𝓕 f(ξ)‖² ξ dξ ∈ E`, computed on the Fourier side
  (`MeasureTheory.Lp.momentum`), with Mathlib's normalization
  `𝓕 f(ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, in which `∂ₘ` has symbol `2πi⟪ξ, m⟫`;
* the **variance** `V(f) = ∫ ‖x‖² ‖f(x)‖² dx ∈ [0, ∞]`, computed in physical space
  (`MeasureTheory.Lp.variance`).

Like the mass `‖f‖²` and the energy, whose kinetic part is `‖∇f‖² = |f|²_{\dot H^1}`
(`MeasureTheory.Lp.eHomogeneousSobolevNorm`), the momentum is conserved by the nonlinear
Schrödinger flow, and it transforms with the mass under Galilean boosts; the variance is the
quantity of the virial identity behind Glassey's blow-up theorem and of the pseudo-conformal
conservation law. The weighted space `Σ = {f ∈ H¹ : |x| f ∈ L²}` is the set of `f ∈ H¹` of finite
variance.

## Main declarations

* `MeasureTheory.Lp.momentum f`: the momentum `∫ 2π ‖𝓕 f(ξ)‖² ξ dξ`. It is the Bochner integral,
  so it is `0` when the integrand is not integrable, but every `f ∈ H¹` has an integrable
  integrand (`MeasureTheory.Lp.integrable_two_mul_pi_mul_norm_fourier_sq_smul`).
* `MeasureTheory.Lp.eNorm_momentum_le`: `‖P(f)‖ ≤ ‖f‖₂ |f|_{\dot H^1}`, for every `f ∈ L²`.
* `MeasureTheory.Lp.eNorm_momentum_sub_le`:
  `‖P(f) - P(g)‖ ≤ (‖f‖₂ + ‖g‖₂) |f - g|_{\dot H^1}`, for all `f, g ∈ L²`; so the momentum is
  continuous for the `H¹` distance (`MeasureTheory.Lp.tendsto_momentum`).
* `MeasureTheory.Lp.inner_momentum_eq_im_inner`: for `f ∈ H¹` whose distributional derivative
  `∂ₘ f` is the `L²` function `d`, `⟪P(f), m⟫ = Im ⟪f, d⟫_{L²}`: the Fourier expression of the
  momentum agrees with `Im ∫ ⟪f, ∂ₘ f⟫` by Plancherel.
* `MeasureTheory.Lp.momentum_eq_sum_im_inner_smul`: in an orthonormal basis `(bᵢ)` of `E`,
  `P(f) = ∑ᵢ Im ⟪f, ∂_{bᵢ} f⟫_{L²} bᵢ`.
* `MeasureTheory.Lp.momentum_eq_add_smul_of_fourier_eq_translateLp`: translating `𝓕 f` by `v`
  adds `2π ‖f‖₂² v` to the momentum of `f ∈ H¹`, and
  `MeasureTheory.Lp.momentum_eq_add_smul_of_ae_eq_fourierChar_smul`: so does modulating `f` by
  the frequency `v`, `g(x) = e^{2πi⟪v, x⟫} f(x)`.
* `MeasureTheory.Lp.variance f`: the variance `∫ ‖x‖² ‖f(x)‖² dx`, with
  `MeasureTheory.Lp.variance_eq_eLpNorm_sq`: `V(f) = ‖ ‖x‖ f ‖₂²`, and
  `MeasureTheory.Lp.variance_ne_top_iff_memLp`: `V(f) < ∞` exactly when `‖x‖ f ∈ L²`.
* `MeasureTheory.Lp.eHomogeneousSobolevNorm_fourierInv_one_sq`:
  `|𝓕⁻ f|²_{\dot H^1} = (2π)² V(f)`, so `V(f) < ∞` exactly when `𝓕⁻ f ∈ H¹`
  (`MeasureTheory.Lp.variance_ne_top_iff_memSobolev_fourierInv`).

## References

* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics 10, AMS,
  2003: (3.1.5), p. 56 (the momentum `Im ∫ ū∇u` and its conservation law) and Proposition 6.5.1,
  p. 179 (the variance `∫ |x|²|u|²` and the virial identity).
-/

public section

noncomputable section

namespace MeasureTheory.Lp

open Real TemperedDistribution Filter Topology
open scoped ENNReal FourierTransform LineDeriv SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-! ### The momentum -/

section Momentum

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The **momentum** `P(f) = ∫ 2π ‖𝓕 f(ξ)‖² ξ dξ` of `f ∈ L²(E; F)`. For `f ∈ H¹` it is
`Im ∫ ⟪f, ∇f⟫`, the expectation of the momentum operator `-i∇`
(`MeasureTheory.Lp.inner_momentum_eq_im_inner`). It is a Bochner integral, hence `0` when the
integrand is not integrable; it is integrable for every `f ∈ H¹`. -/
def momentum (f : Lp F 2 (volume : Measure E)) : E :=
  ∫ ξ, (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ

/-- The defining formula `P(f) = ∫ 2π ‖𝓕 f(ξ)‖² ξ dξ`. -/
theorem momentum_def (f : Lp F 2 (volume : Measure E)) :
    momentum f = ∫ ξ, (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ :=
  (rfl)

omit [CompleteSpace F] in
/-- The pointwise estimate behind the continuity of the momentum: with `a = 𝓕 f(ξ)` and
`b = 𝓕 g(ξ)`, `‖2π‖a‖² ξ - 2π‖b‖² ξ‖ ≤ (‖a‖ + ‖b‖) ‖2π‖ξ‖ (a - b)‖`, integrated with the
Cauchy–Schwarz inequality. -/
private theorem lintegral_eNorm_smul_sub_smul_le {a b c : E → F} (ha : AEStronglyMeasurable a)
    (hb : AEStronglyMeasurable b) (hc : AEStronglyMeasurable c) (hcab : c =ᵐ[volume] a - b) :
    ∫⁻ ξ, ‖(2 * π * ‖a ξ‖ ^ 2) • ξ - (2 * π * ‖b ξ‖ ^ 2) • ξ‖ₑ ≤
      (eLpNorm a 2 volume + eLpNorm b 2 volume) *
        eLpNorm (fun ξ ↦ (2 * π * ‖ξ‖) • c ξ) 2 volume := by
  have hS : AEStronglyMeasurable (fun ξ ↦ ‖a ξ‖ + ‖b ξ‖) := ha.norm.add hb.norm
  have hD : AEStronglyMeasurable (fun ξ : E ↦ (2 * π * ‖ξ‖) • c ξ) :=
    (by fun_prop : Continuous fun ξ : E ↦ 2 * π * ‖ξ‖).aestronglyMeasurable.smul hc
  calc ∫⁻ ξ, ‖(2 * π * ‖a ξ‖ ^ 2) • ξ - (2 * π * ‖b ξ‖ ^ 2) • ξ‖ₑ
      ≤ ∫⁻ ξ, ‖(fun ξ ↦ ‖a ξ‖ + ‖b ξ‖) ξ • (fun ξ : E ↦ (2 * π * ‖ξ‖) • c ξ) ξ‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hcab] with ξ hξ
        simp only [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hab : |‖a ξ‖ ^ 2 - ‖b ξ‖ ^ 2| ≤ (‖a ξ‖ + ‖b ξ‖) * ‖a ξ - b ξ‖ := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
        calc ‖(2 * π * ‖a ξ‖ ^ 2) • ξ - (2 * π * ‖b ξ‖ ^ 2) • ξ‖
            = 2 * π * |‖a ξ‖ ^ 2 - ‖b ξ‖ ^ 2| * ‖ξ‖ := by
              rw [← sub_smul, ← mul_sub, norm_smul, norm_mul, Real.norm_of_nonneg two_pi_pos.le,
                Real.norm_eq_abs]
          _ ≤ 2 * π * ((‖a ξ‖ + ‖b ξ‖) * ‖a ξ - b ξ‖) * ‖ξ‖ := by gcongr
          _ = ‖(‖a ξ‖ + ‖b ξ‖) • (2 * π * ‖ξ‖) • c ξ‖ := by
              rw [hξ, Pi.sub_apply, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                Real.norm_of_nonneg (by positivity)]
              ring
    _ = eLpNorm ((fun ξ ↦ ‖a ξ‖ + ‖b ξ‖) • fun ξ : E ↦ (2 * π * ‖ξ‖) • c ξ) 1 volume :=
        (eLpNorm_one_eq_lintegral_eNorm (hS.smul hD)).symm
    _ ≤ eLpNorm (fun ξ ↦ ‖a ξ‖ + ‖b ξ‖) 2 volume *
          eLpNorm (fun ξ : E ↦ (2 * π * ‖ξ‖) • c ξ) 2 volume :=
        eLpNorm_smul_le_mul_eLpNorm hS hD
    _ ≤ _ := by
        gcongr
        refine (eLpNorm_add_le one_le_two).trans_eq ?_
        rw [eLpNorm_norm a ha, eLpNorm_norm b hb]

/-- The integrand of the momentum is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_two_mul_pi_mul_norm_fourier_sq_smul
    (f : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable
      (fun ξ : E ↦ (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ) :=
  (((Lp.aestronglyMeasurable _).norm.pow 2).const_mul (2 * π)).smul aestronglyMeasurable_id

/-- For `f ∈ H¹` the integrand `ξ ↦ 2π ‖𝓕 f(ξ)‖² ξ` of the momentum is integrable. -/
theorem integrable_two_mul_pi_mul_norm_fourier_sq_smul {f : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) :
    Integrable (fun ξ : E ↦ (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ) := by
  refine ⟨aestronglyMeasurable_two_mul_pi_mul_norm_fourier_sq_smul f,
    hasFiniteIntegral_iff_eNorm.2 ?_⟩
  have h := lintegral_eNorm_smul_sub_smul_le (b := 0) (Lp.aestronglyMeasurable (𝓕 f))
    aestronglyMeasurable_const (Lp.aestronglyMeasurable (𝓕 f)) (by simp)
  refine lt_of_le_of_lt (by simpa using h) (ENNReal.mul_lt_top (Lp.eLpNorm_lt_top _) ?_)
  rw [← eHomogeneousSobolevNorm_one]
  exact hf.lt_top

/-- The momentum is quadratic: `P(c f) = ‖c‖² P(f)`. -/
@[simp]
theorem momentum_smul (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    momentum (c • f) = ‖c‖ ^ 2 • momentum f := by
  rw [momentum_def, momentum_def, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 f : Lp F 2 (volume : Measure E))] with ξ hξ
  rw [FourierTransform.fourier_smul, hξ, Pi.smul_apply, norm_smul, smul_smul]
  congr 1
  ring

/-- The zero function has zero momentum. -/
@[simp]
theorem momentum_zero : momentum (0 : Lp F 2 (volume : Measure E)) = 0 := by
  simpa using momentum_smul (0 : ℂ) (0 : Lp F 2 (volume : Measure E))

/-- `P(-f) = P(f)`. -/
@[simp]
theorem momentum_neg (f : Lp F 2 (volume : Measure E)) : momentum (-f) = momentum f := by
  simpa using momentum_smul (-1 : ℂ) f

/-- **Translating the Fourier transform shifts the momentum by the mass.** If the Fourier
transform of `g` is that of `f` translated by `v`, `𝓕 g(ξ) = 𝓕 f(ξ - v)`, then
`P(g) = P(f) + 2π ‖f‖₂² v`, for `f ∈ H¹`. The modulation `g(x) = e^{2πi⟪v, x⟫} f(x)` is the case
`MeasureTheory.Lp.momentum_eq_add_smul_of_ae_eq_fourierChar_smul`. -/
theorem momentum_eq_add_smul_of_fourier_eq_translateLp {f g : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) {v : E}
    (hfg : (𝓕 g : Lp F 2 (volume : Measure E)) = volume.translateLp 2 (-v) (𝓕 f)) :
    momentum g = momentum f + (2 * π * ‖f‖ ^ 2) • v := by
  have hg : momentum g =
      ∫ ξ, (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) (ξ - v)‖ ^ 2) • ξ := by
    rw [momentum_def, hfg]
    refine integral_congr_ae ?_
    filter_upwards [Measure.coeFn_translateLp (-v) (𝓕 f : Lp F 2 (volume : Measure E))]
      with ξ hξ
    rw [hξ, Function.comp_apply, ← sub_eq_add_neg]
  have hmass : ∫ ξ, 2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 = 2 * π * ‖f‖ ^ 2 := by
    rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq]
  rw [hg, ← integral_add_right_eq_self _ v, ← hmass, ← integral_smul_const, momentum_def,
    ← integral_add (integrable_two_mul_pi_mul_norm_fourier_sq_smul hf)
      (((Lp.integrable_sq_norm _).const_mul (2 * π)).smul_const v)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp [smul_add]

/-- **Modulation shifts the momentum by the mass.** The modulation `g(x) = e^{2πi⟪v, x⟫} f(x)` of
`f ∈ H¹` by the frequency `v` has momentum `P(g) = P(f) + 2π ‖f‖₂² v`. -/
theorem momentum_eq_add_smul_of_ae_eq_fourierChar_smul {f g : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) {v : E}
    (hg : g =ᵐ[volume] fun x ↦ (𝐞 (inner ℝ v x) : ℂ) • f x) :
    momentum g = momentum f + (2 * π * ‖f‖ ^ 2) • v :=
  momentum_eq_add_smul_of_fourier_eq_translateLp hf
    (fourier_eq_translateLp_of_ae_eq_fourierChar_smul hg)

/-- **The momentum is continuous for the `H¹` distance.** For all `f, g ∈ L²`,
`‖P(f) - P(g)‖ ≤ (‖f‖₂ + ‖g‖₂) |f - g|_{\dot H^1}`. -/
theorem eNorm_momentum_sub_le (f g : Lp F 2 (volume : Measure E)) :
    ‖momentum f - momentum g‖ₑ ≤ (‖f‖ₑ + ‖g‖ₑ) * eHomogeneousSobolevNorm (f - g) 1 := by
  have hle : ∫⁻ ξ, ‖(2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ -
      (2 * π * ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ‖ₑ ≤
        (‖f‖ₑ + ‖g‖ₑ) * eHomogeneousSobolevNorm (f - g) 1 := by
    have h := lintegral_eNorm_smul_sub_smul_le (Lp.aestronglyMeasurable (𝓕 f))
      (Lp.aestronglyMeasurable (𝓕 g)) (Lp.aestronglyMeasurable (𝓕 (f - g)))
      (by rw [FourierTransform.fourier_sub]; exact Lp.coeFn_sub _ _)
    -- Plancherel: `‖𝓕 h‖₂ = |h|_{\dot H^0} = ‖h‖₂`.
    have hP (h : Lp F 2 (volume : Measure E)) :
        eLpNorm (𝓕 h : Lp F 2 (volume : Measure E)) 2 volume = ‖h‖ₑ := by
      simpa only [eHomogeneousSobolevNorm_def, Real.rpow_zero, one_smul] using
        eHomogeneousSobolevNorm_zero h
    rwa [hP, hP, ← eHomogeneousSobolevNorm_one] at h
  -- If the bound is finite, the two integrands differ by an integrable function, so they are
  -- both integrable or both not; in the second case both momenta are `0`.
  rcases eq_or_ne ((‖f‖ₑ + ‖g‖ₑ) * eHomogeneousSobolevNorm (f - g) 1) ∞ with htop | htop
  · simp [htop]
  have hint : Integrable fun ξ : E ↦
      (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ -
        (2 * π * ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ :=
    ⟨(aestronglyMeasurable_two_mul_pi_mul_norm_fourier_sq_smul f).sub
      (aestronglyMeasurable_two_mul_pi_mul_norm_fourier_sq_smul g),
      hasFiniteIntegral_iff_eNorm.2 (hle.trans_lt htop.lt_top)⟩
  by_cases hf : Integrable fun ξ : E ↦
      (2 * π * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ
  · have hg := (hf.sub hint).congr (.of_forall fun ξ ↦ sub_sub_cancel _ _)
    rw [momentum_def, momentum_def, ← integral_sub hf hg]
    exact (eNorm_integral_le_lintegral_eNorm _).trans hle
  · have hg : ¬ Integrable fun ξ : E ↦
        (2 * π * ‖(𝓕 g : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) • ξ := fun hg ↦
      hf ((hg.add hint).congr (.of_forall fun ξ ↦ add_sub_cancel _ _))
    simp [momentum_def, integral_undef hf, integral_undef hg]

/-- **The momentum is bounded by the mass and the kinetic energy**:
`‖P(f)‖ ≤ ‖f‖₂ |f|_{\dot H^1} = ‖f‖₂ ‖∇f‖₂`, for every `f ∈ L²`. -/
theorem eNorm_momentum_le (f : Lp F 2 (volume : Measure E)) :
    ‖momentum f‖ₑ ≤ ‖f‖ₑ * eHomogeneousSobolevNorm f 1 := by
  simpa using eNorm_momentum_sub_le f 0

/-- **The momentum is bounded by the mass and the kinetic energy**: for `f ∈ H¹`,
`‖P(f)‖ ≤ ‖f‖₂ ‖∇f‖₂`. -/
theorem norm_momentum_le {f : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) :
    ‖momentum f‖ ≤ ‖f‖ * (eHomogeneousSobolevNorm f 1).toReal := by
  have h := eNorm_momentum_le f
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hf,
    ← ENNReal.ofReal_mul (norm_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **Continuity of the momentum in `H¹`.** If `uᵢ → f` in `L²` and `|uᵢ - f|_{\dot H^1} → 0`,
then `P(uᵢ) → P(f)`. -/
theorem tendsto_momentum {ι : Type*} {l : Filter ι} {u : ι → Lp F 2 (volume : Measure E)}
    {f : Lp F 2 (volume : Measure E)} (hu : Tendsto u l (𝓝 f))
    (hu' : Tendsto (fun i ↦ eHomogeneousSobolevNorm (u i - f) 1) l (𝓝 0)) :
    Tendsto (fun i ↦ momentum (u i)) l (𝓝 (momentum f)) := by
  have hb : Tendsto (fun i ↦ (‖u i‖ₑ + ‖f‖ₑ) * eHomogeneousSobolevNorm (u i - f) 1) l (𝓝 0) := by
    have h := ENNReal.Tendsto.mul (((continuous_eNorm.tendsto f).comp hu).add
      (tendsto_const_nhds (x := ‖f‖ₑ)))
      (Or.inr ENNReal.zero_ne_top) hu' (Or.inr (by simp))
    simpa using h
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ by simp)
    fun i ↦ ?_
  rw [eDist_eq_eNorm_sub]
  exact eNorm_momentum_sub_le _ _

/-- **The momentum in physical space.** For `f ∈ H¹` whose distributional derivative `∂ₘ f` in the
direction `m` is the `L²` function `d`, the component of the momentum along `m` is
`⟪P(f), m⟫ = Im ⟪f, d⟫_{L²} = Im ∫ ⟪f(x), ∂ₘ f(x)⟫ dx`. This is Plancherel's theorem, with the
symbol `2πi⟪ξ, m⟫` of `∂ₘ`. -/
theorem inner_momentum_eq_im_inner {f : Lp F 2 (volume : Measure E)}
    (hf : eHomogeneousSobolevNorm f 1 ≠ ∞) {m : E} {d : Lp F 2 (volume : Measure E)}
    (hd : ∂_{m} (f : 𝓢'(E, F)) = d) :
    inner ℝ (momentum f) m = (inner ℂ f d).im := by
  have hd' := Lp.fourier_ae_eq_of_lineDerivOp_eq (Lp.fourier_toTemperedDistribution_eq f) hd
  rw [momentum_def, real_inner_comm, ← integral_inner
    (integrable_two_mul_pi_mul_norm_fourier_sq_smul hf), ← Lp.inner_fourier_eq f d,
    L2.inner_def, ← RCLike.im_to_complex, ← integral_im (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hd'] with ξ hξ
  rw [hξ, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, real_inner_comm,
    RCLike.im_to_complex, RCLike.ofReal_eq_complex_ofReal]
  -- The integrand is `Im (2πi ⟪ξ, m⟫ r²)` with `r = ‖𝓕 f ξ‖`, whose factor `2π ⟪ξ, m⟫ r²` is real.
  generalize ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ = r
  rw [show 2 * π * Complex.I * (inner ℝ ξ m : ℂ) * (r : ℂ) ^ 2 =
      ((2 * π * inner ℝ ξ m * r ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_I_im, Complex.ofReal_re]
  ring

/-- **The momentum in physical space, in coordinates.** If `(bᵢ)` is an orthonormal basis of `E`
and the distributional derivatives `∂_{bᵢ} f` of `f ∈ L²` are the `L²` functions `dᵢ`, then
`P(f) = ∑ᵢ Im ⟪f, dᵢ⟫_{L²} bᵢ`, that is `P(f) = Im ∫ ⟪f, ∇f⟫`. -/
theorem momentum_eq_sum_im_inner_smul {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : Lp F 2 (volume : Measure E)) {d : ι → Lp F 2 (volume : Measure E)}
    (hd : ∀ i, ∂_{b i} (f : 𝓢'(E, F)) = d i) :
    momentum f = ∑ i, (inner ℂ f (d i)).im • b i := by
  have hf : eHomogeneousSobolevNorm f 1 ≠ ∞ := by
    have h := eHomogeneousSobolevNorm_one_sq b f hd
    have h' : ∑ i, ‖d i‖ₑ ^ 2 ≠ ∞ := by simp
    rw [← h] at h'
    exact (ENNReal.pow_ne_top_iff.1 h').resolve_right two_ne_zero
  conv_lhs => rw [← b.sum_repr' (momentum f)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_momentum_eq_im_inner hf (hd i)]

end Momentum

/-! ### The variance -/

section Variance

/-- The **variance** `V(f) = ∫ ‖x‖² ‖f(x)‖² dx ∈ [0, ∞]` of `f ∈ L²(E; F)`, the squared `L²` norm of
`‖x‖ f` (`MeasureTheory.Lp.variance_eq_eLpNorm_sq`). It is finite exactly when `‖x‖ f ∈ L²`
(`MeasureTheory.Lp.variance_ne_top_iff_memLp`), equivalently when `𝓕⁻ f ∈ H¹`
(`MeasureTheory.Lp.variance_ne_top_iff_memSobolev_fourierInv`). -/
def variance (f : Lp F 2 (volume : Measure E)) : ℝ≥0∞ :=
  ∫⁻ x, ‖x‖ₑ ^ 2 * ‖f x‖ₑ ^ 2

/-- The defining formula `V(f) = ∫ ‖x‖² ‖f(x)‖² dx`. -/
theorem variance_def (f : Lp F 2 (volume : Measure E)) :
    variance f = ∫⁻ x, ‖x‖ₑ ^ 2 * ‖f x‖ₑ ^ 2 :=
  (rfl)

/-- The variance is the squared `L²` norm of `‖x‖ f`: `V(f) = ‖ ‖x‖ f ‖₂²`. -/
theorem variance_eq_eLpNorm_sq [NormedSpace ℝ F] (f : Lp F 2 (volume : Measure E)) :
    variance f = eLpNorm (fun x ↦ ‖x‖ • f x) 2 volume ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x : E ↦ ‖x‖ • f x) volume :=
    continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hmeas
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  rw [variance_def, h]
  refine lintegral_congr fun x ↦ ?_
  rw [eNorm_smul, eNorm_norm, mul_pow]

/-- The variance is finite exactly when `‖x‖ f ∈ L²`. -/
theorem variance_ne_top_iff_memLp [NormedSpace ℝ F] (f : Lp F 2 (volume : Measure E)) :
    variance f ≠ ∞ ↔ MemLp (fun x ↦ ‖x‖ • f x) 2 volume := by
  rw [variance_eq_eLpNorm_sq, ENNReal.pow_ne_top_iff, or_iff_left two_ne_zero, memLp_iff,
    lt_top_iff_ne_top]

/-- The variance is quadratic: `V(c f) = ‖c‖² V(f)`. -/
@[simp]
theorem variance_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (c : 𝕜)
    (f : Lp F 2 (volume : Measure E)) :
    variance (c • f) = ‖c‖ₑ ^ 2 * variance f := by
  rw [variance_def, variance_def, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, eNorm_smul]
  ring

/-- The zero function has zero variance. -/
@[simp]
theorem variance_zero : variance (0 : Lp F 2 (volume : Measure E)) = 0 := by
  rw [variance_def, ← lintegral_zero]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with x hx
  rw [hx]
  simp

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The variance on the Fourier side.** The variance of `f` is the kinetic energy of its inverse
Fourier transform, up to the factor `(2π)²` of Mathlib's normalization:
`|𝓕⁻ f|²_{\dot H^1} = (2π)² V(f)`. -/
theorem eHomogeneousSobolevNorm_fourierInv_one_sq (f : Lp F 2 (volume : Measure E)) :
    eHomogeneousSobolevNorm (𝓕⁻ f : Lp F 2 (volume : Measure E)) 1 ^ 2 =
      ENNReal.ofReal (2 * π) ^ 2 * variance f := by
  rw [eHomogeneousSobolevNorm_sq zero_le_one, FourierTransform.fourier_fourierInv_eq,
    variance_def, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_congr fun ξ ↦ ?_
  rw [mul_one, ENNReal.rpow_two, ENNReal.ofReal_mul (by positivity), ofReal_norm, mul_pow,
    mul_assoc]

/-- The variance is finite exactly when the inverse Fourier transform lies in `H¹`. -/
theorem variance_ne_top_iff_memSobolev_fourierInv (f : Lp F 2 (volume : Measure E)) :
    variance f ≠ ∞ ↔ MemSobolev 1 2 ((𝓕⁻ f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
  have h := eHomogeneousSobolevNorm_fourierInv_one_sq f
  have hc : ENNReal.ofReal (2 * π) ^ 2 ≠ 0 := by simp [pi_pos]
  rw [← eHomogeneousSobolevNorm_ne_top_iff_memSobolev zero_le_one]
  refine ⟨fun hv ↦ ?_, fun hH hv ↦
    h ▸ ENNReal.pow_ne_top hH <| ENNReal.mul_eq_top.2 (.inl ⟨hc, hv⟩)⟩
  have hH : eHomogeneousSobolevNorm (𝓕⁻ f : Lp F 2 (volume : Measure E)) 1 ^ 2 ≠ ∞ :=
    h ▸ ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hv
  exact (ENNReal.pow_ne_top_iff.1 hH).resolve_right two_ne_zero

end Variance

end MeasureTheory.Lp
