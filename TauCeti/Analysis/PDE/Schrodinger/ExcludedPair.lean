/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Kernel.Pairing

/-!
# The Schrödinger Strichartz estimate fails at `(2, ∞)` in dimension two

In dimension `n`, a pair `(q, r)` is admissible for the Schrödinger equation when `2 ≤ q, r ≤ ∞`
and `2 / q + n / r = n / 2`, and the Strichartz estimates `‖S(t) f‖_{L^q_t L^r_x} ≤ C ‖f‖₂` for the
propagator `S(t) = exp(itΔ)` hold at every admissible pair except one: in dimension two the pair
`(2, ∞)` satisfies the scaling relation but is excluded. This file proves, following
Montgomery-Smith, that the estimate genuinely fails there: on a two-dimensional space `E` there is
no constant `C` with

`‖∫ S(-s) F(s) ds‖₂ ≤ C ‖F‖_{L²_t L¹_x}`

for all forcing terms `F : ℝ → L²(E)`
(`TauCeti.not_exists_enorm_integral_schrodingerPropagator_neg_le_of_finrank_eq_two`). This is the
dual form of the estimate. The estimate `‖S(t) f‖_{L²_t L^∞_x} ≤ C ‖f‖₂` itself fails as well,
already in the weak form tested against `G ∈ L²_t L¹_x` in which the Strichartz estimates of
`TauCeti.Analysis.PDE.Schrodinger.Strichartz` are stated
(`TauCeti.not_exists_enorm_integral_inner_schrodingerPropagator_le_of_finrank_eq_two`). In every
other dimension `(2, ∞)` violates the scaling relation, which already rules the estimate out;
dimension two is the one case that scaling leaves open.

## The argument

The forcing is a unit Gaussian mass `g_a(x) = exp(-π ‖x - a‖²)`, with `‖g_a‖₁ = 1`, whose centre
`a` performs a random walk: during `[0, N)` it sits at `x(s) = y₀ + ⋯ + y_{⌊s⌋ - 1}`, where the
steps `yⱼ` are independent standard Gaussian vectors of `E`. Then `‖F‖_{L²_t L¹_x} = √N` for every
choice of the steps, while the mean of `‖∫ S(-s) F(s) ds‖₂²` over the steps grows like `N log N`.
So for large `N` some walk violates any proposed bound. The randomness is what produces the
logarithm: averaged over the walk, the oscillating kernel
`(4πi(t - s))⁻¹ exp(i ‖x‖² / (4 (t - s)))` of `S(t - s)` acquires a real part of size
`|t - s|⁻¹`, which is not integrable over `[0, N)²` uniformly in `N`.

* On the Fourier side, `⟪S(τ) g_a, g_b⟫ = ∫ exp(-π (2 - 4πiτ) ‖ξ‖² + 2πi ⟪a - b, ξ⟫) dξ`, since
  `𝓕 g_a (ξ) = exp(-2πi⟪a, ξ⟫) exp(-π ‖ξ‖²)` and `S(τ)` multiplies by `exp(-4π²iτ ‖ξ‖²)`.
* The norm `‖∫ S(-s) F(s) ds‖₂²` is the double integral of these pairings over
  `(s, t) ∈ [0, N)²`, with `τ = t - s` and `a - b = x(s) - x(t)`.
* The displacement `x(s) - x(t)` is a sum of `σ` independent steps, `σ` within one of `|t - s|`.
  The characteristic function of the standard Gaussian, `exp(-‖ζ‖² / 2)`, turns the mean of
  `exp(2πi ⟪x(s) - x(t), ξ⟫)` into `exp(-2π² σ ‖ξ‖²)`, so in dimension two the mean pairing is
  the Gaussian integral `(2 + 2πσ - 4πiτ)⁻¹`. Its real part is at least
  `(40π² (|t - s| + 2))⁻¹`.
* Integrating `(|t - s| + 2)⁻¹` over `[0, N)²` gives at least `(N / 2) log (N / 4 + 1)`.

Montgomery-Smith's proof uses a Brownian path; the Gaussian random walk replaces it, and the
Gaussian data make every mean an explicit Gaussian integral.

## References

* S. J. Montgomery-Smith, *Time decay for the bounded mean oscillation of solutions of the
  Schrödinger and wave equations*, Duke Math. J. **91** (1998), 393–408.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. **120** (1998), 955–980.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap
open MeasureTheory Complex Module ProbabilityTheory
open Real hiding exp

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Translated Gaussians -/

private theorem pi_re_pos : 0 < (π : ℂ).re := by simpa using pi_pos

/-- The Gaussian `exp(-π ‖x - a‖²)` centred at `a`. -/
private def gaussianAt (a x : E) : ℂ :=
  cexp (-π * ‖x - a‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianAt_eq (a : E) :
    gaussianAt a = fun x ↦ (SchwartzMap.gaussian pi_re_pos : 𝓢(E, ℂ)) (x - a) := by
  ext x
  simp [gaussianAt]

private theorem integrable_gaussianAt (a : E) : Integrable (gaussianAt a) := by
  rw [gaussianAt_eq]
  exact (SchwartzMap.integrable (μ := volume) _).comp_sub_right a

private theorem memLp_gaussianAt (a : E) : MemLp (gaussianAt a) 2 := by
  rw [gaussianAt_eq]
  exact (SchwartzMap.memLp _ 2 (μ := volume)).comp_measurePreserving
    (measurePreserving_sub_right volume a)

/-- The Fourier transform of `exp(-π ‖x - a‖²)` is `exp(-2πi⟪a, ξ⟫) exp(-π ‖ξ‖²)`. -/
private theorem fourier_gaussianAt (a ξ : E) :
    𝓕 (gaussianAt a) ξ = cexp (-(2 * π * I * ⟪a, ξ⟫)) * cexp (-π * ‖ξ‖ ^ 2) := by
  have h0 := fourier_gaussian_innerProductSpace pi_re_pos ξ
  rw [div_self (ofReal_ne_zero.2 pi_ne_zero), one_cpow, one_mul] at h0
  have ha : gaussianAt a = (fun x : E ↦ cexp (-π * ‖x‖ ^ 2)) ∘ fun x ↦ x + -a := by
    ext x
    simp [gaussianAt, sub_eq_add_neg]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E)
    (fun x : E ↦ cexp (-π * ‖x‖ ^ 2)) (-a)) ξ
  rw [ha]
  refine h.trans ?_
  rw [show VectorFourier.fourierIntegral 𝐞 volume (innerₗ E)
      (fun x : E ↦ cexp (-π * ‖x‖ ^ 2)) ξ = _ from h0, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul]
  congr 1
  · congr 1
    simp only [innerₗ_apply_apply, inner_neg_left]
    push_cast
    ring
  · congr 1
    field_simp [ofReal_ne_zero.2 pi_ne_zero]

/-- The class in `L²` of the Gaussian centred at `a`. -/
private def gaussianLp (a : E) : Lp ℂ 2 (volume : Measure E) :=
  (memLp_gaussianAt a).toLp _

private theorem coeFn_fourier_gaussianLp (a : E) :
    ⇑(𝓕 (gaussianLp a) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ cexp (-(2 * π * I * ⟪a, ξ⟫)) * cexp (-π * ‖ξ‖ ^ 2) := by
  filter_upwards [(integrable_gaussianAt a).coeFn_fourier_toLp (memLp_gaussianAt a)] with ξ h
  rw [gaussianLp, h, fourier_gaussianAt]

/-! ### The pairing kernel -/

/-- The Gaussian integral `∫ exp(-π (2 + σ - 4πiτ) ‖ξ‖² + 2πi⟪z, ξ⟫) dξ`. For `σ = 0` it is the
pairing `⟪S(τ) g_a, g_b⟫` of two translated Gaussians with `z = a - b`
(`inner_schrodingerPropagator_gaussianLp`), and averaging over a Gaussian displacement `z` raises
`σ` (`integral_pairingKernel_sum_smul`). -/
private def pairingKernel (σ τ : ℝ) (z : E) : ℂ :=
  ∫ ξ : E, cexp (-(π * ((2 + σ : ℝ) - 4 * π * τ * I)) * ‖ξ‖ ^ 2 + 2 * π * I * ⟪z, ξ⟫)

private theorem re_pi_mul_pos {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ) :
    0 < (π * ((2 + σ : ℝ) - 4 * π * τ * I) : ℂ).re := by
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, sub_im, mul_im, I_re, I_im]
  norm_num
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_cexp_pairingKernel (σ τ : ℝ) (z ξ : E) :
    ‖cexp (-(π * ((2 + σ : ℝ) - 4 * π * τ * I)) * ‖ξ‖ ^ 2 + 2 * π * I * ⟪z, ξ⟫)‖ =
      rexp (-(π * (2 + σ)) * ‖ξ‖ ^ 2) := by
  rw [norm_exp]
  congr 1
  simp only [← ofReal_pow, add_re, mul_re, neg_re, neg_im, ofReal_re, ofReal_im, sub_re, sub_im,
    I_re, I_im, mul_im]
  norm_num

/-- At `z = 0` in dimension two the kernel is `(2 + σ - 4πiτ)⁻¹`. -/
private theorem pairingKernel_zero (hE : finrank ℝ E = 2) {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ) :
    pairingKernel σ τ (0 : E) = ((2 + σ : ℝ) - 4 * π * τ * I)⁻¹ := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := E) (re_pi_mul_pos hσ τ)
  simp only [pairingKernel, inner_zero_left, ofReal_zero, mul_zero, add_zero]
  rw [h, hE]
  norm_num
  rw [div_mul_eq_div_div, div_self (ofReal_ne_zero.2 pi_ne_zero), one_div]

/-- The pairing of a Schrödinger evolution of a translated Gaussian with another translated
Gaussian. -/
private theorem inner_schrodingerPropagator_gaussianLp (τ : ℝ) (a b : E) :
    ⟪schrodingerPropagator ℂ τ (gaussianLp a), gaussianLp b⟫_ℂ = pairingKernel 0 τ (a - b) := by
  rw [schrodingerPropagator_def, ← Lp.inner_fourier_eq, MeasureTheory.L2.inner_def, pairingKernel]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_phasePropagator laplacianSymbol τ (gaussianLp a),
    coeFn_fourier_gaussianLp a, coeFn_fourier_gaussianLp b] with ξ h₁ h₂ h₃
  rw [h₁, h₃, smul_eq_mul, h₂, phaseSymbol_apply, laplacianSymbol_apply, RCLike.inner_apply,
    map_mul, map_mul, ← exp_conj, ← exp_conj, ← exp_conj]
  simp only [← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat, inner_sub_left]
  push_cast
  ring

/-! ### Averaging over a Gaussian random walk -/

private theorem integrable_cexp_pairingKernel (τ : ℝ) (z : E) :
    Integrable fun ξ : E ↦
      cexp (-(π * ((2 + 0 : ℝ) - 4 * π * τ * I)) * ‖ξ‖ ^ 2 + 2 * π * I * ⟪z, ξ⟫) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (re_pi_mul_pos le_rfl τ) _ z

/-- The characteristic function of the standard Gaussian at `(2πc) ξ`. -/
private theorem integral_cexp_inner_stdGaussian (c : ℝ) (ξ : E) :
    ∫ y, cexp (⟪y, (2 * π * c) • ξ⟫ * I) ∂(stdGaussian E) =
      cexp (-(2 * π ^ 2 * c ^ 2 * ‖ξ‖ ^ 2)) := by
  have h : ‖(2 * π * c) • ξ‖ ^ 2 = (2 * π * c) ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← charFun_apply, charFun_stdGaussian, ← ofReal_pow, h]
  congr 1
  push_cast
  ring

/-- Averaging the pairing kernel over the displacement `∑ⱼ cⱼ yⱼ` of independent standard Gaussian
steps `yⱼ` replaces `σ = 0` by `σ = 2π ∑ⱼ cⱼ²`. -/
private theorem integral_pairingKernel_sum_smul {N : ℕ} (τ : ℝ) (c : Fin N → ℝ) :
    ∫ y, pairingKernel 0 τ (∑ j, c j • y j) ∂(Measure.pi fun _ : Fin N ↦ stdGaussian E) =
      pairingKernel (2 * π * ∑ j, c j ^ 2) τ (0 : E) := by
  set P := Measure.pi fun _ : Fin N ↦ stdGaussian E
  set b : ℂ := π * ((2 + 0 : ℝ) - 4 * π * τ * I)
  have hsplit : ∀ (y : Fin N → E) (ξ : E),
      cexp (-b * ‖ξ‖ ^ 2 + 2 * π * I * ⟪∑ j, c j • y j, ξ⟫) =
        cexp (-b * ‖ξ‖ ^ 2) * ∏ j, cexp (⟪y j, (2 * π * c j) • ξ⟫ * I) := fun y ξ ↦ by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, ofReal_sum, ofReal_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hint : Integrable (Function.uncurry fun (y : Fin N → E) (ξ : E) ↦
      cexp (-b * ‖ξ‖ ^ 2 + 2 * π * I * ⟪∑ j, c j • y j, ξ⟫)) (P.prod volume) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod
      (integrable_cexp_pairingKernel τ (0 : E)).norm) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    obtain ⟨y, ξ⟩ := p
    simp only [Function.uncurry_apply_pair, one_mul, b, norm_cexp_pairingKernel, le_refl]
  simp only [pairingKernel]
  rw [integral_integral_swap hint]
  congr 1
  funext ξ
  simp only [hsplit, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (fun j y ↦ cexp (⟪y, (2 * π * c j) • ξ⟫ * I))]
  simp only [integral_cexp_inner_stdGaussian, ← Complex.exp_sum, ← Complex.exp_add,
    inner_zero_left, ofReal_zero, mul_zero, add_zero, b]
  congr 1
  push_cast
  have h : ∑ j, -(2 * (π : ℂ) ^ 2 * (c j : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) =
      -(2 * π ^ 2 * (‖ξ‖ : ℂ) ^ 2) * ∑ j, (c j : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  ring

/-! ### Continuity and size of the kernel -/

private theorem continuous_pairingKernel : Continuous fun p : ℝ × E ↦ pairingKernel 0 p.1 p.2 :=
  continuous_of_dominated (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun p ↦ ae_of_all _ fun ξ ↦ (norm_cexp_pairingKernel 0 p.1 p.2 ξ).le)
    ((integrable_cexp_pairingKernel 0 (0 : E)).norm.congr
      (ae_of_all _ fun ξ ↦ norm_cexp_pairingKernel 0 0 0 ξ))
    (ae_of_all _ fun _ ↦ by fun_prop)

private theorem norm_pairingKernel_le (τ : ℝ) (z : E) : ‖pairingKernel 0 τ z‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : ∀ ξ : E, rexp (-(π * (2 + 0)) * ‖ξ‖ ^ 2) = rexp (-(2 * π) * ‖ξ‖ ^ 2) :=
    fun ξ ↦ by ring_nf
  simp_rw [norm_cexp_pairingKernel, h]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  refine Real.rpow_le_one (by positivity) ?_ (by positivity)
  rw [div_le_one (by positivity)]
  nlinarith [pi_pos]

private theorem inner_gaussianLp (a b : E) :
    ⟪gaussianLp a, gaussianLp b⟫_ℂ = pairingKernel 0 0 (a - b) := by
  simpa [schrodingerPropagator_def] using inner_schrodingerPropagator_gaussianLp 0 a b

/-- The Gaussian centred at `a` is the translate of the one centred at `0`. -/
private theorem gaussianLp_eq_vadd (a : E) :
    gaussianLp a = DomAddAct.mk (-a) +ᵥ gaussianLp (0 : E) := by
  rw [gaussianLp, gaussianLp, DomAddAct.mk_vadd_toLp]
  congr 1
  ext x
  simp [gaussianAt, sub_eq_neg_add]

private theorem continuous_gaussianLp :
    Continuous (gaussianLp : E → Lp ℂ 2 (volume : Measure E)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  rw [funext gaussianLp_eq_vadd]
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

/-! ### The random walk and its forcing -/

/-- `1` once the `j`-th step of the walk has been taken by time `s`, and `0` before. -/
private def stepTaken {N : ℕ} (j : Fin N) (s : ℝ) : ℝ :=
  if (j : ℝ) + 1 ≤ s then 1 else 0

/-- The position at time `s` of the walk with steps `y`: `∑ⱼ yⱼ` over the steps taken. -/
private def walk {N : ℕ} (y : Fin N → E) (s : ℝ) : E :=
  ∑ j, stepTaken j s • y j

/-- The forcing term: the Gaussian centred on the walk during `[0, N)`, and `0` afterwards. -/
private def walkForcing {N : ℕ} (y : Fin N → E) (s : ℝ) : Lp ℂ 2 (volume : Measure E) :=
  (Set.Ico (0 : ℝ) N).indicator (fun s ↦ gaussianLp (walk y s)) s

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem walk_sub_walk {N : ℕ} (y : Fin N → E) (s t : ℝ) :
    walk y s - walk y t = ∑ j, (stepTaken j s - stepTaken j t) • y j := by
  simp only [walk, ← Finset.sum_sub_distrib, sub_smul]

private theorem measurable_walk {N : ℕ} :
    Measurable fun p : (Fin N → E) × ℝ ↦ walk p.1 p.2 := by
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.smul ?_ (by fun_prop)
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const
    measurable_const

private theorem aestronglyMeasurable_gaussianLp_walk {N : ℕ} (y : Fin N → E) {μ : Measure ℝ} :
    AEStronglyMeasurable (fun s ↦ gaussianLp (walk y s)) μ :=
  continuous_gaussianLp.comp_aestronglyMeasurable
    (measurable_walk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private theorem aestronglyMeasurable_walkForcing {N : ℕ} (y : Fin N → E) :
    AEStronglyMeasurable (walkForcing y) volume :=
  (aestronglyMeasurable_gaussianLp_walk y).indicator measurableSet_Ico

private theorem integrableOn_schrodingerPropagator_gaussianLp_walk {N : ℕ} (y : Fin N → E) :
    IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-s) (gaussianLp (walk y s)))
      (Set.Ico (0 : ℝ) N) := by
  refine Integrable.mono' (integrable_const ‖gaussianLp (0 : E)‖) ?_ (ae_of_all _ fun s ↦ ?_)
  · simp only [schrodingerPropagator_def]
    exact (continuous_phasePropagator_uncurry laplacianSymbol).comp_aestronglyMeasurable
      (continuous_neg.aestronglyMeasurable.prodMk (aestronglyMeasurable_gaussianLp_walk y))
  · rw [schrodingerPropagator_def, norm_phasePropagator_apply]
    refine le_of_eq ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_gaussianLp, inner_gaussianLp, sub_self, sub_self]

private theorem schrodingerPropagator_walkForcing {N : ℕ} (y : Fin N → E) (s : ℝ) :
    schrodingerPropagator ℂ (-s) (walkForcing y s) = (Set.Ico (0 : ℝ) N).indicator
      (fun s ↦ schrodingerPropagator ℂ (-s) (gaussianLp (walk y s))) s := by
  by_cases hs : s ∈ Set.Ico (0 : ℝ) N <;> simp [walkForcing, hs]

private theorem integrable_schrodingerPropagator_walkForcing {N : ℕ} (y : Fin N → E) :
    Integrable fun s ↦ schrodingerPropagator ℂ (-s) (walkForcing y s) := by
  simp_rw [schrodingerPropagator_walkForcing]
  exact (integrableOn_schrodingerPropagator_gaussianLp_walk y).integrable_indicator
    measurableSet_Ico

/-- The square of the norm of the dual integral `∫ S(-s) F(s) ds` of the walk forcing, as a double
integral of the pairing kernel. -/
private theorem norm_integral_schrodingerPropagator_walkForcing_sq {N : ℕ} (y : Fin N → E) :
    ‖∫ s, schrodingerPropagator ℂ (-s) (walkForcing y s)‖ ^ 2 =
      re (∫ p, pairingKernel 0 (p.2 - p.1) (walk y p.1 - walk y p.2) ∂
        ((volume.restrict (Set.Ico (0 : ℝ) N)).prod (volume.restrict (Set.Ico (0 : ℝ) N)))) := by
  simp_rw [schrodingerPropagator_walkForcing]
  rw [integral_indicator measurableSet_Ico, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_integral_integral_eq_integral_prod (integrableOn_schrodingerPropagator_gaussianLp_walk y)
      (integrableOn_schrodingerPropagator_gaussianLp_walk y)]
  simp_rw [← inner_schrodingerPropagator_sub_apply, inner_schrodingerPropagator_gaussianLp]
  exact RCLike.re_to_complex

/-! ### The number of steps between two times -/

/-- During `[0, N)` the number of steps taken by time `s` is `⌊s⌋₊`. -/
private theorem sum_stepTaken {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsN : s < N) :
    ∑ j : Fin N, stepTaken j s = ⌊s⌋₊ := by
  simp only [stepTaken]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if (j : ℝ) + 1 ≤ s then (1 : ℝ) else 0) N,
    Finset.sum_boole]
  congr 1
  have hlt : ⌊s⌋₊ < N := (Nat.floor_lt hs).2 hsN
  have : (Finset.range N).filter (fun j : ℕ ↦ (j : ℝ) + 1 ≤ s) = Finset.range ⌊s⌋₊ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have := Nat.le_floor_iff (n := j + 1) hs
    push_cast at this
    constructor
    · rintro ⟨-, h⟩
      exact this.2 h
    · intro h
      exact ⟨h.trans hlt, this.1 h⟩
  rw [this, Finset.card_range]

private theorem sq_stepTaken_sub {N : ℕ} (j : Fin N) {s t : ℝ} (hst : s ≤ t) :
    (stepTaken j s - stepTaken j t) ^ 2 = stepTaken j t - stepTaken j s := by
  unfold stepTaken
  split_ifs with h₁ h₂ h₂ <;> norm_num
  linarith

/-- The squared length `∑ⱼ (cⱼ(s) - cⱼ(t))²` of the displacement between two times of `[0, N)`
differs from `|t - s|` by less than one. -/
private theorem abs_sum_sq_stepTaken_sub_sub_le {N : ℕ} {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) N)
    (ht : t ∈ Set.Ico (0 : ℝ) N) :
    |(∑ j : Fin N, (stepTaken j s - stepTaken j t) ^ 2 - |t - s|)| ≤ 1 := by
  wlog hst : s ≤ t generalizing s t
  · have h := this ht hs (le_of_not_ge hst)
    have e : ∀ j : Fin N,
        (stepTaken j t - stepTaken j s) ^ 2 = (stepTaken j s - stepTaken j t) ^ 2 :=
      fun j ↦ by ring
    simp_rw [e, abs_sub_comm s t] at h
    exact h
  simp_rw [sq_stepTaken_sub _ hst]
  rw [Finset.sum_sub_distrib, sum_stepTaken ht.1 ht.2, sum_stepTaken hs.1 hs.2,
    abs_of_nonneg (sub_nonneg.2 hst)]
  have h1 := Nat.floor_le hs.1
  have h2 := Nat.lt_floor_add_one s
  have h3 := Nat.floor_le ht.1
  have h4 := Nat.lt_floor_add_one t
  rw [abs_le]
  constructor <;> linarith

/-- The averaged kernel has real part at least `1 / (40π² (|τ| + 2))` when the variance `σ` of the
displacement is within one of `|τ|`. -/
private theorem one_div_le_re_inv {σ τ : ℝ} (hσ : 0 ≤ σ) (h : |(σ - |τ|)| ≤ 1) :
    1 / (40 * π ^ 2 * (|τ| + 2)) ≤ (((2 + 2 * π * σ : ℝ) : ℂ) - 4 * π * τ * I)⁻¹.re := by
  rw [abs_le] at h
  set A := 2 + 2 * π * σ
  have hπ := two_le_pi
  have hτ := abs_nonneg τ
  have hA : |τ| + 1 ≤ A := by nlinarith
  have hA' : A ≤ 2 * π * (|τ| + 2) := by nlinarith
  have hre : (((A : ℝ) : ℂ) - 4 * π * τ * I)⁻¹.re = A / (A ^ 2 + (4 * π * τ) ^ 2) := by
    rw [inv_re, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    norm_num
    ring_nf
  rw [hre, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : (4 * π * τ) ^ 2 = 16 * π ^ 2 * |τ| ^ 2 := by rw [sq_abs]; ring
  rw [hsq]
  have h1 : A ^ 2 ≤ A * (2 * π * (|τ| + 2)) := by nlinarith
  have h0 : |τ| ^ 2 ≤ A * (|τ| + 2) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hτ (by linarith)
  have h2 : 16 * π ^ 2 * |τ| ^ 2 ≤ A * (16 * π ^ 2 * (|τ| + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 16 * π ^ 2)]
  nlinarith

/-! ### The expected energy -/

/-- The squared length of the displacement of the walk between the times of `p`. -/
private def displacementVariance {N : ℕ} (p : ℝ × ℝ) : ℝ :=
  ∑ j : Fin N, (stepTaken j p.1 - stepTaken j p.2) ^ 2

private theorem integrable_pairingKernel_walk {N : ℕ} {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun (y : Fin N → E) (p : ℝ × ℝ) ↦
      pairingKernel 0 (p.2 - p.1) (walk y p.1 - walk y p.2))
      ((Measure.pi fun _ : Fin N ↦ stdGaussian E).prod μ) := by
  have h1 : Measurable fun q : (Fin N → E) × (ℝ × ℝ) ↦ walk q.1 q.2.1 :=
    measurable_walk.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun q : (Fin N → E) × (ℝ × ℝ) ↦ walk q.1 q.2.2 :=
    measurable_walk.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h3 : Measurable fun q : (Fin N → E) × (ℝ × ℝ) ↦ q.2.2 - q.2.1 :=
    (measurable_snd.comp measurable_snd).sub (measurable_fst.comp measurable_snd)
  exact Integrable.mono' (integrable_const (1 : ℝ))
    ((continuous_pairingKernel.measurable.comp (h3.prodMk (h1.sub h2))).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ norm_pairingKernel_le _ _)

/-- The mean over the random walk of the double integral of the pairing kernel. -/
private theorem integral_re_integral_pairingKernel_walk {N : ℕ} {μ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] :
    ∫ y, re (∫ p, pairingKernel 0 (p.2 - p.1) (walk y p.1 - walk y p.2) ∂μ)
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussian E) =
      ∫ p, re (pairingKernel (2 * π * displacementVariance (N := N) p) (p.2 - p.1) (0 : E)) ∂μ := by
  have hint := integrable_pairingKernel_walk (E := E) (N := N) (μ := μ)
  have hswap := integral_integral_swap hint
  simp_rw [walk_sub_walk, integral_pairingKernel_sum_smul] at hswap
  have h1 := integral_re (𝕜 := ℂ) hint.integral_prod_left
  have h2 := integral_re (𝕜 := ℂ) hint.integral_prod_right
  simp only [RCLike.re_to_complex, Function.uncurry_apply_pair] at h1 h2
  simp_rw [walk_sub_walk, integral_pairingKernel_sum_smul] at h2
  rw [h1]
  simp_rw [walk_sub_walk]
  rw [hswap, ← h2]
  simp only [displacementVariance]

/-! ### The logarithmic divergence -/

private theorem continuous_one_div_abs_sub_add_two :
    Continuous fun p : ℝ × ℝ ↦ 1 / (|p.2 - p.1| + 2) :=
  continuous_const.div (by fun_prop) fun p ↦ by positivity

private theorem log_le_setIntegral_one_div_abs_sub_add_two {N : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) N) :
    Real.log ((s + 2) / 2) ≤ ∫ t in Set.Ico (0 : ℝ) N, 1 / (|t - s| + 2) := by
  have hc : Continuous fun t : ℝ ↦ 1 / (|t - s| + 2) :=
    continuous_one_div_abs_sub_add_two.comp (continuous_const.prodMk continuous_id)
  calc Real.log ((s + 2) / 2) = ∫ t in (0 : ℝ)..s, 1 / ((s + 2) - t) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x ↦ 1 / x),
          integral_one_div_of_pos (by linarith [hs.1]) (by linarith [hs.1])]
        ring_nf
    _ = ∫ t in Set.Ioc 0 s, 1 / (|t - s| + 2) := by
        rw [intervalIntegral.integral_of_le hs.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [abs_of_nonpos (by linarith [ht.2])]
        ring_nf
    _ ≤ _ := setIntegral_mono_set (hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
        (ae_of_all _ fun t ↦ by positivity)
        (Filter.Eventually.of_forall fun t ht ↦ ⟨ht.1.le, ht.2.trans_lt hs.2⟩)

/-- `∫∫_{[0, N)²} (|t - s| + 2)⁻¹ ≥ (N / 2) log (N / 4 + 1)`. -/
private theorem le_integral_one_div_abs_sub_add_two (N : ℕ) :
    N / 2 * Real.log (N / 4 + 1) ≤ ∫ p, 1 / (|p.2 - p.1| + 2) ∂
      ((volume.restrict (Set.Ico (0 : ℝ) N)).prod (volume.restrict (Set.Ico (0 : ℝ) N))) := by
  have hf : Integrable (fun p : ℝ × ℝ ↦ 1 / (|p.2 - p.1| + 2))
      ((volume.restrict (Set.Ico (0 : ℝ) N)).prod (volume.restrict (Set.Ico (0 : ℝ) N))) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      continuous_one_div_abs_sub_add_two.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [abs_nonneg (p.2 - p.1)]
  have hin : IntegrableOn (fun s ↦ ∫ t in Set.Ico (0 : ℝ) N, 1 / (|t - s| + 2))
      (Set.Ico (0 : ℝ) N) := hf.integral_prod_left
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [integral_prod _ hf]
  calc (N : ℝ) / 2 * Real.log (N / 4 + 1) =
        ∫ _ in Set.Ico ((N : ℝ) / 2) N, Real.log ((N / 2 + 2) / 2) := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith [hN]), smul_eq_mul]
        ring_nf
    _ ≤ ∫ s in Set.Ico ((N : ℝ) / 2) N, ∫ t in Set.Ico (0 : ℝ) N, 1 / (|t - s| + 2) :=
        setIntegral_mono_on (integrableOn_const (by simp) (by simp))
          (hin.mono_set (Set.Ico_subset_Ico_left (by linarith [hN]))) measurableSet_Ico
          fun s hs ↦ (Real.log_le_log (by positivity) (by linarith [hs.1, hN])).trans
            (log_le_setIntegral_one_div_abs_sub_add_two ⟨by linarith [hs.1, hN], hs.2⟩)
    _ ≤ _ := setIntegral_mono_set hin
        (ae_of_all _ fun s ↦ integral_nonneg fun t ↦ by positivity)
        (Filter.Eventually.of_forall (Set.Ico_subset_Ico_left (by linarith [hN])))

/-! ### Assembly -/

private theorem integrable_pairingKernel_displacementVariance {N : ℕ} {μ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ] :
    Integrable (fun p ↦ pairingKernel (2 * π * displacementVariance (N := N) p) (p.2 - p.1)
      (0 : E)) μ := by
  refine (integrable_pairingKernel_walk (E := E) (N := N) (μ := μ)).integral_prod_right.congr
    (ae_of_all _ fun p ↦ ?_)
  simp only [Function.uncurry_apply_pair, walk_sub_walk, integral_pairingKernel_sum_smul,
    displacementVariance]

/-- The mean over the walk of `‖∫ S(-s) F(s) ds‖²` grows like `N log N`. -/
private theorem le_integral_norm_integral_schrodingerPropagator_walkForcing_sq
    (hE : finrank ℝ E = 2) (N : ℕ) :
    N / 2 * Real.log (N / 4 + 1) / (40 * π ^ 2) ≤
      ∫ y, ‖∫ s, schrodingerPropagator ℂ (-s) (walkForcing y s)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ stdGaussian E) := by
  simp_rw [norm_integral_schrodingerPropagator_walkForcing_sq,
    integral_re_integral_pairingKernel_walk]
  rw [div_eq_mul_one_div, mul_comm]
  refine (mul_le_mul_of_nonneg_left (le_integral_one_div_abs_sub_add_two N)
    (by positivity)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ (integrable_pairingKernel_displacementVariance.re) ?_
  · refine Integrable.mono' (integrable_const (1 / (40 * π ^ 2) : ℝ))
      (continuous_const.mul continuous_one_div_abs_sub_add_two).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg (p.2 - p.1)]
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  rw [pairingKernel_zero hE (by unfold displacementVariance; positivity), one_div_mul_one_div]
  exact one_div_le_re_inv (by unfold displacementVariance; positivity)
    (abs_sum_sq_stepTaken_sub_sub_le hp.1 hp.2)

/-- For every `C` some walk forcing has `‖∫ S(-s) F(s) ds‖² > C N`. -/
private theorem exists_lt_norm_integral_schrodingerPropagator_walkForcing_sq
    (hE : finrank ℝ E = 2) (C : ℝ) :
    ∃ (N : ℕ) (y : Fin N → E),
      C * N < ‖∫ s, schrodingerPropagator ℂ (-s) (walkForcing y s)‖ ^ 2 := by
  by_contra! h
  set N : ℕ := ⌈4 * rexp (80 * π ^ 2 * C)⌉₊ + 1
  have hN : (0 : ℝ) < N := by positivity
  have hlog : 80 * π ^ 2 * C < Real.log (N / 4 + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have := Nat.le_ceil (4 * rexp (80 * π ^ 2 * C))
    have hN' : (N : ℝ) = ⌈4 * rexp (80 * π ^ 2 * C)⌉₊ + 1 := by simp [N]
    linarith
  have hle := (le_integral_norm_integral_schrodingerPropagator_walkForcing_sq hE N).trans
    (integral_mono_of_nonneg (ae_of_all _ fun y ↦ by positivity) (integrable_const (C * N))
      (ae_of_all _ fun y ↦ h N y))
  rw [integral_const, probReal_univ, one_smul, div_le_iff₀ (by positivity)] at hle
  nlinarith [pi_pos]

/-- The Gaussian forcing has mixed norm `‖F‖_{L²_t L¹_x} = √N`. -/
private theorem eLpNorm_walkForcing {N : ℕ} (y : Fin N → E) :
    eLpNorm (fun s ↦ eLpNorm (walkForcing y s) 1 volume) 2 volume = ENNReal.ofReal √N := by
  have h1 : ∀ a : E, eLpNorm (gaussianLp a) 1 volume = 1 := fun a ↦ by
    rw [gaussianLp, eLpNorm_congr_ae (memLp_gaussianAt a).coeFn_toLp, gaussianAt_eq]
    rw [show (fun x : E ↦ (SchwartzMap.gaussian pi_re_pos : 𝓢(E, ℂ)) (x - a)) =
      (SchwartzMap.gaussian pi_re_pos : 𝓢(E, ℂ)) ∘ fun x ↦ x - a from rfl,
      eLpNorm_comp_measurePreserving (SchwartzMap.continuous _).aestronglyMeasurable
        (measurePreserving_sub_right volume a),
      SchwartzMap.eLpNorm_gaussian pi_re_pos one_ne_zero ENNReal.one_ne_top]
    simp
  have h2 : (fun s ↦ eLpNorm (walkForcing y s) 1 volume) =
      (Set.Ico (0 : ℝ) N).indicator fun _ ↦ 1 := by
    ext s
    by_cases hs : s ∈ Set.Ico (0 : ℝ) N
    · simp [walkForcing, hs, h1]
    · simp only [walkForcing, Set.indicator_of_notMem hs]
      exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans eLpNorm_zero
  rw [h2, eLpNorm_indicator_const measurableSet_Ico.nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, Real.volume_Ico, sub_zero, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
  simp

/-! ### The failure of the estimates -/

/-- **The dual Strichartz estimate fails at the excluded pair `(2, ∞)` in dimension two.** On a
two-dimensional space there is no constant `C` such that for every almost everywhere strongly
measurable `F : ℝ → L²(E)`,

`‖∫ S(-s) F(s) ds‖₂ ≤ C ‖F‖_{L²_t L¹_x}`. -/
theorem not_exists_enorm_integral_schrodingerPropagator_neg_le_of_finrank_eq_two
    (hE : finrank ℝ E = 2) :
    ¬∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      ‖∫ s, schrodingerPropagator ℂ (-s) (F s)‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) 1 volume) 2 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨N, y, hlt⟩ := exists_lt_norm_integral_schrodingerPropagator_walkForcing_sq hE
    ((C : ℝ) ^ 2)
  have h := hC (walkForcing y) (aestronglyMeasurable_walkForcing y)
  rw [eLpNorm_walkForcing, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  linarith

/-- **The Strichartz estimate fails at the excluded pair `(2, ∞)` in dimension two**, in weak
form. On a two-dimensional space there is no constant `C` such that for every `f ∈ L²(E)` and
every almost everywhere strongly measurable `G : ℝ → L²(E)` for which `t ↦ S(-t) G(t)` is
integrable,

`|∫ ⟪S(t) f, G(t)⟫ dt| ≤ C ‖f‖₂ ‖G‖_{L²_t L¹_x}`.

That is, `‖S(t) f‖_{L²_t L^∞_x} ≤ C ‖f‖₂` fails even when tested against such `G`. -/
theorem not_exists_enorm_integral_inner_schrodingerPropagator_le_of_finrank_eq_two
    (hE : finrank ℝ E = 2) :
    ¬∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)),
      AEStronglyMeasurable G → Integrable (fun t ↦ schrodingerPropagator ℂ (-t) (G t)) →
      ‖∫ t, ⟪schrodingerPropagator ℂ t f, G t⟫_ℂ‖ₑ ≤
        C * ‖f‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) 1 volume) 2 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨N, y, hlt⟩ := exists_lt_norm_integral_schrodingerPropagator_walkForcing_sq hE
    ((C : ℝ) ^ 2)
  set f := ∫ s, schrodingerPropagator ℂ (-s) (walkForcing y s)
  have hint := integrable_schrodingerPropagator_walkForcing y
  have hpair : ∫ t, ⟪schrodingerPropagator ℂ t f, walkForcing y t⟫_ℂ = ⟪f, f⟫_ℂ := by
    have h : ∀ t, ⟪schrodingerPropagator ℂ t f, walkForcing y t⟫_ℂ =
        ⟪f, schrodingerPropagator ℂ (-t) (walkForcing y t)⟫_ℂ := fun t ↦ by
      simpa [schrodingerPropagator_def] using
        inner_schrodingerPropagator_sub_apply 0 t f (walkForcing y t)
    simp_rw [h]
    exact integral_inner hint f
  have h := hC f (walkForcing y) (aestronglyMeasurable_walkForcing y) hint
  rw [hpair, eLpNorm_walkForcing, inner_self_eq_norm_sq_to_K, ← ofReal_norm,
    ← ofReal_norm, norm_pow, RCLike.norm_ofReal, abs_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hb : 0 ≤ (C : ℝ) * √N := by positivity
  have hab : ‖f‖ ≤ C * √N := by
    by_contra! hcon
    nlinarith [mul_lt_mul_of_pos_right hcon (hb.trans_lt hcon)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  linarith

end TauCeti
