/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Cpow
public import TauCeti.MeasureTheory.Function.Lp.Young
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# Bessel potentials of complex order by subordination to the heat semigroup

Let `E` be a finite-dimensional real inner product space. For a complex number `z` with
`re z > 0`, the **Bessel kernel of complex order**

`G_z(x) = Γ(z/2)⁻¹ ∫₀^∞ t ^ (z/2 - 1) e^{-t} K_{t / (4π²)}(x) dt`

(`TauCeti.complexBesselKernel`), where `K_t` is the heat kernel, is integrable, and its Fourier
transform is the complex power `⟨ξ⟩ ^ (-z) = (1 + ‖ξ‖²) ^ (-z / 2)` of the Japanese bracket
(`TauCeti.fourier_complexBesselKernel`). For real `z = δ` it is the Bessel kernel `G_δ`
(`TauCeti.complexBesselKernel_ofReal`). Unlike `G_δ`, the kernel `G_z` takes complex values, and
`|t ^ (z/2 - 1)| = t ^ (re z / 2 - 1)` bounds its `L¹` norm by `Γ(re z / 2) / |Γ(z / 2)|`
(`TauCeti.norm_complexBesselKernelL1_le`).

The kernel is best read as an `L¹`-valued Mellin transform: the heat kernels form a continuous
curve `t ↦ K_t` in `L¹` of norm one (`TauCeti.continuousOn_heatKernelL1`), so
`t ↦ e^{-t} K_{t / (4π²)}` is a continuous, exponentially decaying `L¹`-valued function, and `G_z`
is `Γ(z/2)⁻¹` times its Mellin transform at `z / 2`
(`TauCeti.complexBesselKernelL1`). Mellin transforms of such functions are holomorphic, and so is
`1 / Γ`, so **`z ↦ G_z` is holomorphic as an `L¹`-valued function on `re z > 0`**
(`TauCeti.differentiableOn_complexBesselKernelL1`).

Convolution with `G_{-w}` is the Bessel potential `J^w` of order `w`, the Fourier multiplier with
symbol `⟨ξ⟩ ^ w`, for `re w < 0`. For every complex Banach space `G` and every `1 ≤ p ≤ ∞` this
gives a bounded operator `TauCeti.besselPotentialLp G p w` on `Lᵖ(E; G)`. It represents the
tempered distribution `J^w f` (`TauCeti.toTemperedDistribution_besselPotentialLp`), and for real
orders Mathlib's Bessel potential (`TauCeti.toTemperedDistribution_besselPotentialLp_ofReal`). Its
norm is at most `Γ(-re w / 2) / |Γ(-w / 2)|` (`TauCeti.norm_besselPotentialLp_le`), and
**`w ↦ J^w` is holomorphic in operator norm on `re w < 0`**
(`TauCeti.differentiableOn_besselPotentialLp`). No geometric assumption on `G` is needed, since
only the scalar kernel enters. These are the interior properties of the analytic family
`(J^w)_{re w ≤ 0}` that Stein's interpolation theorem uses to interpolate between Bessel-potential
spaces of different orders. On the imaginary axis, `J^{is}` is not given by an integrable kernel,
and its boundedness on `Lᵖ(E; G)` is a multiplier theorem that depends on `G`.

## Main declarations

* `TauCeti.complexBesselKernel`: the Bessel kernel `G_z` of complex order.
* `TauCeti.integrable_complexBesselKernel`, `TauCeti.fourier_complexBesselKernel`: for
  `re z > 0` it is integrable with Fourier transform `⟨ξ⟩ ^ (-z)`.
* `TauCeti.complexBesselKernelL1`: its class in `L¹`, as an `L¹`-valued Mellin transform, with
  `TauCeti.coeFn_complexBesselKernelL1`, the norm bound `TauCeti.norm_complexBesselKernelL1_le` and
  holomorphy `TauCeti.differentiableOn_complexBesselKernelL1`.
* `TauCeti.besselPotentialLp`: the Bessel potential `J^w`, `re w < 0`, on `Lᵖ(E; G)`, with
  `TauCeti.toTemperedDistribution_besselPotentialLp`, the composition law
  `TauCeti.besselPotentialLp_besselPotentialLp_apply`, `TauCeti.norm_besselPotentialLp_le` and
  `TauCeti.differentiableOn_besselPotentialLp`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V,
  §3.1 (the subordination formula for the Bessel kernel).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Chapter 5, pp. 448–457 (Bessel potentials on Bochner spaces and their complex
  interpolation).
-/

public section

noncomputable section

namespace TauCeti

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Convolution ENNReal FourierTransform SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Bessel kernel of complex order** `z` on `E`:
`G_z(x) = Γ(z/2)⁻¹ ∫₀^∞ t ^ (z/2 - 1) e^{-t} K_{t / (4π²)}(x) dt`, where `K_t` is the heat kernel.
For `re z > 0` it is integrable and is the kernel of the Bessel potential `J^{-z}` with symbol
`⟨ξ⟩ ^ (-z)` (`TauCeti.fourier_complexBesselKernel`); for real `z` it is the Bessel kernel
`TauCeti.besselKernel` (`TauCeti.complexBesselKernel_ofReal`). For `re z ≤ 0` its value carries
no meaning. -/
def complexBesselKernel (z : ℂ) (x : E) : ℂ :=
  (Gamma (z / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
    (t : ℂ) ^ (z / 2 - 1) * ((Real.exp (-t) * heatKernel (t / (4 * Real.pi ^ 2)) x : ℝ) : ℂ)

/-- The defining formula of the Bessel kernel of complex order. -/
theorem complexBesselKernel_apply (z : ℂ) (x : E) :
    complexBesselKernel z x = (Gamma (z / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (z / 2 - 1) * ((Real.exp (-t) * heatKernel (t / (4 * Real.pi ^ 2)) x : ℝ) : ℂ) :=
  (rfl)

/-- At a real order the Bessel kernel of complex order is the Bessel kernel. -/
@[simp]
theorem complexBesselKernel_ofReal (δ : ℝ) (x : E) :
    complexBesselKernel (δ : ℂ) x = besselKernel δ x := by
  have hδ : (δ : ℂ) / 2 = ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [complexBesselKernel_apply, besselKernel_apply, hδ, Complex.Gamma_ofReal, ofReal_mul,
    ofReal_inv, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [show ((δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow ht.le]
  push_cast
  ring

/-- The Bessel kernel of complex order is even. -/
@[simp]
theorem complexBesselKernel_neg (z : ℂ) (x : E) :
    complexBesselKernel z (-x) = complexBesselKernel z x := by
  simp only [complexBesselKernel_apply, heatKernel_neg]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The `L¹`-valued function `t ↦ e^{-t} K_{t / (4π²)}` whose Mellin transform is the Bessel
kernel of complex order. -/
private def besselIntegrand (t : ℝ) : Lp ℂ 1 (volume : Measure E) :=
  (Real.exp (-t) : ℂ) •
    Complex.ofRealCLM.compLpL 1 volume (heatKernelL1 (t / (4 * Real.pi ^ 2)))

private theorem coeFn_besselIntegrand {t : ℝ} (ht : 0 < t) :
    ⇑(besselIntegrand (E := E) t) =ᵐ[volume]
      fun x ↦ ((Real.exp (-t) * heatKernel (t / (4 * Real.pi ^ 2)) x : ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_smul (Real.exp (-t) : ℂ)
      (Complex.ofRealCLM.compLpL 1 volume (heatKernelL1 (E := E) (t / (4 * Real.pi ^ 2)))),
    Complex.ofRealCLM.coeFn_compLpL (heatKernelL1 (E := E) (t / (4 * Real.pi ^ 2))),
    coeFn_heatKernelL1 (by positivity : 0 < t / (4 * Real.pi ^ 2))]
    with x h₁ h₂ h₃
  rw [besselIntegrand, h₁, Pi.smul_apply, h₂, h₃, smul_eq_mul, ofRealCLM_apply, ofReal_mul]

private theorem norm_besselIntegrand_le (t : ℝ) :
    ‖besselIntegrand (E := E) t‖ ≤ Real.exp (-t) := by
  rw [besselIntegrand, norm_smul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul (ContinuousLinearMap.norm_compLpL_le _) (norm_heatKernelL1_le _)
    (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [mul_one, ofRealCLM_norm]

private theorem continuousOn_besselIntegrand :
    ContinuousOn (besselIntegrand (E := E)) (Ioi 0) :=
  (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.smul
    ((Complex.ofRealCLM.compLpL 1 volume).continuous.comp_continuousOn
      (continuousOn_heatKernelL1.comp (by fun_prop) fun t (ht : 0 < t) ↦
        (by positivity : 0 < t / (4 * Real.pi ^ 2))))

private theorem isBigO_besselIntegrand_atTop :
    besselIntegrand (E := E) =O[atTop] fun t ↦ Real.exp (-1 * t) :=
  IsBigO.of_bound 1 <| .of_forall fun t ↦ by
    rw [one_mul, neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_besselIntegrand_le t

private theorem isBigO_besselIntegrand_nhdsGT :
    besselIntegrand (E := E) =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
  IsBigO.of_bound 1 <| eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
    rw [neg_zero, Real.rpow_zero, norm_one, one_mul]
    exact (norm_besselIntegrand_le t).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 ht.le))

private theorem mellinConvergent_besselIntegrand {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (besselIntegrand (E := E)) s :=
  mellinConvergent_of_isBigO_rpow_exp one_pos
    (continuousOn_besselIntegrand.locallyIntegrableOn measurableSet_Ioi)
    isBigO_besselIntegrand_atTop isBigO_besselIntegrand_nhdsGT hs

/-- The Bessel kernel of complex order `z` as an element of `L¹(E)`: `Γ(z/2)⁻¹` times the
`L¹`-valued Mellin transform at `z / 2` of `t ↦ e^{-t} K_{t / (4π²)}`, the heat kernels
`K_{t / (4π²)}` taken as elements of `L¹`. For `re z > 0` it is the class of
`TauCeti.complexBesselKernel z` (`TauCeti.coeFn_complexBesselKernelL1`), and it depends
holomorphically on `z` (`TauCeti.differentiableOn_complexBesselKernelL1`). -/
def complexBesselKernelL1 (z : ℂ) : Lp ℂ 1 (volume : Measure E) :=
  (Gamma (z / 2))⁻¹ • mellin besselIntegrand (z / 2)

private theorem re_div_two_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z / 2).re := by
  rw [div_ofNat_re]
  exact half_pos hz

/-- For `re z > 0` the class in `L¹` of the Bessel kernel of complex order is represented by the
pointwise kernel `TauCeti.complexBesselKernel z`. -/
theorem coeFn_complexBesselKernelL1 {z : ℂ} (hz : 0 < z.re) :
    ⇑(complexBesselKernelL1 (E := E) z) =ᵐ[volume] complexBesselKernel z := by
  -- Represent the `L¹`-valued Mellin integral by the pointwise integral of a jointly measurable
  -- representative of its integrand.
  set X : ℝ → E → ℂ := fun t x ↦
    (t : ℂ) ^ (z / 2 - 1) * ((Real.exp (-t) * heatKernel (t / (4 * Real.pi ^ 2)) x : ℝ) : ℂ)
  have hX : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp_rw [X, Function.uncurry_def, heatKernel_apply]
    fun_prop
  have heq : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ⇑((t : ℂ) ^ (z / 2 - 1) • besselIntegrand (E := E) t) =ᵐ[volume] X t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    filter_upwards [Lp.coeFn_smul ((t : ℂ) ^ (z / 2 - 1)) (besselIntegrand (E := E) t),
      coeFn_besselIntegrand ht] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  have h : ⇑(mellin (besselIntegrand (E := E)) (z / 2)) =ᵐ[volume]
      fun x ↦ ∫ t in Ioi (0 : ℝ), X t x :=
    (mellinConvergent_besselIntegrand (E := E) (re_div_two_pos hz)).coeFn_integral_Lp hX heq
  filter_upwards [Lp.coeFn_smul (Gamma (z / 2))⁻¹ (mellin (besselIntegrand (E := E)) (z / 2)),
    h] with x h₁ h₂
  rw [complexBesselKernelL1, h₁, Pi.smul_apply, h₂, smul_eq_mul, complexBesselKernel_apply]

/-- **The Bessel kernel of complex order is integrable** for `re z > 0`. -/
theorem integrable_complexBesselKernel {z : ℂ} (hz : 0 < z.re) :
    Integrable (complexBesselKernel z : E → ℂ) :=
  (L1.integrable_coeFn _).congr (coeFn_complexBesselKernelL1 hz)

/-- **The `L¹` norm of the Bessel kernel of complex order.** For `re z > 0`,
`‖G_z‖₁ ≤ Γ(re z / 2) / |Γ(z / 2)|`. For real `z` the bound is `1`, the mass of the nonnegative
kernel `G_z`. -/
theorem norm_complexBesselKernelL1_le {z : ℂ} (hz : 0 < z.re) :
    ‖complexBesselKernelL1 (E := E) z‖ ≤ Real.Gamma (z.re / 2) / ‖Gamma (z / 2)‖ := by
  have hs := re_div_two_pos hz
  have hF := mellinConvergent_besselIntegrand (E := E) hs
  rw [complexBesselKernelL1, norm_smul, norm_inv, inv_mul_eq_div]
  gcongr
  calc ‖mellin (besselIntegrand (E := E)) (z / 2)‖
      ≤ ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (z / 2 - 1) • besselIntegrand (E := E) t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ (z.re / 2 - 1) := by
        refine setIntegral_mono_on hF.norm (Real.GammaIntegral_convergent (half_pos hz))
          measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, mul_comm]
        refine (mul_le_mul_of_nonneg_right (norm_besselIntegrand_le t) (by positivity)).trans_eq ?_
        simp
    _ = Real.Gamma (z.re / 2) := (Real.Gamma_eq_integral (half_pos hz)).symm

/-- **The Fourier transform of the Bessel kernel of complex order.** For `re z > 0`,
`𝓕 G_z(ξ) = ⟨ξ⟩ ^ (-z) = (1 + ‖ξ‖²) ^ (-z / 2)`: the kernel `G_z` is the kernel of the Bessel
potential `J^{-z}`. -/
theorem fourier_complexBesselKernel {z : ℂ} (hz : 0 < z.re) (ξ : E) :
    𝓕 (complexBesselKernel z : E → ℂ) ξ = japaneseBracketCpow (-z) ξ := by
  have hs := re_div_two_pos hz
  have hF := mellinConvergent_besselIntegrand (E := E) hs
  -- The Fourier transform at `ξ` is a continuous linear functional on `L¹`; it commutes with the
  -- `L¹`-valued Mellin integral.
  set L : Lp ℂ 1 (volume : Measure E) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ ξ).comp (Real.Lp.fourierTransformCLM E ℂ)
  have hL (f : Lp ℂ 1 (volume : Measure E)) : L f = 𝓕 (f : E → ℂ) ξ := by
    rw [ContinuousLinearMap.comp_apply, Real.Lp.fourierTransformCLM_apply,
      BoundedContinuousFunction.evalCLM_apply, Real.Lp.fourierTransform_apply]
  have hr : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hLF : ∀ t ∈ Ioi (0 : ℝ), L ((t : ℂ) ^ (z / 2 - 1) • besselIntegrand t) =
      (t : ℂ) ^ (z / 2 - 1) * cexp (-(((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * t)) := fun t (ht : 0 < t) ↦ by
    have hτ : 0 < t / (4 * Real.pi ^ 2) := by positivity
    have h : 𝓕 (fun x : E ↦ ((Real.exp (-t) * heatKernel (t / (4 * Real.pi ^ 2)) x : ℝ) : ℂ)) ξ =
        (Real.exp (-t) : ℂ) * 𝓕 (fun x : E ↦ (heatKernel (t / (4 * Real.pi ^ 2)) x : ℂ)) ξ := by
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ofReal_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    rw [map_smul, hL, Real.fourier_congr_ae (coeFn_besselIntegrand ht), smul_eq_mul, h,
      fourier_heatKernel hτ]
    congr 1
    push_cast
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  have hmellin : L (mellin besselIntegrand (z / 2)) =
      ∫ t in Ioi (0 : ℝ), L ((t : ℂ) ^ (z / 2 - 1) • besselIntegrand t) :=
    (L.integral_comp_comm hF).symm
  have harg : ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  -- The Mellin integral is a Gamma integral, which cancels the normalisation `Γ(z/2)⁻¹`.
  have hGamma : L (complexBesselKernelL1 z) = (1 / ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ (z / 2) := by
    rw [complexBesselKernelL1, map_smul, hmellin, setIntegral_congr_fun measurableSet_Ioi hLF,
      integral_cpow_mul_exp_neg_mul_Ioi hs hr, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (Gamma_ne_zero_of_re_pos hs), mul_comm]
  rw [← Real.fourier_congr_ae (coeFn_complexBesselKernelL1 hz), ← hL, hGamma,
    japaneseBracketCpow_def, neg_div, cpow_neg, one_div, inv_cpow _ _ harg]

/-- **The Bessel kernel of complex order is holomorphic in `L¹`** on the half-plane `re z > 0`. -/
theorem differentiableOn_complexBesselKernelL1 :
    DifferentiableOn ℂ (complexBesselKernelL1 (E := E)) {z | 0 < z.re} := by
  intro z (hz : 0 < z.re)
  refine DifferentiableAt.differentiableWithinAt ?_
  have hdiv : Differentiable ℂ fun w : ℂ ↦ w / 2 := by fun_prop
  have hmellin' :
      DifferentiableAt ℂ (mellin (besselIntegrand (E := E))) ((fun w : ℂ ↦ w / 2) z) :=
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos
      (continuousOn_besselIntegrand.locallyIntegrableOn measurableSet_Ioi)
      isBigO_besselIntegrand_atTop isBigO_besselIntegrand_nhdsGT (re_div_two_pos hz)
  have hmellin : DifferentiableAt ℂ (mellin (besselIntegrand (E := E)) ∘ fun w : ℂ ↦ w / 2) z :=
    hmellin'.comp z (hdiv z)
  exact ((differentiable_one_div_Gamma.comp hdiv) z).smul hmellin

section Potential

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The Bessel potential `J^w` on `Lᵖ(E; G)`** for `re w < 0`: convolution with the Bessel
kernel `G_{-w}` of complex order (`TauCeti.complexBesselKernelL1`), for every complex Banach space
`G` and every `1 ≤ p ≤ ∞`. It represents the Fourier multiplier with symbol `⟨ξ⟩ ^ w` on tempered
distributions (`TauCeti.toTemperedDistribution_besselPotentialLp`). For `re w ≥ 0` its value
carries no meaning. -/
def besselPotentialLp (w : ℂ) : Lp G p (volume : Measure E) →L[ℂ] Lp G p (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ).convolutionLpL volume (by rw [inv_one])
    (complexBesselKernelL1 (-w))

/-- The Bessel potential `TauCeti.besselPotentialLp G p w` is the `Lᵖ` convolution operator
`ContinuousLinearMap.convolutionLpL` of the Bessel kernel `G_{-w}` in `L¹`. -/
theorem besselPotentialLp_def (w : ℂ) :
    besselPotentialLp G p (E := E) w =
      (ContinuousLinearMap.lsmul ℂ ℂ).convolutionLpL volume (by rw [inv_one])
        (complexBesselKernelL1 (-w)) :=
  (rfl)

variable {G p}

/-- For `re w < 0`, `J^w f` is represented by the convolution `G_{-w} ⋆ f` of the Bessel kernel of
complex order `-w` with `f`. -/
theorem coeFn_besselPotentialLp {w : ℂ} (hw : w.re < 0) (f : Lp G p (volume : Measure E)) :
    ⇑(besselPotentialLp G p w f) =ᵐ[volume]
      complexBesselKernel (-w) ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : E → G) := by
  rw [← convolution_congr _ (coeFn_complexBesselKernelL1 (by simpa using hw)) .rfl]
  exact ContinuousLinearMap.coeFn_convolutionLpL _ _ _ f

/-- **The Bessel potential of complex order on `Lᵖ(E; G)`.** For `re w < 0` and `f ∈ Lᵖ(E; G)`,
`1 ≤ p ≤ ∞`, the tempered distribution `T f` of the Fourier multiplier `T` with symbol `⟨ξ⟩ ^ w`
is the `Lᵖ` function `TauCeti.besselPotentialLp G p w f`. -/
@[simp]
theorem toTemperedDistribution_besselPotentialLp [CompleteSpace G] {w : ℂ} (hw : w.re < 0)
    (f : Lp G p (volume : Measure E)) :
    ((besselPotentialLp G p w f : Lp G p (volume : Measure E)) : 𝓢'(E, G)) =
      TemperedDistribution.fourierMultiplierCLM G (japaneseBracketCpow w) (f : 𝓢'(E, G)) := by
  have hz : 0 < (-w).re := by simpa using hw
  have hK := coeFn_besselPotentialLp hw f
  obtain ⟨u, hu, huK, -⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
      (integrable_complexBesselKernel hz) (hasTemperateGrowth_japaneseBracketCpow w)
      (funext fun ξ ↦ by rw [fourier_complexBesselKernel hz, neg_neg]) f (q := p)
      (Lp.eLpNorm_ne_top (besselPotentialLp G p w f)) (eLpNorm_congr_ae hK).symm.le
  rw [hu]
  exact congrArg _ (Lp.ext (hK.trans huK.symm))

/-- **The orders of Bessel potentials add on `Lᵖ(E; G)`**: `J^w (J^v f) = J^(v + w) f` for
`re v < 0` and `re w < 0`. -/
@[simp]
theorem besselPotentialLp_besselPotentialLp_apply [CompleteSpace G] {v w : ℂ} (hv : v.re < 0)
    (hw : w.re < 0) (f : Lp G p (volume : Measure E)) :
    besselPotentialLp G p w (besselPotentialLp G p v f) = besselPotentialLp G p (v + w) f := by
  refine Lp.toTemperedDistribution_injective ?_
  simp only [toTemperedDistribution_besselPotentialLp hw,
    toTemperedDistribution_besselPotentialLp hv,
    toTemperedDistribution_besselPotentialLp (show (v + w).re < 0 by rw [add_re]; linarith),
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply
      (hasTemperateGrowth_japaneseBracketCpow v) (hasTemperateGrowth_japaneseBracketCpow w)]
  congr 2
  funext ξ
  rw [Pi.mul_apply, japaneseBracketCpow_add]

/-- **The orders of Bessel potentials add on `Lᵖ(E; G)`**: `J^w ∘ J^v = J^(v + w)` for `re v < 0`
and `re w < 0`. -/
theorem besselPotentialLp_comp_besselPotentialLp [CompleteSpace G] {v w : ℂ} (hv : v.re < 0)
    (hw : w.re < 0) :
    besselPotentialLp G p (E := E) w ∘L besselPotentialLp G p v = besselPotentialLp G p (v + w) :=
  ContinuousLinearMap.ext (besselPotentialLp_besselPotentialLp_apply hv hw)

/-- At a negative real order `-δ`, the Bessel potential `TauCeti.besselPotentialLp G p (-δ)` is
Mathlib's Bessel potential `J^{-δ}` on the tempered distribution of an `Lᵖ` function. -/
theorem toTemperedDistribution_besselPotentialLp_ofReal [CompleteSpace G] {δ : ℝ} (hδ : 0 < δ)
    (f : Lp G p (volume : Measure E)) :
    ((besselPotentialLp G p (-δ : ℝ) f : Lp G p (volume : Measure E)) : 𝓢'(E, G)) =
      TemperedDistribution.besselPotential E G (-δ) (f : 𝓢'(E, G)) := by
  rw [toTemperedDistribution_besselPotentialLp (by simpa using hδ),
    TemperedDistribution.besselPotential]
  congr 2
  exact funext (japaneseBracketCpow_ofReal (-δ))

/-- **The norm of the Bessel potential of complex order on `Lᵖ(E; G)`.** For `re w < 0`,
`‖J^w‖ ≤ Γ(-re w / 2) / |Γ(-w / 2)|`; for real `w` the bound is `1`. -/
theorem norm_besselPotentialLp_le {w : ℂ} (hw : w.re < 0) :
    ‖besselPotentialLp G p (E := E) w‖ ≤ Real.Gamma (-w.re / 2) / ‖Gamma (-w / 2)‖ := by
  have hz : 0 < (-w).re := by simpa using hw
  have hk := norm_complexBesselKernelL1_le (E := E) hz
  rw [neg_re] at hk
  refine ContinuousLinearMap.opNorm_le_bound _ (hk.trans' (norm_nonneg _)) fun f ↦ ?_
  refine (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ _ _ f).trans ?_
  gcongr
  exact (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.opNorm_lsmul_le).trans hk

/-- **The Bessel potentials form a holomorphic family on `Lᵖ(E; G)`**: `w ↦ J^w` is holomorphic in
operator norm on the half-plane `re w < 0`, for every complex Banach space `G` and every
`1 ≤ p ≤ ∞`. -/
theorem differentiableOn_besselPotentialLp :
    DifferentiableOn ℂ (besselPotentialLp G p (E := E)) {w | w.re < 0} := by
  have hneg : MapsTo (fun w : ℂ ↦ -w) {w | w.re < 0} {z | 0 < z.re} := fun w hw ↦ by
    simpa using hw
  refine DifferentiableOn.congr ?_ fun w _ ↦ besselPotentialLp_def G p w
  exact ((ContinuousLinearMap.lsmul ℂ ℂ).convolutionLpL volume (by rw [inv_one])).differentiable
    |>.comp_differentiableOn
      (differentiableOn_complexBesselKernelL1.comp (differentiableOn_neg _) hneg)

end Potential

end TauCeti
