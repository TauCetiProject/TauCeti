/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Dispersive
public import TauCeti.Analysis.PDE.Schrodinger.TemperedDistribution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Young

/-!
# The Schrödinger propagator from `L¹` to `L^∞`

On a finite-dimensional real inner product space `E` of dimension `n`, the Schrödinger propagator
`S(t) = exp(itΔ)` is, for `t ≠ 0`, convolution with the kernel
`K_t(x) = (4πit)^(-n/2) exp(i ‖x‖² / (4t))` (`TauCeti.schrodingerKernel`), whose modulus is the
constant `(4π|t|)^(-n/2)`. The kernel representation and the dispersive estimate
`‖S(t) f‖_∞ ≤ (4π|t|)^(-n/2) ‖f‖₁` are proved in `TauCeti.Analysis.PDE.Schrodinger.Dispersive` for
the `L²` functions which are also integrable, the data on which the `L²` propagator acts. This file
extends the estimate to all of `L¹` as a bounded operator.

The convolution `K_t ⋆ f`, `x ↦ ∫ K_t(x - y) f(y) dy`, is defined at every point for every
integrable `f`, and it is a continuous function bounded by `(4π|t|)^(-n/2) ‖f‖₁`
(`TauCeti.continuous_integral_schrodingerKernel_smul`,
`TauCeti.norm_integral_schrodingerKernel_smul_le`). The kernel lies in `L^∞`
(`TauCeti.memLp_top_schrodingerKernel`), so Young's inequality for the exponents `∞`, `1`, `∞`
(`ContinuousLinearMap.convolutionLpL`) gives the bounded operator

`TauCeti.schrodingerPropagatorL1 F t : L¹(E, F) →L[ℂ] L^∞(E, F)`, `f ↦ K_t ⋆ f`,

of norm at most `(4π|t|)^(-n/2)` (`TauCeti.norm_schrodingerPropagatorL1_le`). For `t ≠ 0` it is the
Schrödinger propagator on `L¹`:

* on the integrable `L²` functions it agrees almost everywhere with the unitary propagator
  `TauCeti.schrodingerPropagator` (`TauCeti.schrodingerPropagatorL1_ae_eq_schrodingerPropagator`);
* on every `f ∈ L¹` it agrees with the propagator `TemperedDistribution.schrodingerPropagator` on
  tempered distributions: the tempered distribution `S(t) f` is the bounded function `K_t ⋆ f`
  (`TemperedDistribution.schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1`).

So for every integrable `f` and `t ≠ 0` the solution `S(t) f` of the free Schrödinger equation
with initial value `f`, a priori only a tempered distribution, is a bounded continuous function, and
`‖S(t) f‖_∞ ≤ (4π|t|)^(-n/2) ‖f‖₁`.

## The argument

The kernel is continuous and of constant modulus, so dominated convergence makes `K_t ⋆ f`
continuous and the triangle inequality bounds it. The two operators `L¹ → 𝓢'`,
`f ↦ S(t) f` and `f ↦ K_t ⋆ f`, are continuous, and they agree on Schwartz functions, which lie in
`L¹ ∩ L²`, by the kernel representation of the `L²` propagator
(`TauCeti.schrodingerPropagator_ae_eq_integral`). Schwartz functions are dense in `L¹`
(`SchwartzMap.denseRange_toLpCLM`), so the two operators agree.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2.
-/

public section

noncomputable section

open MeasureTheory Complex Real
open scoped SchwartzMap ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The convolution with the Schrödinger kernel -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For integrable `f`, the convolution `x ↦ ∫ K_t(x - y) f(y) dy` is continuous. -/
theorem continuous_integral_schrodingerKernel_smul (t : ℝ) {f : E → F} (hf : Integrable f) :
    Continuous fun x ↦ ∫ y, schrodingerKernel t (x - y) • f y := by
  -- The integral is the convolution `f ⋆ K_t` along `(c, v) ↦ c • v`.
  refine (BddAbove.continuous_convolution_right_of_integrable
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).flip
    ⟨_, Set.forall_mem_range.2 fun x ↦ (norm_schrodingerKernel t x).le⟩ hf
    (continuous_schrodingerKernel t)).congr fun x ↦ ?_
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-- The Schrödinger kernel `K_t` is essentially bounded. -/
theorem memLp_top_schrodingerKernel (t : ℝ) : MemLp (schrodingerKernel (E := E) t) ∞ volume :=
  memLp_top_of_bound (continuous_schrodingerKernel t).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x ↦ (norm_schrodingerKernel t x).le)

variable (F) in
/-- **The Schrödinger propagator from `L¹` to `L^∞`**: convolution with the kernel
`K_t(x) = (4πit)^(-n/2) exp(i ‖x‖² / (4t))`, `f ↦ (x ↦ ∫ K_t(x - y) f(y) dy)`, of norm at most
`(4π|t|)^(-n/2)` (`TauCeti.norm_schrodingerPropagatorL1_le`). It is the Young operator
`ContinuousLinearMap.convolutionLpL` for the exponents `r = ∞`, `p = 1`, `q = ∞`, applied to the
class of `K_t` in `L^∞`. For `t ≠ 0` and complete `F` this is the propagator `S(t) = exp(itΔ)` on
`L¹`
(`TemperedDistribution.schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1`).
At `t = 0`, where the propagator is the identity and has no such extension, it is a junk value. It
is also zero for incomplete `F`, where every Bochner integral vanishes, as
`MeasureTheory.convolution` does. -/
def schrodingerPropagatorL1 (t : ℝ) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).convolutionLpL volume
    (by simp : (∞⁻¹ + 1⁻¹ : ℝ≥0∞) = 1 + ∞⁻¹) ((memLp_top_schrodingerKernel t).toLp _)

/-- `S(t) f` is the convolution `x ↦ ∫ K_t(x - y) f(y) dy` almost everywhere. -/
theorem schrodingerPropagatorL1_ae_eq_integral (t : ℝ) (f : Lp F 1 (volume : Measure E)) :
    schrodingerPropagatorL1 F t f =ᵐ[volume] fun x ↦ ∫ y, schrodingerKernel t (x - y) • f y := by
  refine (ContinuousLinearMap.coeFn_convolutionLpL _ _ _ f).trans (.of_forall fun x ↦ ?_)
  rw [convolution_congr _ (memLp_top_schrodingerKernel t).coeFn_toLp .rfl, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- **The dispersive estimate on `L¹`**: the propagator `S(t)` from `L¹` to `L^∞` has norm at most
`(4π|t|)^(-n/2)`. -/
theorem norm_schrodingerPropagatorL1_le (t : ℝ) :
    ‖schrodingerPropagatorL1 (E := E) F t‖ ≤ (4 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ _ _ f).trans ?_
  gcongr
  refine (mul_le_mul ContinuousLinearMap.opNorm_lsmul_le
    (Lp.norm_le_of_ae_bound_top (by positivity) ?_) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)
  filter_upwards [(memLp_top_schrodingerKernel t).coeFn_toLp] with x hx
  rw [hx, norm_schrodingerKernel]

/-- **The dispersive estimate on `L¹`**: `‖S(t) f‖_∞ ≤ (4π|t|)^(-n/2) ‖f‖₁` for every `f ∈ L¹`. -/
theorem norm_schrodingerPropagatorL1_apply_le (t : ℝ) (f : Lp F 1 (volume : Measure E)) :
    ‖schrodingerPropagatorL1 F t f‖ ≤ (4 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖f‖ :=
  (schrodingerPropagatorL1 F t).le_of_opNorm_le (norm_schrodingerPropagatorL1_le t) f

end NormedSpace

/-! ### Agreement with the propagator on `L²` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Agreement with the `L²` propagator.** For `t ≠ 0`, on a function lying both in `L¹` and in
`L²`, the propagator from `L¹` to `L^∞` agrees almost everywhere with the unitary propagator
`TauCeti.schrodingerPropagator` on `L²`. -/
theorem schrodingerPropagatorL1_ae_eq_schrodingerPropagator {t : ℝ} (ht : t ≠ 0)
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    schrodingerPropagatorL1 F t f =ᵐ[volume] schrodingerPropagator F t g := by
  have hg : Integrable g := (L1.integrable_coeFn f).congr hfg
  filter_upwards [schrodingerPropagatorL1_ae_eq_integral t f,
    schrodingerPropagator_ae_eq_integral ht g hg] with x h₁ h₂
  rw [h₁, h₂]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

end InnerProductSpace

end TauCeti

namespace TemperedDistribution

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The Schrödinger propagator of an integrable function.** For `t ≠ 0` and `f ∈ L¹(E, F)`, the
tempered distribution `S(t) f` is the essentially bounded function
`TauCeti.schrodingerPropagatorL1 F t f`, the convolution of `f` with the Schrödinger kernel. -/
theorem schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1 {t : ℝ}
    (ht : t ≠ 0) (f : Lp F 1 (volume : Measure E)) :
    schrodingerPropagator E F t (f : 𝓢'(E, F)) =
      (TauCeti.schrodingerPropagatorL1 F t f : 𝓢'(E, F)) := by
  -- Both sides are continuous in `f ∈ L¹`, and Schwartz functions are dense in `L¹`.
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := F) (p := 1) (μ := volume)
    ENNReal.one_ne_top
  refine congrFun (hdense.equalizer
    ((schrodingerPropagator E F t).continuous.comp
      (Lp.toTemperedDistributionCLM F volume 1).continuous)
    ((Lp.toTemperedDistributionCLM F volume ∞).continuous.comp
      (schrodingerPropagatorL1 F t).continuous) ?_) f
  -- On a Schwartz function `φ`, both sides are the `L²` propagator of `φ`.
  funext φ
  have h₁₂ : (φ.toLp 1 : E → F) =ᵐ[volume] φ.toLp 2 :=
    (φ.coeFn_toLp one_ne_zero volume).trans (φ.coeFn_toLp two_ne_zero volume).symm
  simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, Lp.toTemperedDistributionCLM_apply]
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 h₁₂,
    schrodingerPropagator_toTemperedDistribution,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  exact (schrodingerPropagatorL1_ae_eq_schrodingerPropagator ht h₁₂).symm

end TemperedDistribution
