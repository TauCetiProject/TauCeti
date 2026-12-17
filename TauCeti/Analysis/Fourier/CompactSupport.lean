/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Analysis.Fourier.IntegrableUniqueness

/-!
# The Fourier transform of a compactly supported function

The Fourier transform of an integrable function `f` with compact support extends to an entire
function: the exponential `e^{-2πi⟪x, ξ⟫}` may be evaluated at complex frequencies, and on the
compact support of `f` it is bounded locally uniformly in the frequency, so one may differentiate
under the integral sign. The natural complex frequency space of a real normed space `V` is the
space `V →L[ℝ] ℂ` of complex-valued real-linear functionals, on which the extension is
`ζ ↦ ∫ e^{-2πi ζ(x)} f(x) dx`. For `V = ℝⁿ` this is a function on `ℂⁿ`.

By the identity theorem on complex lines, the Fourier transform of such an `f` cannot vanish on a
nonempty open set unless `f = 0` almost everywhere. In particular, in positive dimension a nonzero
integrable function and its Fourier transform are not both compactly supported.

## Main results

* `TauCeti.differentiable_integral_cexp_apply_smul_of_hasCompactSupport`: for `f` integrable with
  compact support and a continuous family `Φ` of complex-linear functionals,
  `ζ ↦ ∫ e^{Φ x ζ} f(x) dμ` is complex differentiable.
* `MeasureTheory.Integrable.differentiable_integral_cexp_smul_of_hasCompactSupport`: for `f`
  integrable with compact support, `ζ ↦ ∫ e^{-2πi ζ(x)} f(x) dμ` is complex differentiable on
  `V →L[ℝ] ℂ`; at the real functional `x ↦ ⟪ξ, x⟫` it takes the value `𝓕 f ξ`
  (`TauCeti.integral_cexp_innerSL_smul_eq_fourier`).
* `TauCeti.exists_differentiable_fourier_of_hasCompactSupport`: the Fourier transform of such a
  function on `ℝⁿ` is the restriction of an entire function on `ℂⁿ`.
* `MeasureTheory.Integrable.ae_eq_zero_of_fourier_eventuallyEq_zero`: an integrable function with
  compact support whose Fourier transform vanishes near one point is zero almost everywhere.
* `TauCeti.ae_eq_zero_of_hasCompactSupport_fourier`: in positive dimension, an integrable function
  is zero almost everywhere if it and its Fourier transform have compact support.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Theorem 2.3.21, p. 129 (the entire
  extension, for compactly supported distributions).
* E. M. Stein and R. Shakarchi, *Fourier Analysis: An Introduction*, Chapter 5, Exercise 21, p. 167
  (the support theorem, for continuous functions on `ℝ`).
* The statements and the plan of the proofs are adapted from B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), file `SFIT/Fourier/PaleyWiener.lean`.
-/

public section

open MeasureTheory Filter Topology
open scoped FourierTransform Real RealInnerProductSpace

namespace TauCeti

section Entire

variable {V E : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

/-- **An exponential integral over a compact set is entire.** If `f` is integrable with compact
support and `x ↦ Φ x` is a continuous family of complex-linear functionals on `W`, then
`ζ ↦ ∫ e^{Φ x ζ} f(x) dμ` is complex differentiable on `W`. -/
theorem differentiable_integral_cexp_apply_smul_of_hasCompactSupport {X W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {μ : Measure X} {Φ : X → StrongDual ℂ W} {f : X → E} (hΦ : Continuous Φ)
    (hf : Integrable f μ) (hc : HasCompactSupport f) :
    Differentiable ℂ fun ζ : W ↦ ∫ x, Complex.exp (Φ x ζ) • f x ∂μ := by
  obtain ⟨K, hK⟩ := hc.isCompact.exists_bound_of_continuousOn hΦ.continuousOn
  have hs := (isClosed_tsupport f).measurableSet
  intro ζ
  have h := hasFDerivAt_integral_exp_apply_smul
    (hΦ.continuousOn.aestronglyMeasurable_of_isCompact hc.isCompact hs)
    ((ae_restrict_iff' hs).2 (ae_of_all μ hK)) hf.integrableOn ζ
  refine h.differentiableAt.congr_of_eventuallyEq (.of_forall fun η ↦ ?_)
  beta_reduce
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, smul_zero], Complex.exp_eq_exp_ℂ]

/-- **The entire extension of the Fourier transform.** If `f` is integrable with compact support
on a real normed space `V`, then `ζ ↦ ∫ e^{-2πi ζ(x)} f(x) dμ` is complex differentiable on the
space of real-linear functionals `ζ : V → ℂ`. -/
theorem _root_.MeasureTheory.Integrable.differentiable_integral_cexp_smul_of_hasCompactSupport
    [NormedSpace ℝ V] {μ : Measure V} (hf : Integrable f μ) (hc : HasCompactSupport f) :
    Differentiable ℂ fun ζ : V →L[ℝ] ℂ ↦ ∫ x, Complex.exp (-2 * π * Complex.I * ζ x) • f x ∂μ := by
  -- Evaluation `x ↦ (ζ ↦ ζ x)`, linear over `ℝ` in `x` and over `ℂ` in `ζ`.
  let ev : V →SL[Complex.ofRealHom] StrongDual ℂ (V →L[ℝ] ℂ) := LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ _ _ (fun x ζ ↦ ζ x) (by simp) (by simp) (by simp) (by simp)) 1
    fun x ζ ↦ by simpa [mul_comm] using ζ.le_opNorm x
  simpa [ev] using differentiable_integral_cexp_apply_smul_of_hasCompactSupport
    (Φ := fun x ↦ (-2 * π * Complex.I) • ev x) (by fun_prop) hf hc

/-- At the real functional `x ↦ ⟪ξ, x⟫`, the extension `ζ ↦ ∫ e^{-2πi ζ(x)} f(x) dx` of the
Fourier transform takes the value `𝓕 f ξ`. -/
theorem integral_cexp_innerSL_smul_eq_fourier [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V → E) (ξ : V) :
    ∫ x, Complex.exp (-2 * π * Complex.I * (Complex.ofRealCLM ∘L innerSL ℝ ξ) x) • f x =
      𝓕 f ξ := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  congr 2
  simp [real_inner_comm x ξ]
  ring

variable {ι : Type*} [Fintype ι]

/-- **The entire extension of the Fourier transform on `ℝⁿ`.** The Fourier transform of an
integrable function with compact support on `ℝⁿ` is the restriction of an entire function on `ℂⁿ`.
-/
theorem exists_differentiable_fourier_of_hasCompactSupport {f : EuclideanSpace ℝ ι → E}
    (hf : Integrable f) (hc : HasCompactSupport f) :
    ∃ U : (ι → ℂ) → E, Differentiable ℂ U ∧
      ∀ ξ : EuclideanSpace ℝ ι, U (fun i ↦ (ξ i : ℂ)) = 𝓕 f ξ := by
  -- `L ζ` is the functional `x ↦ ∑ i, x i * ζ i`.
  let L : (ι → ℂ) →L[ℂ] EuclideanSpace ℝ ι →L[ℝ] ℂ := ∑ i,
    (ContinuousLinearMap.proj i).smulRight (Complex.ofRealCLM ∘L EuclideanSpace.proj i)
  refine ⟨_, (hf.differentiable_integral_cexp_smul_of_hasCompactSupport hc).comp
    L.differentiable, fun ξ ↦ ?_⟩
  have hL : L (fun i ↦ (ξ i : ℂ)) = Complex.ofRealCLM ∘L innerSL ℝ ξ := by
    ext x
    simp [L, PiLp.inner_apply, mul_comm]
  rw [Function.comp_apply, hL, integral_cexp_innerSL_smul_eq_fourier]

end Entire

section Support

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : V → E}

/-- **The Fourier transform of a compactly supported function does not vanish on an open set.** If
`f` is integrable with compact support and `𝓕 f` vanishes in a neighbourhood of one point, then
`f = 0` almost everywhere. -/
theorem _root_.MeasureTheory.Integrable.ae_eq_zero_of_fourier_eventuallyEq_zero
    (hf : Integrable f) (hc : HasCompactSupport f) {ξ₀ : V} (h : 𝓕 f =ᶠ[𝓝 ξ₀] 0) :
    f =ᵐ[volume] 0 := by
  refine hf.ae_eq_zero_of_fourier_eq_zero (funext fun ξ ↦ ?_)
  -- `U` is the entire extension of `𝓕 f` restricted to the complex line through `ξ₀` and `ξ`.
  let L (η : V) : V →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ η
  let U (z : ℂ) : E := ∫ x, Complex.exp (-2 * π * Complex.I * (L ξ₀ + z • L (ξ - ξ₀)) x) • f x
  have hU : Differentiable ℂ U :=
    (hf.differentiable_integral_cexp_smul_of_hasCompactSupport hc).comp (by fun_prop)
  have hUf (t : ℝ) : U t = 𝓕 f (ξ₀ + t • (ξ - ξ₀)) := by
    have hLt : L ξ₀ + (t : ℂ) • L (ξ - ξ₀) = L (ξ₀ + t • (ξ - ξ₀)) := by
      ext x
      simp [L]
    simp only [U]
    rw [hLt]
    exact integral_cexp_innerSL_smul_eq_fourier f _
  have hline : Tendsto (fun t : ℝ ↦ ξ₀ + t • (ξ - ξ₀)) (𝓝 0) (𝓝 ξ₀) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hreal : ∀ᶠ t : ℝ in 𝓝[≠] 0, U t = 0 :=
    ((hline.eventually h).filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ (hUf t).trans ht
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (x := (0 : ℝ)) (s := {0}ᶜ) (t := {0}ᶜ) fun t ht ↦ by simpa using ht
  have hU0 : U = 0 := AnalyticOnNhd.eq_of_frequently_eq (fun z _ ↦ hU.analyticAt z)
    (fun _ _ ↦ analyticAt_const) (hmap.frequently hreal.frequently)
  simpa [hU0] using (hUf 1).symm

/-- **A function and its Fourier transform are not both compactly supported.** In positive
dimension, an integrable function `f` such that `f` and `𝓕 f` have compact support vanishes almost
everywhere. -/
theorem ae_eq_zero_of_hasCompactSupport_fourier [Nontrivial V] (hf : Integrable f)
    (hc : HasCompactSupport f) (hc' : HasCompactSupport (𝓕 f)) : f =ᵐ[volume] 0 := by
  obtain ⟨ξ₀, hξ₀⟩ := (Set.ne_univ_iff_exists_notMem _).1 hc'.isCompact.ne_univ
  exact hf.ae_eq_zero_of_fourier_eventuallyEq_zero hc (notMem_tsupport_iff_eventuallyEq.1 hξ₀)

end Support

end TauCeti
