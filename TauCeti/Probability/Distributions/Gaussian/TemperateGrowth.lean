/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Concentration.Poincare.Gaussian.ContDiff
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Gaussian calculus for functions of temperate growth

A function of temperate growth is smooth, and it and all its derivatives grow at most polynomially.
Such functions have all moments under a Gaussian measure, so the identities of Gaussian calculus
hold for them without integrability hypotheses, and the class is stable under sums, products,
composition and directional derivatives. This file records three facts for a function `f` of
temperate growth:

* `Function.HasTemperateGrowth.memLp_of_isGaussian`: `f` belongs to `Lᵖ(μ)` for every Gaussian
  measure `μ` and every finite `p`;
* `Function.HasTemperateGrowth.integral_smul_pi_gaussianReal_eq_integral_fderiv`: Gaussian
  integration by parts, `E[Xᵢ f(X)] = E[∂ᵢf(X)]` for independent standard Gaussian coordinates;
* `Function.HasTemperateGrowth.variance_pi_gaussianReal_le`: the Gaussian Poincaré inequality,
  `Var f(X) ≤ ∑ᵢ E[(∂ᵢf(X))²]`.

## References

* V. I. Bogachev, *Gaussian Measures*, Mathematical Surveys and Monographs 62, AMS (1998), §1.6.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Function.HasTemperateGrowth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E] {f : E → F}

/-- A function of temperate growth has finite moments of every order under a Gaussian measure. -/
theorem memLp_of_isGaussian (hf : f.HasTemperateGrowth) (μ : Measure E) [IsGaussian μ] {p : ℝ≥0∞}
    (hp : p ≠ ∞) : MemLp f p μ := by
  obtain ⟨k, C, hC⟩ := hf.2 0
  exact IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le
    hf.1.continuous.aestronglyMeasurable (by simpa using hC) hp

/-- A function of temperate growth is integrable under a Gaussian measure. -/
theorem integrable_of_isGaussian (hf : f.HasTemperateGrowth) (μ : Measure E) [IsGaussian μ] :
    Integrable f μ :=
  memLp_one_iff_integrable.1 (hf.memLp_of_isGaussian μ ENNReal.one_ne_top)

end IsGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gaussian integration by parts** for a function `f` of temperate growth: if `X` has
independent standard Gaussian coordinates then `E[Xᵢ f(X)] = E[∂ᵢf(X)]`. -/
theorem integral_smul_pi_gaussianReal_eq_integral_fderiv {f : (ι → ℝ) → F}
    (hf : f.HasTemperateGrowth) (i : ι) :
    ∫ x, x i • f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, _root_.fderiv ℝ f x (Pi.single i 1) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hd (x : ι → ℝ) : DifferentiableAt ℝ f x := hf.1.differentiable (by simp) x
  have hline (x : ι → ℝ) : lineDeriv ℝ f x (Pi.single i 1) = _root_.fderiv ℝ f x (Pi.single i 1) :=
    (hd x).lineDeriv_eq_fderiv
  have hcoord : (fun x : ι → ℝ ↦ x i).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasTemperateGrowth
  have hxf : Integrable (fun x : ι → ℝ ↦ x i • f x) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    (hcoord.smul hf).integrable_of_isGaussian _
  have hdf := (hf.fderiv_apply (Pi.single i 1)).integrable_of_isGaussian
    (Measure.pi fun _ ↦ gaussianReal 0 1)
  have h := TauCeti.Probability.integral_apply_sub_smul_eq_smul_integral_lineDeriv_pi_gaussianReal
    (fun _ ↦ 0) (fun _ ↦ 1) i (fun x ↦ (hd x).lineDifferentiableAt)
    (by simpa using hxf) (by simpa only [hline] using hdf)
  simpa only [sub_zero, NNReal.coe_one, one_smul, hline] using h

/-- **The Gaussian Poincaré inequality** for a function `f` of temperate growth: if `X` has
independent standard Gaussian coordinates then `Var f(X) ≤ ∑ᵢ E[(∂ᵢf(X))²]`. -/
theorem variance_pi_gaussianReal_le {f : (ι → ℝ) → ℝ} (hf : f.HasTemperateGrowth) :
    Var[f; Measure.pi fun _ : ι ↦ gaussianReal 0 1] ≤
      ∑ i, ∫ x, _root_.fderiv ℝ f x (Pi.single i 1) ^ 2
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ), ∀ x, e x = x.ofLp :=
    ⟨EuclideanSpace.equiv ι ℝ, fun _ ↦ rfl⟩
  have hfe : (f ∘ e).HasTemperateGrowth := hf.comp e.toContinuousLinearMap.hasTemperateGrowth
  have hd (x : ι → ℝ) : ‖_root_.fderiv ℝ (f ∘ e) (WithLp.toLp 2 x)‖ ^ 2 =
      ∑ i, _root_.fderiv ℝ f x (Pi.single i 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq_sum_apply_single_sq,
      fderiv_comp _ (hf.1.differentiable (by simp) _) e.differentiableAt, e.fderiv]
    simp [he]
  obtain ⟨m, C, hC⟩ := hfe.fderiv.2 0
  have hP := (hfe.1.of_le (by simp)).variance_le_integral_norm_fderiv_sq_stdGaussian
    ⟨C, m, by simpa using hC⟩
  have hc : Continuous (f ∘ e) := hfe.1.continuous
  have hc' : Continuous (_root_.fderiv ℝ (f ∘ e)) := hfe.fderiv.1.continuous
  rw [← map_pi_eq_stdGaussian, variance_map hc.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at hP
  have hint (i : ι) : Integrable (fun x ↦ _root_.fderiv ℝ f x (Pi.single i 1) ^ 2) γ :=
    ((hf.fderiv_apply (Pi.single i 1)).pow 2).integrable_of_isGaussian γ
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  simp only [hd] at hP
  simpa only [Function.comp_def, he] using hP

end Function.HasTemperateGrowth
