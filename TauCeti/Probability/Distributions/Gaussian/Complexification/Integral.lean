/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Operator
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean-zero domains in Gaussian complexification

A Bochner-integrable function with values in a Gaussian complexification has integral zero
exactly when the integrals of both real coordinates vanish. Consequently, on a set of finite
measure, the Gaussian complexification of the kernel of the real `Lᵖ` set integral is the
kernel of the complex `Lᵖ` set integral. Taking the set to be the whole space identifies the
closed mean-zero domain on a finite measure space.

This allows `ContinuousLinearMap.gaussianComplexify` to act on mean-zero functions: its
domain is precisely the complex mean-zero subspace, and its operator norm is the norm of the
original real operator by `ContinuousLinearMap.norm_gaussianComplexify`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 2.1 (complexification of operators on Bochner spaces).
-/

public noncomputable section

open MeasureTheory TauCeti
open TauCeti.GaussianComplexification
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace S] {μ : Measure S}

namespace MeasureTheory.Integrable

/-- An integrable Gaussian-complexified function has integral zero if and only if both
coordinate integrals vanish. The measure need not be finite. -/
theorem integral_gaussianComplexification_eq_zero_iff
    {f : S → GaussianComplexification p X} (hf : Integrable f μ) :
    (∫ s, f s ∂μ) = 0 ↔
      (∫ s, reCLM (f s) ∂μ) = 0 ∧ (∫ s, imCLM (f s) ∂μ) = 0 := by
  rw [reCLM.integral_comp_comm hf, imCLM.integral_comp_comm hf]
  constructor
  · intro h
    simp [h]
  · rintro ⟨hr, hi⟩
    exact GaussianComplexification.ext (hr.trans (map_zero _).symm)
      (hi.trans (map_zero _).symm)

end MeasureTheory.Integrable

namespace MeasureTheory.Measure

/-- On any set of finite measure, Gaussian complexification commutes with taking the kernel
of the `Lᵖ` set integral. In particular this identifies the complex mean-zero subspace on a
finite measure space, by taking `s = Set.univ`. Both kernels are closed. -/
theorem gaussianLp_ker_setIntegralLp (μ : Measure S) (s : Set S) (hs : μ s < ∞) :
    (Set.setIntegralLp (F := X) (p := p) (μ := μ) (𝕜 := ℝ) s hs).ker.gaussianLp =
      (Set.setIntegralLp (F := GaussianComplexification p X) (p := p) (μ := μ)
        (𝕜 := ℂ) s hs).ker := by
  ext f
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs.ne
  have hf : IntegrableOn (f : S → GaussianComplexification p X) s μ :=
    ((Lp.memLp f).restrict s).integrable (Fact.out : 1 ≤ p)
  simp only [Submodule.mem_gaussianLp, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Set.setIntegralLp_apply, Lp.gaussianComplexificationEquiv_re,
    Lp.gaussianComplexificationEquiv_im]
  rw [integral_congr_ae (ae_restrict_of_ae (reCLM.coeFn_compLp f)),
    integral_congr_ae (ae_restrict_of_ae (imCLM.coeFn_compLp f))]
  exact hf.integral_gaussianComplexification_eq_zero_iff.symm

end MeasureTheory.Measure
