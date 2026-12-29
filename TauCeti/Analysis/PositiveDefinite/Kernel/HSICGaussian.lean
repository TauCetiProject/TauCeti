/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.Gaussian
public import TauCeti.Analysis.PositiveDefinite.Kernel.HSIC
import TauCeti.Probability.Moments.LaplaceDeterminacy.InnerProduct

/-!
# HSIC with Gaussian kernels characterizes independence

For Gaussian kernels `exp (-c₁ ‖x - x'‖²)` and `exp (-c₂ ‖y - y'‖²)` with `c₁, c₂ > 0` on two
second-countable real inner product spaces, the Hilbert–Schmidt independence criterion of a finite
measure `ρ` on the product vanishes exactly when `ρ` is the product of its marginals. In terms of
random variables, the HSIC of the joint law of `U` and `V` vanishes exactly when `U` and `V` are
independent.

The reason is that a finite measure on `E × F` is determined by its integrals against the products
of a Gaussian in `x` and a Gaussian in `y`
(`MeasureTheory.Measure.ext_prod_of_integral_exp_neg_mul_norm_sub_sq_eq`). The two widths need not
be equal.

## Main results

* `TauCeti.kernelMeanEmbedding_kronecker_exp_neg_mul_sq_norm_inj`: the mean embedding of the
  product of two Gaussian kernels is injective on finite measures.
* `TauCeti.hsic_exp_neg_mul_sq_norm_eq_zero_iff`, `TauCeti.hsic_gaussianKernel_eq_zero_iff`: HSIC
  with Gaussian kernels vanishes exactly for the product of the marginals.
* `TauCeti.indepFun_iff_hsic_gaussianKernel_eq_zero`: the form for random variables.

## References

* A. Gretton, O. Bousquet, A. Smola and B. Schölkopf, *Measuring statistical dependence with
  Hilbert–Schmidt norms*, Algorithmic Learning Theory 2005, 63--77.
* Z. Szabó and B. K. Sriperumbudur, *Characteristic and universal tensor product kernels*,
  J. Mach. Learn. Res. 18 (2018), no. 233, 1--29.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {c₁ c₂ : ℝ}

namespace TauCeti

/-- For `c₁, c₂ > 0`, the product of the Gaussian kernels `exp (-c₁ ‖x - x'‖²)` and
`exp (-c₂ ‖y - y'‖²)` has an injective mean embedding on finite measures. -/
theorem kernelMeanEmbedding_kronecker_exp_neg_mul_sq_norm_inj {ρ ρ' : Measure (E × F)}
    [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ((posSemidef_exp_neg_mul_sq_norm (V := E) hc₁.le).kronecker
        (posSemidef_exp_neg_mul_sq_norm (V := F) hc₂.le)).kernelMeanEmbedding ρ =
      ((posSemidef_exp_neg_mul_sq_norm (V := E) hc₁.le).kronecker
        (posSemidef_exp_neg_mul_sq_norm (V := F) hc₂.le)).kernelMeanEmbedding ρ' ↔ ρ = ρ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hint (σ : Measure (E × F)) [IsFiniteMeasure σ] :=
    (posSemidef_exp_neg_mul_sq_norm (V := E) hc₁.le).integrable_kolmogorovFeature_kronecker_of_le
      (posSemidef_exp_neg_mul_sq_norm (V := F) hc₂.le) (by fun_prop) (by fun_prop) (C := 1)
      (D := 1) (by simp) (by simp) σ
  refine Measure.ext_prod_of_integral_exp_neg_mul_norm_sub_sq_eq hc₁ hc₂
    (.of_forall fun y ↦ .of_forall fun x ↦ ?_)
  have hxy := Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _ (hint ρ) (x, y)
  rw [h, Matrix.PosSemidef.inner_kolmogorovFeature_kernelMeanEmbedding _ (hint ρ')] at hxy
  exact hxy.symm

/-- **HSIC with Gaussian kernels characterizes product measures.** For `c₁, c₂ > 0`, the HSIC of a
finite measure `ρ` on `E × F`, for the kernels `exp (-c₁ ‖x - x'‖²)` and `exp (-c₂ ‖y - y'‖²)`,
vanishes exactly when `ρ` is the product of its marginals. -/
theorem hsic_exp_neg_mul_sq_norm_eq_zero_iff {ρ : Measure (E × F)} [IsFiniteMeasure ρ]
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (posSemidef_exp_neg_mul_sq_norm (V := E) hc₁.le).hsic
        (posSemidef_exp_neg_mul_sq_norm (V := F) hc₂.le) ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [Matrix.PosSemidef.hsic_eq_zero_iff,
    kernelMeanEmbedding_kronecker_exp_neg_mul_sq_norm_inj hc₁ hc₂]

variable {d e : ℕ} {σ τ : ℝ}

/-- **HSIC with Gaussian kernels vanishes exactly at independence.** For Gaussian kernels with
nonzero bandwidths on `ℝᵈ` and `ℝᵉ`, the HSIC of a finite measure `ρ` on `ℝᵈ × ℝᵉ` vanishes
exactly when `ρ` is the product of its marginals. -/
theorem hsic_gaussianKernel_eq_zero_iff (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e))) [IsFiniteMeasure ρ] :
    (posSemidef_gaussianKernel σ).hsic (posSemidef_gaussianKernel τ) ρ = 0 ↔
      ρ = ρ.fst.prod ρ.snd := by
  have h := hsic_exp_neg_mul_sq_norm_eq_zero_iff (ρ := ρ)
    (inv_pos.2 (by positivity : (0 : ℝ) < 2 * σ ^ 2))
    (inv_pos.2 (by positivity : (0 : ℝ) < 2 * τ ^ 2))
  simpa only [← gaussianKernel_eq_exp_neg_mul] using h

/-- Two random variables `U` and `V` with values in `ℝᵈ` and `ℝᵉ` are independent exactly when the
HSIC of their joint law, for Gaussian kernels with nonzero bandwidths, vanishes. -/
theorem indepFun_iff_hsic_gaussianKernel_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Ω → EuclideanSpace ℝ (Fin d)} {V : Ω → EuclideanSpace ℝ (Fin e)}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hσ : σ ≠ 0) (hτ : τ ≠ 0) :
    U ⟂ᵢ[P] V ↔ (posSemidef_gaussianKernel σ).hsic (posSemidef_gaussianKernel τ)
      (P.map fun ω ↦ (U ω, V ω)) = 0 := by
  rw [hsic_gaussianKernel_eq_zero_iff hσ hτ, indepFun_iff_map_prod_eq_prod_map_map hU hV,
    Measure.fst_map_prodMk₀ hU hV, Measure.snd_map_prodMk₀ hU hV]

end TauCeti
