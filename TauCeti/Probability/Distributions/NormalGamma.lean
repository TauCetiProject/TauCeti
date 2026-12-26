/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.StudentT.Basic
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.MultivariateT.Marginal

/-!
# The normal–gamma distribution

The normal–gamma law with parameters `m`, `κ₀`, `α`, `β` is the law of a pair `(τ, μ)` of a
precision and a mean: `τ` has the Gamma law of shape `α` and rate `β` and, given `τ`, `μ` has the
Gaussian law of mean `m` and variance `(κ₀ τ)⁻¹`. It is the conjugate prior for the precision and
the mean of a Gaussian sample.

## Main definitions

* `TauCeti.Probability.normalGammaMeasure`: the normal–gamma law on `ℝ × ℝ`, with the precision as
  first coordinate; `TauCeti.Probability.normalGammaMeasure_def` is its defining formula.

## Main results

* `TauCeti.Probability.normalGammaMeasure_eq_compProd`: the law as a composition-product, which
  displays the conditional law of the mean given the precision.
* `TauCeti.Probability.isProbabilityMeasure_normalGammaMeasure`: it is a probability measure for
  `0 < α` and `0 < β`.
* `TauCeti.Probability.normalGammaMeasure_eq_withDensity`: its density with respect to Lebesgue
  measure on `ℝ × ℝ`, for `0 < κ₀`.
* `TauCeti.Probability.fst_normalGammaMeasure`: the precision has a Gamma law, and it is almost
  surely positive (`TauCeti.Probability.ae_pos_fst_normalGammaMeasure`).
* `TauCeti.Probability.snd_normalGammaMeasure`: the mean has a location-scale Student t law, for
  `0 < α` and `0 < β`.
* `TauCeti.Probability.measurable_normalGammaMeasure`: the law is measurable in its parameters.

## References

* K. P. Murphy, *Conjugate Bayesian analysis of the Gaussian distribution*, note, 2007, §3. The
  Student t law of the mean is equation (91) there, stated for the updated parameters.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The **normal–gamma law** on pairs `(τ, μ)` of a precision and a mean: `τ` has law
`gammaMeasure α β` and, given `τ`, `μ` is Gaussian of mean `m` and variance `(κ₀ τ)⁻¹`. The Gamma
law gives no mass to `τ ≤ 0`. For `κ₀ ≤ 0` the conditional variance is `0` at every `τ > 0`, so
that `μ = m` almost surely. -/
def normalGammaMeasure (m κ₀ α β : ℝ) : Measure (ℝ × ℝ) :=
  (gammaMeasure α β).bind fun τ ↦ (Measure.dirac τ).prod (gaussianReal m ((κ₀ * τ)⁻¹).toNNReal)

/-- The defining formula of the normal–gamma law, for all real parameters. -/
theorem normalGammaMeasure_def (m κ₀ α β : ℝ) :
    normalGammaMeasure m κ₀ α β = (gammaMeasure α β).bind fun τ ↦
      (Measure.dirac τ).prod (gaussianReal m ((κ₀ * τ)⁻¹).toNNReal) :=
  (rfl)

/-- The conditional law of the mean given the precision, as a kernel. -/
private def meanKernel (m κ₀ : ℝ) : Kernel ℝ ℝ where
  toFun τ := gaussianReal m ((κ₀ * τ)⁻¹).toNNReal
  measurable' := by fun_prop

private theorem meanKernel_apply (m κ₀ τ : ℝ) :
    meanKernel m κ₀ τ = gaussianReal m ((κ₀ * τ)⁻¹).toNNReal :=
  rfl

private instance (m κ₀ : ℝ) : IsMarkovKernel (meanKernel m κ₀) :=
  ⟨fun τ ↦ by rw [meanKernel_apply]; infer_instance⟩

/-- The normal–gamma law is the composition-product of the Gamma law of the precision and any
s-finite kernel `κ` that gives the Gaussian law of the mean at almost every precision. The kernel
must be s-finite as a whole, also at `τ ≤ 0`: otherwise `⊗ₘ` is zero by definition. -/
theorem normalGammaMeasure_eq_compProd {m κ₀ α β : ℝ} {κ : Kernel ℝ ℝ} [IsSFiniteKernel κ]
    (hκ : ∀ᵐ τ ∂gammaMeasure α β, κ τ = gaussianReal m ((κ₀ * τ)⁻¹).toNNReal) :
    normalGammaMeasure m κ₀ α β = gammaMeasure α β ⊗ₘ κ := by
  have h : κ =ᵐ[gammaMeasure α β] meanKernel m κ₀ := hκ.mono fun τ hτ ↦ by
    rw [hτ, meanKernel_apply]
  rw [Measure.compProd_congr h]
  simp only [normalGammaMeasure, Measure.compProd_eq_bind_prodMk, meanKernel_apply,
    Measure.dirac_prod]

/-- For positive shape and rate the normal–gamma law is a probability measure. -/
theorem isProbabilityMeasure_normalGammaMeasure (m κ₀ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (normalGammaMeasure m κ₀ α β) := by
  have := isProbabilityMeasure_gammaMeasure hα hβ
  rw [normalGammaMeasure_eq_compProd (.of_forall (meanKernel_apply m κ₀))]
  infer_instance

/-- Under the normal–gamma law the precision has the Gamma law of shape `α` and rate `β`. -/
@[simp]
theorem fst_normalGammaMeasure (m κ₀ α β : ℝ) :
    (normalGammaMeasure m κ₀ α β).fst = gammaMeasure α β := by
  rw [normalGammaMeasure_eq_compProd (.of_forall (meanKernel_apply m κ₀)), Measure.fst_compProd]

/-- Under the normal–gamma law the precision is almost surely positive. -/
theorem ae_pos_fst_normalGammaMeasure (m κ₀ α β : ℝ) :
    ∀ᵐ p ∂normalGammaMeasure m κ₀ α β, 0 < p.1 := by
  have h := ae_pos_gammaMeasure α β
  rw [← fst_normalGammaMeasure m κ₀, Measure.fst] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- For `0 < κ₀` the normal–gamma law has, with respect to Lebesgue measure on `ℝ × ℝ`, the density
`(τ, μ) ↦ gammaPDF α β τ * gaussianPDF m (κ₀ τ)⁻¹ μ`. The shape and the rate are arbitrary. -/
theorem normalGammaMeasure_eq_withDensity (m : ℝ) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (α β : ℝ) :
    normalGammaMeasure m κ₀ α β = volume.withDensity fun p : ℝ × ℝ ↦
      gammaPDF α β p.1 * gaussianPDF m ((κ₀ * p.1)⁻¹).toNNReal p.2 := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun τ ↦ gaussianPDF m ((κ₀ * τ)⁻¹).toNNReal
  have hg : Measurable (Function.uncurry g) := by fun_prop
  have : IsSFiniteKernel ((Kernel.const ℝ (volume : Measure ℝ)).withDensity g) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ gaussianPDF_ne_top
  -- At a positive precision the conditional variance is positive.
  have hae : ∀ᵐ τ ∂gammaMeasure α β, (Kernel.const ℝ volume).withDensity g τ =
      gaussianReal m ((κ₀ * τ)⁻¹).toNNReal := by
    filter_upwards [ae_pos_gammaMeasure α β] with τ hτ
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply,
      gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.2 (by positivity)).ne']
  rw [normalGammaMeasure_eq_compProd hae, gammaMeasure,
    Measure.withDensity_compProd_withDensity (measurable_gammaPDF α β) hg,
    Measure.compProd_const, Measure.volume_eq_prod]

/-- **The marginal law of the mean.** Under the normal–gamma law the mean has the Student t law
with `2 α` degrees of freedom, location `m` and scale `√(β / (α κ₀))`, for `0 < α` and `0 < β`. For
`κ₀ ≤ 0` the scale is `0` and both sides are the point mass at `m`. -/
theorem snd_normalGammaMeasure (m κ₀ : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (normalGammaMeasure m κ₀ α β).snd =
      (studentTMeasure (2 * α)).map fun t ↦ m + √(β / (α * κ₀)) * t := by
  let M : EuclideanSpace ℝ Unit := EuclideanSpace.single () m
  let S : Matrix Unit Unit ℝ := max κ₀⁻¹ 0 • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (le_max_right _ _)
  have hscale : √(β / α * max κ₀⁻¹ 0) = √(β / (α * κ₀)) := by
    rw [← div_div, div_eq_mul_inv (β / α)]
    rcases le_total κ₀⁻¹ 0 with h | h
    · rw [max_eq_right h, mul_zero, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)]
    · rw [max_eq_left h]
  -- The Gaussian law of the mean is the coordinate of a one-dimensional Gaussian vector.
  have hcoord (τ : ℝ) (hτ : 0 < τ) : meanKernel m κ₀ τ =
      (multivariateGaussian M (τ⁻¹ • S)).map fun x ↦ x () := by
    have h := (measurePreserving_eval_multivariateGaussian (μ := M)
      (hS.smul (inv_nonneg.2 hτ.le)) (i := ())).map_eq
    have hvar : ((κ₀ * τ)⁻¹).toNNReal = (τ⁻¹ * max κ₀⁻¹ 0).toNNReal := by
      rw [mul_inv_rev, Real.toNNReal_mul (inv_nonneg.2 hτ.le),
        Real.toNNReal_mul (inv_nonneg.2 hτ.le), ← Real.coe_toNNReal', Real.toNNReal_coe]
    rw [meanKernel_apply, hvar]
    simpa [M, S] using h.symm
  calc (normalGammaMeasure m κ₀ α β).snd
      = (gammaMeasure α β).bind (meanKernel m κ₀) := by
        rw [normalGammaMeasure_eq_compProd (.of_forall (meanKernel_apply m κ₀)),
          Measure.snd_compProd]
    _ = ((gammaMeasure α β).bind fun τ ↦ multivariateGaussian M (τ⁻¹ • S)).map fun x ↦ x () := by
        rw [Measure.map_bind (measurable_multivariateGaussian_inv_smul M S).aemeasurable
          (by fun_prop)]
        exact Measure.bind_congr_right ((ae_pos_gammaMeasure α β).mono hcoord)
    _ = (multivariateTMeasure M ((β / α) • S) (2 * α)).map fun x ↦ x () := by
        have h := multivariateTMeasure_smul_eq_bind_gammaMeasure M hS (n := 2 * α) (ρ := 2 * β)
          (by positivity) (by positivity)
        rw [mul_div_mul_left _ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
          mul_div_cancel_left₀ _ two_ne_zero] at h
        rw [h]
    _ = _ := by
        rw [map_eval_multivariateTMeasure M (hS.smul (by positivity)), ← hscale]
        simp [M, S]

/-- The normal–gamma law is jointly measurable in its four parameters. -/
@[fun_prop]
theorem measurable_normalGammaMeasure :
    Measurable fun p : ℝ × ℝ × ℝ × ℝ ↦ normalGammaMeasure p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hf : Measurable (Function.uncurry fun p : ℝ × ℝ × ℝ × ℝ ↦ gammaPDF p.2.2.1 p.2.2.2) :=
    measurable_uncurry_gammaPDF.comp (f := fun q : (ℝ × ℝ × ℝ × ℝ) × ℝ ↦ (q.1.2.2, q.2))
      (by fun_prop)
  let κ : Kernel (ℝ × ℝ × ℝ × ℝ) ℝ :=
    (Kernel.const _ volume).withDensity fun p ↦ gammaPDF p.2.2.1 p.2.2.2
  have : IsSFiniteKernel κ :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ by rw [gammaPDF]; exact ENNReal.ofReal_ne_top
  let η : Kernel ((ℝ × ℝ × ℝ × ℝ) × ℝ) ℝ :=
    ⟨fun q ↦ gaussianReal q.1.1 ((q.1.2.1 * q.2)⁻¹).toNNReal, by fun_prop⟩
  have : IsMarkovKernel η := ⟨fun q ↦ by rw [Kernel.coe_mk]; infer_instance⟩
  convert (κ ⊗ₖ η).measurable with p
  rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.withDensity_apply _ hf, Kernel.const_apply,
    ← gammaMeasure]
  exact normalGammaMeasure_eq_compProd (.of_forall fun τ ↦ by
    rw [Kernel.sectR_apply, Kernel.coe_mk])

end TauCeti.Probability
