/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import Mathlib.Probability.Kernel.WithDensity

/-!
# Disintegration of a joint density

A finite joint law given by a density against a product measure has conditional densities
obtained by normalizing the sections of the joint density. This identifies the pointwise
formula with Mathlib's disintegration `Measure.condKernel`. The candidate kernel need only be
finite, not Markov: even on exceptional fibres the mass of a normalized section is at most one.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞}

/-- For a finite joint law with density `f` against `μ.prod ν`, the conditional law of the
second coordinate given the first has density `f` divided by its first marginal density,
almost everywhere for the first marginal. No strict positivity is required. -/
theorem condKernel_ae_eq_withDensity_of_eq_withDensity_prod [StandardBorelSpace β] [Nonempty β]
    {P : Measure (α × β)} [IsFiniteMeasure P] (hP : P = (μ.prod ν).withDensity f)
    (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂P.fst, P.condKernel x = ν.withDensity fun y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν := by
  -- Mathlib's product is zero when the second factor is not s-finite.
  by_cases hν : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hν] at hP
    simp [hP]
  -- Construct the kernel from a jointly measurable representative.
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hPg : P = (μ.prod ν).withDensity g := hP.trans (withDensity_congr_ae hf.ae_eq_mk)
  let Z (x : α) := ∫⁻ z, g (x, z) ∂ν
  have hZ : Measurable Z := hg.lintegral_prod_right'
  have hfst : P.fst = μ.withDensity Z := by rw [hPg, fst_withDensity_prod hg.aemeasurable]
  let d (x : α) (y : β) := g (x, y) / Z x
  have hd : Measurable (Function.uncurry d) := hg.div (hZ.comp measurable_fst)
  let K := (Kernel.const α ν).withDensity d
  have hK (x : α) : K x = ν.withDensity (d x) := by
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
  have hmass (x : α) (s : Set β) (hs : MeasurableSet s) :
      K x s = (∫⁻ y in s, g (x, y) ∂ν) / Z x := by
    simp only [hK, withDensity_apply _ hs, d, div_eq_mul_inv]
    exact lintegral_mul_const _ (hg.comp measurable_prodMk_left)
  have : IsFiniteKernel K := by
    refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
    rw [hmass x _ .univ, Measure.restrict_univ]
    exact ENNReal.div_self_le_one
  have hdis : P = P.fst ⊗ₘ K := by
    have hfin : IsFiniteMeasure (μ.withDensity Z) := hfst ▸ inferInstanceAs (IsFiniteMeasure P.fst)
    ext s hs
    rw [compProd_apply hs, hfst, lintegral_withDensity_eq_lintegral_mul _ hZ
      (Kernel.measurable_kernel_prodMk_left hs), hPg, withDensity_prod_apply hg.aemeasurable hs]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)] with x hx
    rw [Pi.mul_apply, hmass _ _ (measurable_prodMk_left hs)]
    by_cases h : Z x = 0
    · rw [h, zero_mul]
      exact nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq h)
    exact (ENNReal.mul_div_cancel h hx.ne).symm
  -- The original sections agree almost everywhere for almost every conditioning value.
  have hac : P.fst ≪ μ := hfst.symm ▸ withDensity_absolutelyContinuous _ Z
  filter_upwards [eq_condKernel_of_measure_eq_compProd K hdis,
    hac.ae_le (ae_ae_of_ae_prod hf.ae_eq_mk)] with x hx hxe
  rw [← hx, hK, lintegral_congr_ae hxe]
  exact withDensity_congr_ae (hxe.mono fun y hy ↦ congrArg (· / Z x) hy.symm)

end MeasureTheory.Measure
