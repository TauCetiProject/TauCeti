/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Disintegration of a joint density

A finite joint law given by a density against a composition-product has conditional densities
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

/-- The first marginal of a reweighted composition-product is obtained by integrating the
density against each conditional measure. -/
theorem fst_withDensity_compProd [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    (hf : AEMeasurable f (μ ⊗ₘ κ)) :
    ((μ ⊗ₘ κ).withDensity f).fst = μ.withDensity (fun x ↦ ∫⁻ y, f (x, y) ∂κ x) := by
  have hsec := ae_ae_of_ae_compProd hf.ae_eq_mk
  have he : (fun x ↦ ∫⁻ y, f (x, y) ∂κ x) =ᵐ[μ] fun x ↦ ∫⁻ y, hf.mk f (x, y) ∂κ x :=
    hsec.mono fun _ hx ↦ lintegral_congr_ae hx
  rw [withDensity_congr_ae hf.ae_eq_mk, withDensity_congr_ae he]
  ext s hs
  rw [fst_apply hs, ← Set.prod_univ, withDensity_apply _ (hs.prod .univ),
    setLIntegral_compProd hf.measurable_mk hs .univ, withDensity_apply _ hs]
  simp only [Measure.restrict_univ]

/-- Normalizing the sections of a density gives a finite kernel even when their integrals
are zero or infinite. -/
theorem _root_.ProbabilityTheory.Kernel.isFiniteKernel_withDensity_div_lintegral
    (κ : Kernel α β) [IsSFiniteKernel κ] (f : α × β → ℝ≥0∞)
    (hf : ∀ x, AEMeasurable (fun y ↦ f (x, y)) (κ x)) :
    IsFiniteKernel (κ.withDensity fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂κ x) := by
  let Z (x : α) := ∫⁻ z, f (x, z) ∂κ x
  by_cases hd : Measurable (Function.uncurry fun x y ↦ f (x, y) / Z x)
  swap
  · rw [Kernel.withDensity_of_not_measurable _ hd]
    infer_instance
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  rw [Kernel.withDensity_apply _ hd, withDensity_apply _ .univ, Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const'' _ (hf x), ← div_eq_mul_inv]
  exact ENNReal.div_self_le_one

/-- A finite section integral can be cancelled even on a zero-mass fibre, where the
density vanishes almost everywhere. -/
private theorem ae_mul_div_lintegral {g : β → ℝ≥0∞} (hg : AEMeasurable g ν)
    (hfin : ∫⁻ y, g y ∂ν ≠ ∞) :
    ∀ᵐ y ∂ν, (∫⁻ z, g z ∂ν) * (g y / ∫⁻ z, g z ∂ν) = g y := by
  by_cases h : ∫⁻ y, g y ∂ν = 0
  · filter_upwards [(lintegral_eq_zero_iff' hg).mp h] with y hy
    rw [h, zero_mul, hy, Pi.zero_apply]
  exact ae_of_all _ fun _ ↦ ENNReal.mul_div_cancel h hfin

/-- Disintegration of a joint density against a composition-product. The marginal is
reweighted by the section integral, and the kernel by the normalized section. -/
theorem compProd_withDensity_div_eq [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂κ x ≠ ∞) :
    let Z (x : α) := ∫⁻ z, f (x, z) ∂κ x
    (μ.withDensity Z) ⊗ₘ (κ.withDensity fun x y ↦ f (x, y) / Z x) =
      (μ ⊗ₘ κ).withDensity f := by
  intro Z
  have hZ : Measurable Z := hf.lintegral_kernel_prod_right'
  have hd : Measurable (Function.uncurry fun x y ↦ f (x, y) / Z x) :=
    hf.div (hZ.comp measurable_fst)
  have := κ.isFiniteKernel_withDensity_div_lintegral f fun _ ↦
    (hf.comp measurable_prodMk_left).aemeasurable
  rw [withDensity_compProd_withDensity hZ hd]
  apply withDensity_congr_ae
  refine ae_compProd_of_ae_ae (measurableSet_eq_fun ((hZ.comp measurable_fst).mul hd) hf) ?_
  filter_upwards [hfin] with x hx
  exact ae_mul_div_lintegral (hf.comp measurable_prodMk_left).aemeasurable hx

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
  have : IsFiniteKernel K := (Kernel.const α ν).isFiniteKernel_withDensity_div_lintegral g
    fun _ ↦ (hg.comp measurable_prodMk_left).aemeasurable
  have hdis : P = P.fst ⊗ₘ K := by
    -- Here μ need not be s-finite, so weight it before forming the composition-product.
    have hfin : IsFiniteMeasure (μ.withDensity Z) := hfst ▸ inferInstanceAs (IsFiniteMeasure P.fst)
    rw [hfst, compProd_withDensity hd, compProd_const, prod_withDensity_left hZ,
      ← withDensity_mul _ (show Measurable (fun z : α × β ↦ Z z.1) from hZ.comp measurable_fst)
        (show Measurable (fun p : α × β ↦ d p.1 p.2) from hd), hPg]
    symm
    apply withDensity_congr_ae
    refine (ae_prod_iff_ae_ae (measurableSet_eq_fun ((hZ.comp measurable_fst).mul hd) hg)).mpr ?_
    filter_upwards [ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)] with x hx
    exact ae_mul_div_lintegral (hg.comp measurable_prodMk_left).aemeasurable hx.ne
  -- The original sections agree almost everywhere for almost every conditioning value.
  have hac : P.fst ≪ μ := hfst.symm ▸ withDensity_absolutelyContinuous _ Z
  filter_upwards [eq_condKernel_of_measure_eq_compProd K hdis,
    hac.ae_le (ae_ae_of_ae_prod hf.ae_eq_mk)] with x hx hxe
  rw [← hx, hK, lintegral_congr_ae hxe]
  exact withDensity_congr_ae (hxe.mono fun y hy ↦ congrArg (· / Z x) hy.symm)

end MeasureTheory.Measure
