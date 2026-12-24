/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Disintegration of a joint density

A finite joint law given by a density against a product measure has conditional densities
obtained by normalizing the sections of the joint density. The kernel of normalized sections
disintegrates the joint law over its first marginal on arbitrary measurable spaces
(`MeasureTheory.Measure.fst_compProd_withDensity_div_lintegral`). The candidate kernel need only
be finite, not Markov: even on exceptional fibres the mass of a normalized section is at most one.
When the second space is standard Borel, this identifies the pointwise formula with Mathlib's
disintegration `Measure.condKernel`.

If a measure `P` on `α × β` is absolutely continuous with respect to `μ.prod ν`, with `ν`
s-finite, then it is absolutely continuous with respect to `P.fst.prod ν`
(`MeasureTheory.Measure.AbsolutelyContinuous.fst_prod`). Without any standard Borel hypothesis,
such a `P` that is moreover finite, with `β` nonempty, therefore has a Markov disintegration
(`MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_prod`): the
normalized sections of the density of `P` against the finite measure `P.fst.prod ν.toFinite`
disintegrate it. This Markov disintegration is what the chain rule
`TauCeti.klDiv_eq_klDiv_fst_add_klDiv_prod` uses to split the relative entropy of `P` against a
product reference measure.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {ν : MeasureTheory.Measure β} {f : α × β → ℝ≥0∞}

open MeasureTheory

/-- The kernel of normalized sections of a joint density sends `x` to `ν` with density the
normalized section at `x`. -/
theorem withDensity_const_div_lintegral_apply [SFinite ν] (hf : Measurable f) (x : α) :
    (Kernel.const α ν).withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν) x =
      ν.withDensity fun y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν := by
  rw [Kernel.withDensity_apply _ (hf.div (hf.lintegral_prod_right'.comp measurable_fst)),
    Kernel.const_apply]

/-- The kernel of normalized sections of a joint density gives a set the integral of the section
over that set, divided by the total integral of the section. -/
theorem withDensity_const_div_lintegral_apply' [SFinite ν] (hf : Measurable f) (x : α)
    {s : Set β} (hs : MeasurableSet s) :
    (Kernel.const α ν).withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν) x s =
      (∫⁻ y in s, f (x, y) ∂ν) / ∫⁻ z, f (x, z) ∂ν := by
  rw [withDensity_const_div_lintegral_apply hf, MeasureTheory.withDensity_apply _ hs]
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const _ (hf.comp measurable_prodMk_left)

/-- The kernel of normalized sections of a joint density is finite: each normalized section has
mass at most one. -/
theorem isFiniteKernel_withDensity_const_div_lintegral [SFinite ν] (hf : Measurable f) :
    IsFiniteKernel ((Kernel.const α ν).withDensity fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  rw [withDensity_const_div_lintegral_apply' hf x .univ, Measure.restrict_univ]
  exact ENNReal.div_self_le_one

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {f : α × β → ℝ≥0∞}

/-- Normalizing the sections of a finite joint law with density `f` against `μ.prod ν` gives a
finite kernel that disintegrates the joint law over its first marginal. No hypothesis on the
measurable spaces is needed. -/
theorem fst_compProd_withDensity_div_lintegral [SFinite ν] {P : Measure (α × β)}
    [IsFiniteMeasure P] (hP : P = (μ.prod ν).withDensity f) (hf : Measurable f) :
    P.fst ⊗ₘ (Kernel.const α ν).withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂ν) = P := by
  let Z (x : α) := ∫⁻ z, f (x, z) ∂ν
  have hZ : Measurable Z := hf.lintegral_prod_right'
  have hfst : P.fst = μ.withDensity Z := by rw [hP, fst_withDensity_prod hf.aemeasurable]
  have hfin : IsFiniteMeasure (μ.withDensity Z) := hfst ▸ inferInstanceAs (IsFiniteMeasure P.fst)
  have := Kernel.isFiniteKernel_withDensity_const_div_lintegral (ν := ν) hf
  ext s hs
  rw [compProd_apply hs, hfst, lintegral_withDensity_eq_lintegral_mul _ hZ
    (Kernel.measurable_kernel_prodMk_left hs), hP, withDensity_prod_apply hf.aemeasurable hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)] with x hx
  rw [Pi.mul_apply, Kernel.withDensity_const_div_lintegral_apply' hf _ (measurable_prodMk_left hs)]
  by_cases h : Z x = 0
  · rw [h, zero_mul]
    exact (nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq h)).symm
  exact ENNReal.mul_div_cancel h hx.ne

/-- A measure on `α × β` absolutely continuous with respect to `μ.prod ν` is absolutely continuous
with respect to the product of its own first marginal with `ν`. -/
theorem AbsolutelyContinuous.fst_prod [SFinite ν] {P : Measure (α × β)} (hP : P ≪ μ.prod ν) :
    P ≪ P.fst.prod ν := by
  refine AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  -- Split `s` along the set `N` of first coordinates whose section of `s` is not `ν`-null.
  set N := {x | ν (Prod.mk x ⁻¹' s) ≠ 0}
  have hN : MeasurableSet N :=
    (measurable_measure_prodMk_left hs (measurableSet_singleton 0)).compl
  have hPN : P (Prod.fst ⁻¹' N) = 0 := by
    rw [← fst_apply hN]
    exact ae_iff.mp ((measure_prod_null hs).mp h0)
  have hPs : P (s \ Prod.fst ⁻¹' N) = 0 := by
    refine hP ((measure_prod_null (hs.diff (measurable_fst hN))).mpr (ae_of_all _ fun x ↦ ?_))
    by_cases hx : x ∈ N
    · exact measure_mono_null (fun y hy ↦ (hy.2 hx).elim) measure_empty
    · exact measure_mono_null (fun y hy ↦ hy.1) (not_not.mp hx)
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hPs hPN)
  by_cases h : p.1 ∈ N <;> simp_all

/-- A finite measure on `α × β` absolutely continuous with respect to `μ.prod ν`, for s-finite
`ν` and nonempty `β`, is disintegrated over its first marginal by a Markov kernel. Unlike
`MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq`, no standard Borel hypothesis is
needed. -/
theorem exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_prod [Nonempty β]
    [SFinite ν] {P : Measure (α × β)} [IsFiniteMeasure P] (hP : P ≪ μ.prod ν) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ P.fst ⊗ₘ κ = P := by
  classical
  -- Replace the reference measure `μ.prod ν` by the finite measure `P.fst.prod ν.toFinite`.
  obtain ⟨μ₀, ν₀, _, _, hP⟩ : ∃ (μ₀ : Measure α) (ν₀ : Measure β), IsFiniteMeasure μ₀ ∧
      IsFiniteMeasure ν₀ ∧ P ≪ μ₀.prod ν₀ :=
    ⟨P.fst, ν.toFinite, inferInstance, inferInstance,
      hP.fst_prod.trans (.prod .rfl (absolutelyContinuous_toFinite ν))⟩
  have hf := measurable_rnDeriv P (μ₀.prod ν₀)
  have hPf : P = (μ₀.prod ν₀).withDensity (P.rnDeriv (μ₀.prod ν₀)) :=
    (withDensity_rnDeriv_eq _ _ hP).symm
  set Z : α → ℝ≥0∞ := fun x ↦ ∫⁻ z, P.rnDeriv (μ₀.prod ν₀) (x, z) ∂ν₀
  have hZ : Measurable Z := hf.lintegral_prod_right'
  set K := (Kernel.const α ν₀).withDensity fun x y ↦ P.rnDeriv (μ₀.prod ν₀) (x, y) / Z x
  -- Off the set where the sections have positive finite mass, replace `K` by a Dirac mass.
  have hS : MeasurableSet {x | Z x ≠ 0 ∧ Z x ≠ ∞} :=
    (hZ (measurableSet_singleton 0)).compl.inter (hZ (measurableSet_singleton ∞)).compl
  have := Kernel.isFiniteKernel_withDensity_const_div_lintegral (ν := ν₀) hf
  set κ := Kernel.piecewise hS K (Kernel.const α (dirac (Classical.arbitrary β)))
  have : IsMarkovKernel κ := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [Kernel.piecewise_apply]
    split_ifs with hx
    · rw [Kernel.withDensity_const_div_lintegral_apply' hf x .univ, Measure.restrict_univ]
      exact ENNReal.div_self hx.1 hx.2
    · simp
  refine ⟨κ, this, ?_⟩
  -- The sections have positive finite mass for almost every value of the first coordinate.
  have hfst : P.fst = μ₀.withDensity Z := by rw [hPf, fst_withDensity_prod hf.aemeasurable]
  have hfin : IsFiniteMeasure (μ₀.withDensity Z) := hfst ▸ inferInstanceAs (IsFiniteMeasure P.fst)
  have hae : ∀ᵐ x ∂P.fst, κ x = K x := by
    rw [hfst, ae_withDensity_iff hZ]
    filter_upwards [ae_lt_top hZ (isFiniteMeasure_withDensity_iff.mp hfin)] with x hx h0
    rw [Kernel.piecewise_apply, ite_eq_left ⟨h0, hx.ne⟩]
  rw [compProd_congr hae]
  exact fst_compProd_withDensity_div_lintegral hPf hf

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
  have hfst : P.fst = μ.withDensity Z := by rw [hPg, fst_withDensity_prod hg.aemeasurable]
  let d (x : α) (y : β) := g (x, y) / Z x
  let K := (Kernel.const α ν).withDensity d
  have hK (x : α) : K x = ν.withDensity (d x) := Kernel.withDensity_const_div_lintegral_apply hg x
  have : IsFiniteKernel K := Kernel.isFiniteKernel_withDensity_const_div_lintegral hg
  have hdis : P = P.fst ⊗ₘ K := (fst_compProd_withDensity_div_lintegral hPg hg).symm
  -- The original sections agree almost everywhere for almost every conditioning value.
  have hac : P.fst ≪ μ := hfst.symm ▸ withDensity_absolutelyContinuous _ Z
  filter_upwards [eq_condKernel_of_measure_eq_compProd K hdis,
    hac.ae_le (ae_ae_of_ae_prod hf.ae_eq_mk)] with x hx hxe
  rw [← hx, hK, lintegral_congr_ae hxe]
  exact withDensity_congr_ae (hxe.mono fun y hy ↦ congrArg (· / Z x) hy.symm)

end MeasureTheory.Measure
