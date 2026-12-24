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
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Kernel.Finite

/-!
# Disintegration of a joint density

A joint law given by a density against a composition-product `μ ⊗ₘ η`, with sigma-finite first
marginal, has conditional densities obtained by normalizing the sections of the joint density. The
kernel of normalized sections disintegrates the joint law over its first marginal on arbitrary
measurable spaces (`MeasureTheory.Measure.fst_compProd_withDensity_div_lintegral`). The candidate
kernel need only be finite, not Markov: even on exceptional fibres the mass of a normalized section
is at most one. For a finite joint law with a density against a product measure and a standard Borel
second space, this identifies the pointwise formula with Mathlib's disintegration
`Measure.condKernel`.

If a measure `P` on `α × β` is absolutely continuous with respect to `μ ⊗ₘ η`, then it is
absolutely continuous with respect to `P.fst ⊗ₘ η`
(`MeasureTheory.Measure.AbsolutelyContinuous.fst_compProd`). Without any standard Borel hypothesis,
such a `P` whose first marginal is moreover sigma-finite, with `β` nonempty, therefore has a Markov
disintegration
(`MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_compProd`): the
normalized sections of the density of `P` against a finite composition-product dominating
`P.fst ⊗ₘ η` disintegrate it. This Markov disintegration is what the chain rule
`TauCeti.klDiv_eq_klDiv_fst_add_klDiv_compProd` uses to split the relative entropy of `P` against a
composition-product. The versions for a product reference measure `μ.prod ν` are
`MeasureTheory.Measure.AbsolutelyContinuous.fst_prod` and
`MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_prod`.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {η : Kernel α β} {f : α × β → ℝ≥0∞}

open MeasureTheory

/-- The kernel of normalized sections of a joint density against `η` sends `x` to `η x` with
density the normalized section at `x`. -/
theorem withDensity_div_lintegral_apply [IsSFiniteKernel η] (hf : Measurable f) (x : α) :
    η.withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x) x =
      (η x).withDensity fun y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x :=
  Kernel.withDensity_apply _ (hf.div (hf.lintegral_kernel_prod_right'.comp measurable_fst)) x

/-- The kernel of normalized sections of a joint density gives a set the integral of the section
over that set, divided by the total integral of the section. -/
theorem withDensity_div_lintegral_apply' [IsSFiniteKernel η] (hf : Measurable f) (x : α)
    {s : Set β} (hs : MeasurableSet s) :
    η.withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x) x s =
      (∫⁻ y in s, f (x, y) ∂η x) / ∫⁻ z, f (x, z) ∂η x := by
  rw [withDensity_div_lintegral_apply hf, MeasureTheory.withDensity_apply _ hs]
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const _ (hf.comp measurable_prodMk_left)

/-- The kernel of normalized sections of a joint density is finite: each normalized section has
mass at most one. -/
theorem isFiniteKernel_withDensity_div_lintegral [IsSFiniteKernel η] (hf : Measurable f) :
    IsFiniteKernel (η.withDensity fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x) := by
  refine ⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩
  rw [withDensity_div_lintegral_apply' hf x .univ, Measure.restrict_univ]
  exact ENNReal.div_self_le_one

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {η : Kernel α β} {f : α × β → ℝ≥0∞} {P : Measure (α × β)}

/-- The common core of the disintegration by normalized sections for `μ ⊗ₘ η` and for `μ.prod ν`,
where `μ` need not be s-finite: only the iterated integral formula for `P` is used. -/
private theorem fst_compProd_withDensity_div_lintegral_aux [IsSFiniteKernel η] [SigmaFinite P.fst]
    (hf : Measurable f) (hP : ∀ s, MeasurableSet s →
      P s = ∫⁻ x, ∫⁻ y in Prod.mk x ⁻¹' s, f (x, y) ∂η x ∂μ) :
    P.fst ⊗ₘ η.withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x) = P := by
  let Z (x : α) := ∫⁻ z, f (x, z) ∂η x
  have hZ : Measurable Z := hf.lintegral_kernel_prod_right'
  have hfst : P.fst = μ.withDensity Z := by
    ext s hs
    rw [fst_apply hs, hP _ (measurable_fst hs), withDensity_apply _ hs, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [Z, Set.preimage, hx]
  have : SigmaFinite (μ.withDensity Z) := hfst ▸ inferInstanceAs (SigmaFinite P.fst)
  have hZtop : ∀ᵐ x ∂μ, Z x < ∞ :=
    ae_of_forall_lintegral_ne_top_ae_restrict (w := Z) fun _ _ h ↦ ae_lt_top hZ h
  have := Kernel.isFiniteKernel_withDensity_div_lintegral (η := η) hf
  ext s hs
  rw [compProd_apply hs, hfst, lintegral_withDensity_eq_lintegral_mul _ hZ
    (Kernel.measurable_kernel_prodMk_left hs), hP s hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hZtop] with x hx
  rw [Pi.mul_apply, Kernel.withDensity_div_lintegral_apply' hf _ (measurable_prodMk_left hs)]
  by_cases h : Z x = 0
  · rw [h, zero_mul]
    exact (nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq h)).symm
  exact ENNReal.mul_div_cancel h hx.ne

/-- Normalizing the sections of a joint law with density `f` against `μ ⊗ₘ η` and sigma-finite
first marginal gives a finite kernel that disintegrates the joint law over its first marginal. No
hypothesis on the measurable spaces is needed. -/
theorem fst_compProd_withDensity_div_lintegral [IsSFiniteKernel η] [SigmaFinite P.fst]
    (hP : P = (μ ⊗ₘ η).withDensity f) (hf : Measurable f) :
    P.fst ⊗ₘ η.withDensity (fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η x) = P := by
  by_cases hμ : SFinite μ
  swap
  · have h0 : P = 0 := by rw [hP, compProd_of_not_sfinite _ _ hμ, withDensity_zero_left]
    simp [h0]
  refine fst_compProd_withDensity_div_lintegral_aux (μ := μ) hf fun s hs ↦ ?_
  rw [hP, withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_compProd (hf.indicator hs)]
  exact lintegral_congr fun x ↦ lintegral_indicator_prodMk hs x

/-- The common core of `AbsolutelyContinuous.fst_compProd` and `AbsolutelyContinuous.fst_prod`: if
`P` does not charge the measurable sets all of whose sections are `η`-null, it does not charge
those whose sections are `η`-null for `P.fst`-almost every first coordinate. -/
private theorem measure_eq_zero_of_ae_fst [IsSFiniteKernel η]
    (hP : ∀ s, MeasurableSet s → (∀ x, η x (Prod.mk x ⁻¹' s) = 0) → P s = 0)
    {s : Set (α × β)} (hs : MeasurableSet s) (h0 : ∀ᵐ x ∂P.fst, η x (Prod.mk x ⁻¹' s) = 0) :
    P s = 0 := by
  -- Split `s` along the set `N` of first coordinates whose section of `s` is not null.
  set N := {x | η x (Prod.mk x ⁻¹' s) ≠ 0}
  have hN : MeasurableSet N :=
    (Kernel.measurable_kernel_prodMk_left hs (measurableSet_singleton 0)).compl
  have hPN : P (Prod.fst ⁻¹' N) = 0 := by
    rw [← fst_apply hN]
    exact ae_iff.mp h0
  have hPs : P (s \ Prod.fst ⁻¹' N) = 0 := by
    refine hP _ (hs.diff (measurable_fst hN)) fun x ↦ ?_
    by_cases hx : x ∈ N
    · exact measure_mono_null (fun y hy ↦ (hy.2 hx).elim) measure_empty
    · exact measure_mono_null (fun y hy ↦ hy.1) (not_not.mp hx)
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hPs hPN)
  by_cases h : p.1 ∈ N <;> simp_all

/-- A measure on `α × β` absolutely continuous with respect to `μ ⊗ₘ η` is absolutely continuous
with respect to the composition-product of its own first marginal with `η`. -/
theorem AbsolutelyContinuous.fst_compProd (hP : P ≪ μ ⊗ₘ η) : P ≪ P.fst ⊗ₘ η := by
  by_cases hη : IsSFiniteKernel η
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hη] at hP ⊢
    exact hP
  by_cases hμ : SFinite μ
  swap
  · rw [compProd_of_not_sfinite _ _ hμ, absolutelyContinuous_zero_iff] at hP
    exact hP ▸ .zero _
  have : SFinite P := sfinite_of_absolutelyContinuous hP
  refine AbsolutelyContinuous.mk fun s hs h0 ↦ measure_eq_zero_of_ae_fst (η := η)
    (fun t ht h ↦ hP ?_) hs ?_
  · simp [compProd_apply ht, h]
  · rw [compProd_apply hs] at h0
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hs)).mp h0

/-- A measure on `α × β` absolutely continuous with respect to `μ.prod ν` is absolutely continuous
with respect to the product of its own first marginal with `ν`. The measure `μ` need not be
s-finite. -/
theorem AbsolutelyContinuous.fst_prod [SFinite ν] (hP : P ≪ μ.prod ν) : P ≪ P.fst.prod ν :=
  .mk fun _ hs h0 ↦ measure_eq_zero_of_ae_fst (η := Kernel.const α ν)
    (fun _ ht h ↦ hP ((measure_prod_null ht).mpr (ae_of_all _ h))) hs ((measure_prod_null hs).mp h0)

/-- A measure on `α × β` with sigma-finite first marginal that is absolutely continuous with
respect to `μ ⊗ₘ η`, for nonempty `β`, is disintegrated over its first marginal by a Markov
kernel. Unlike `MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq`, no standard Borel
hypothesis is needed. -/
theorem exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_compProd [Nonempty β]
    [SigmaFinite P.fst] (hP : P ≪ μ ⊗ₘ η) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ P.fst ⊗ₘ κ = P := by
  classical
  by_cases hη : IsSFiniteKernel η
  swap
  · rw [compProd_of_not_isSFiniteKernel _ _ hη, absolutelyContinuous_zero_iff] at hP
    exact ⟨Kernel.const α (dirac (Classical.arbitrary β)), inferInstance, by simp [hP]⟩
  have : SFinite P := sfinite_of_absolutelyContinuous hP
  -- Replace the reference measure `μ ⊗ₘ η` by a finite one, and take a density `f` against it.
  obtain ⟨η₀, _, hη₀⟩ := η.exists_isFiniteKernel_forall_absolutelyContinuous
  have hP₀ : P ≪ P.fst.toFinite ⊗ₘ η₀ :=
    hP.fst_compProd.trans
      (.compProd (absolutelyContinuous_toFinite _) (ae_of_all _ fun a ↦ (hη₀ a).1))
  set f := P.rnDeriv (P.fst.toFinite ⊗ₘ η₀)
  have hf : Measurable f := measurable_rnDeriv _ _
  -- The normalized sections of `f` form a finite kernel `K` that disintegrates `P`.
  set K := η₀.withDensity fun x y ↦ f (x, y) / ∫⁻ z, f (x, z) ∂η₀ x
  have : IsFiniteKernel K := Kernel.isFiniteKernel_withDensity_div_lintegral hf
  have hK : P.fst ⊗ₘ K = P :=
    fst_compProd_withDensity_div_lintegral (withDensity_rnDeriv_eq _ _ hP₀).symm hf
  -- Hence almost every `K x` has mass one; on the exceptional set use a Dirac mass instead.
  have hKm : Measurable fun x ↦ K x Set.univ := K.measurable_coe .univ
  have hK1 : (fun x ↦ K x Set.univ) =ᵐ[P.fst] fun _ ↦ 1 := by
    rw [← withDensity_eq_iff_of_sigmaFinite hKm.aemeasurable aemeasurable_const,
      withDensity_const, one_smul]
    ext s hs
    conv_rhs => rw [fst_apply hs, ← hK, ← Set.prod_univ, compProd_apply_prod hs .univ]
    exact withDensity_apply _ hs
  have hS : MeasurableSet {x | K x Set.univ = 1} := hKm (measurableSet_singleton 1)
  refine ⟨Kernel.piecewise hS K (Kernel.const α (dirac (Classical.arbitrary β))),
    ⟨fun x ↦ ⟨?_⟩⟩, ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with hx
    exacts [hx, measure_univ]
  · refine (compProd_congr ?_).trans hK
    filter_upwards [hK1] with x hx
    rw [Kernel.piecewise_apply, ite_eq_left (by exact hx)]

/-- A measure on `α × β` with sigma-finite first marginal that is absolutely continuous with
respect to `μ.prod ν`, for s-finite `ν` and nonempty `β`, is disintegrated over its first marginal
by a Markov kernel. This is
`MeasureTheory.Measure.exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_compProd` for a
constant kernel, except that `μ` need not be s-finite. -/
theorem exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_prod [Nonempty β]
    [SFinite ν] [SigmaFinite P.fst] (hP : P ≪ μ.prod ν) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ P.fst ⊗ₘ κ = P :=
  exists_isMarkovKernel_compProd_eq_of_absolutelyContinuous_compProd (μ := P.fst)
    (η := Kernel.const α ν) (by simpa only [compProd_const] using hP.fst_prod)

/-- For a finite joint law with density `f` against `μ.prod ν`, the conditional law of the
second coordinate given the first has density `f` divided by its first marginal density,
almost everywhere for the first marginal. No strict positivity is required. -/
theorem condKernel_ae_eq_withDensity_of_eq_withDensity_prod [StandardBorelSpace β] [Nonempty β]
    [IsFiniteMeasure P] (hP : P = (μ.prod ν).withDensity f)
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
  have hK (x : α) : K x = ν.withDensity (d x) := Kernel.withDensity_div_lintegral_apply hg x
  have : IsFiniteKernel K := Kernel.isFiniteKernel_withDensity_div_lintegral hg
  have hdis : P = P.fst ⊗ₘ K := (fst_compProd_withDensity_div_lintegral_aux (μ := μ) hg
    fun s hs ↦ hPg ▸ withDensity_prod_apply hg.aemeasurable hs).symm
  -- The original sections agree almost everywhere for almost every conditioning value.
  have hac : P.fst ≪ μ := hfst.symm ▸ withDensity_absolutelyContinuous _ Z
  filter_upwards [eq_condKernel_of_measure_eq_compProd K hdis,
    hac.ae_le (ae_ae_of_ae_prod hf.ae_eq_mk)] with x hx hxe
  rw [← hx, hK, lintegral_congr_ae hxe]
  exact withDensity_congr_ae (hxe.mono fun y hy ↦ congrArg (· / Z x) hy.symm)

end MeasureTheory.Measure
