/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.Extension
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Kernel.Randomization

/-!
# Convolution of measures along an action

Let `G` act on a measurable space `X` with measurable action map `(g, x) ↦ g • x`. The convolution
`μ.smulConv ν` of a measure `μ` on `G` and a measure `ν` on `X` is the image of the product `μ ⊗ ν`
under the action map. If `g` and `x` are independent with laws `μ` and `ν` and `ν` is σ-finite,
it is the law of `g • x`. For `G` acting on itself by left multiplication it is Mathlib's
convolution `μ ∗ₘ ν`.

For s-finite `μ` and `ν`, the convolution is also the image of `ν` under the kernel `μ.smulKernel`,
which sends `x` to the image of `μ` under `g ↦ g • x`. When `μ` is a probability measure, this is
the transition kernel of the random walk on `X` with steps of law `μ` acting on the left.

As for products in Mathlib, the convolution with a measure `ν` that is not s-finite is zero.
The mixture, integral, mass, left-Dirac and equivariant image formulas assume s-finite `ν`.
The symmetric integral and mass formulas and the kernel representation assume both measures
are s-finite.
Every result has an additive form, for an additive action and `μ.vaddConv ν`.

## Main definitions

* `MeasureTheory.Measure.smulConv`: the convolution along an action.
* `MeasureTheory.Measure.smulKernel`: the kernel `x ↦ μ.map (· • x)` of an s-finite measure `μ`. It
  is finite if `μ` is finite and Markov if `μ` is a probability measure.

## Main results

* `MeasureTheory.Measure.smulConv_eq_mconv`: for the left multiplication action the convolution is
  `μ ∗ₘ ν`.
* `MeasureTheory.Measure.lintegral_smulConv`, `MeasureTheory.Measure.lintegral_smulConv_symm`,
  `MeasureTheory.Measure.smulConv_apply`, `MeasureTheory.Measure.smulConv_apply_symm`,
  `MeasureTheory.Measure.smulConv_apply_univ`,
  `MeasureTheory.integrable_smulConv_iff`, `MeasureTheory.integral_smulConv` and
  `MeasureTheory.integral_smulConv_symm`: integrals and masses for the convolution.
* `MeasureTheory.Measure.dirac_smulConv`, `MeasureTheory.Measure.smulConv_dirac`,
  `MeasureTheory.Measure.dirac_smulConv_dirac`, `MeasureTheory.Measure.dirac_one_smulConv`: point
  masses.
* `MeasureTheory.Measure.smulConv_eq_bind`: the convolution as a mixture of images of `ν`.
* `MeasureTheory.Measure.zero_smulConv`, `MeasureTheory.Measure.smulConv_zero`,
  `MeasureTheory.Measure.add_smulConv`, `MeasureTheory.Measure.smulConv_add`,
  `MeasureTheory.Measure.smulConv_smul_left`, `MeasureTheory.Measure.smulConv_smul_right`,
  `MeasureTheory.Measure.sum_smulConv`, `MeasureTheory.Measure.smulConv_sum`: linearity.
* `MeasureTheory.Measure.map_left_smulConv`, `MeasureTheory.Measure.map_smulConv_of_equivariant`:
  change of the acting set, and images under equivariant maps.
* `MeasureTheory.Measure.smulConv_assoc`: for s-finite `μ₂`,
  `(μ₁ ∗ₘ μ₂).smulConv ν = μ₁.smulConv (μ₂.smulConv ν)`.
* `MeasureTheory.Measure.bind_smulKernel`: `ν.bind μ.smulKernel = μ.smulConv ν`.
* `MeasureTheory.Measure.smulKernel_mconv`: the kernel of `μ₁ ∗ₘ μ₂` is the composition of the
  kernels.
* `ProbabilityTheory.IndepFun.map_smul_eq_map_smulConv_map₀`: the law of `g • x` for independent
  `g`, `x` with σ-finite law of `x`.

## References

* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Ergebnisse der Mathematik 62,
  Springer, 2016, §2.4.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

namespace Measure

variable {G H X Y : Type*} [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X]
  [MeasurableSpace Y]

section SMul

variable [SMul G X]

/-- The convolution of a measure `μ` on `G` and a measure `ν` on `X` along an action of `G` on `X`:
the image of the product measure under `(g, x) ↦ g • x`. It is zero if `ν` is not s-finite. -/
@[to_additive
  /-- The convolution of a measure `μ` on `G` and a measure `ν` on `X` along an additive action of
  `G` on `X`: the image of the product measure under `(g, x) ↦ g +ᵥ x`. It is zero if `ν` is not
  s-finite. -/]
noncomputable def smulConv (μ : Measure G) (ν : Measure X) : Measure X :=
  (μ.prod ν).map fun p : G × X ↦ p.1 • p.2

/-- The convolution is the image of the product measure under the action map. -/
@[to_additive /-- The convolution is the image of the product measure under the action map. -/]
theorem smulConv_def (μ : Measure G) (ν : Measure X) :
    μ.smulConv ν = (μ.prod ν).map fun p : G × X ↦ p.1 • p.2 :=
  (rfl)

/-- The convolution with a measure that is not s-finite is zero. -/
@[to_additive /-- The convolution with a measure that is not s-finite is zero. -/]
theorem smulConv_eq_zero_of_not_sfinite (μ : Measure G) {ν : Measure X} (hν : ¬ SFinite ν) :
    μ.smulConv ν = 0 := by
  rw [smulConv_def, prod_eq_zero_of_not_sfinite hν, Measure.map_zero]

/-- The zero measure on the left gives the zero convolution. -/
@[to_additive (attr := simp) /-- The zero measure on the left gives the zero convolution. -/]
theorem zero_smulConv (ν : Measure X) : (0 : Measure G).smulConv ν = 0 := by
  rw [smulConv_def, zero_prod, Measure.map_zero]

/-- The zero measure on the right gives the zero convolution. -/
@[to_additive (attr := simp) /-- The zero measure on the right gives the zero convolution. -/]
theorem smulConv_zero (μ : Measure G) : μ.smulConv (0 : Measure X) = 0 := by
  rw [smulConv_def, prod_zero, Measure.map_zero]

/-- The convolution of an s-finite measure on `G` with any measure on `X` is s-finite. -/
@[to_additive /-- The convolution of an s-finite measure on `G` with any measure on `X` is
  s-finite. -/]
instance sfinite_smulConv (μ : Measure G) (ν : Measure X) [SFinite μ] :
    SFinite (μ.smulConv ν) := by
  have := Measure.sFinite_prod_of_sFinite_left μ ν
  rw [smulConv_def]
  infer_instance

/-- The convolution of finite measures is finite. -/
@[to_additive /-- The convolution of finite measures is finite. -/]
instance isFiniteMeasure_smulConv (μ : Measure G) (ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : IsFiniteMeasure (μ.smulConv ν) := by
  rw [smulConv_def]; infer_instance

/-- The convolution of probability measures is a probability measure. -/
@[to_additive /-- The convolution of probability measures is a probability measure. -/]
instance isProbabilityMeasure_smulConv (μ : Measure G) (ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (μ.smulConv ν) := by
  rw [smulConv_def]; infer_instance

variable [MeasurableSMul₂ G X]

/-- For s-finite `ν`, the convolution mixes the images of `ν` under `g` with weight `μ`. -/
@[to_additive
  /-- For s-finite `ν`, the convolution mixes the images of `ν` under `g` with weight `μ`. -/]
theorem smulConv_eq_bind (μ : Measure G) (ν : Measure X) [SFinite ν] :
    μ.smulConv ν = μ.bind fun g ↦ ν.map (g • ·) :=
  map_uncurry_prod_eq_bind_map μ ν measurable_smul.aemeasurable

/-- For s-finite `ν`, integrate an a.e. measurable nonnegative function against the
convolution by integrating first over `x` and then over `g`. -/
@[to_additive /-- For s-finite `ν`, integrate an a.e. measurable nonnegative function against the
  convolution by integrating first over `x` and then over `g`. -/]
theorem lintegral_smulConv {μ : Measure G} {ν : Measure X} [SFinite ν] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (μ.smulConv ν)) :
    ∫⁻ x, f x ∂μ.smulConv ν = ∫⁻ g, ∫⁻ x, f (g • x) ∂ν ∂μ :=
  (lintegral_map' hf measurable_smul.aemeasurable).trans
    (lintegral_prod _ (hf.comp_measurable measurable_smul))

/-- For s-finite `μ` and `ν`, integrate an a.e. measurable nonnegative function against the
convolution by integrating first over `g` and then over `x`. -/
@[to_additive
  /-- For s-finite `μ` and `ν`, integrate an a.e. measurable nonnegative function against the
  convolution by integrating first over `g` and then over `x`. -/]
theorem lintegral_smulConv_symm {μ : Measure G} {ν : Measure X} [SFinite μ] [SFinite ν]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f (μ.smulConv ν)) :
    ∫⁻ x, f x ∂μ.smulConv ν = ∫⁻ x, ∫⁻ g, f (g • x) ∂μ ∂ν :=
  (lintegral_map' hf measurable_smul.aemeasurable).trans
    (lintegral_prod_symm _ (hf.comp_measurable measurable_smul))

/-- For s-finite `ν`, the convolution gives a measurable set `s` mass
`∫⁻ g, ν {x | g • x ∈ s} ∂μ`. -/
@[to_additive /-- For s-finite `ν`, the convolution gives a measurable set `s` mass
  `∫⁻ g, ν {x | g +ᵥ x ∈ s} ∂μ`. -/]
theorem smulConv_apply (μ : Measure G) (ν : Measure X) [SFinite ν] {s : Set X}
    (hs : MeasurableSet s) : μ.smulConv ν s = ∫⁻ g, ν {x | g • x ∈ s} ∂μ :=
  (map_apply measurable_smul hs).trans (prod_apply (measurable_smul hs))

/-- For s-finite `μ` and `ν`, the convolution gives a measurable set `s` mass
`∫⁻ x, μ {g | g • x ∈ s} ∂ν`. -/
@[to_additive /-- For s-finite `μ` and `ν`, the convolution gives a measurable set `s` mass
  `∫⁻ x, μ {g | g +ᵥ x ∈ s} ∂ν`. -/]
theorem smulConv_apply_symm (μ : Measure G) (ν : Measure X) [SFinite μ] [SFinite ν] {s : Set X}
    (hs : MeasurableSet s) : μ.smulConv ν s = ∫⁻ x, μ {g | g • x ∈ s} ∂ν :=
  (map_apply measurable_smul hs).trans (prod_apply_symm (measurable_smul hs))

/-- For s-finite `ν`, the total mass is the product of the two masses. -/
@[to_additive /-- For s-finite `ν`, the total mass is the product of the two masses. -/]
theorem smulConv_apply_univ (μ : Measure G) (ν : Measure X) [SFinite ν] :
    μ.smulConv ν Set.univ = μ Set.univ * ν Set.univ := by
  rw [smulConv_def, map_apply (by fun_prop) .univ, Set.preimage_univ, ← Set.univ_prod_univ,
    prod_prod]

/-- For s-finite `ν`, convolving `δ_g` with `ν` pushes `ν` forward by `x ↦ g • x`. -/
@[to_additive
  /-- For s-finite `ν`, convolving `δ_g` with `ν` pushes `ν` forward by `x ↦ g +ᵥ x`. -/]
theorem dirac_smulConv (g : G) (ν : Measure X) [SFinite ν] :
    (dirac g).smulConv ν = ν.map (g • ·) := by
  rw [smulConv_def, dirac_prod, map_map (by fun_prop) measurable_prodMk_left, Function.comp_def]

/-- Convolution with a point mass on the right is the image under the orbit map of the point. -/
@[to_additive /-- Convolution with a point mass on the right is the image under the orbit map of
  the point. -/]
theorem smulConv_dirac (μ : Measure G) (x : X) : μ.smulConv (dirac x) = μ.map (· • x) := by
  rw [smulConv_def, prod_dirac_eq_map, map_map (by fun_prop) measurable_prodMk_right,
    Function.comp_def]

/-- The convolution of two point masses is the point mass at `g • x`. -/
@[to_additive (attr := simp) /-- The convolution of two point masses is the point mass at
  `g +ᵥ x`. -/]
theorem dirac_smulConv_dirac (g : G) (x : X) :
    (dirac g).smulConv (dirac x) = dirac (g • x) := by
  rw [dirac_smulConv, map_dirac' (measurable_const_smul g)]

/-- The convolution is additive in the measure on `G`. -/
@[to_additive /-- The convolution is additive in the measure on `G`. -/]
theorem add_smulConv (μ₁ μ₂ : Measure G) (ν : Measure X) :
    (μ₁ + μ₂).smulConv ν = μ₁.smulConv ν + μ₂.smulConv ν := by
  by_cases hν : SFinite ν
  · ext s hs
    simp only [_root_.add_apply, smulConv_apply _ _ hs, lintegral_add_measure]
  · simp only [smulConv_eq_zero_of_not_sfinite _ hν, add_zero]

/-- The convolution is additive in the measure on `X`, for s-finite measures. -/
@[to_additive /-- The convolution is additive in the measure on `X`, for s-finite measures. -/]
theorem smulConv_add (μ : Measure G) (ν₁ ν₂ : Measure X) [SFinite ν₁] [SFinite ν₂] :
    μ.smulConv (ν₁ + ν₂) = μ.smulConv ν₁ + μ.smulConv ν₂ := by
  ext s hs
  simp only [_root_.add_apply, smulConv_apply _ _ hs]
  exact lintegral_add_left (measurable_measure_prodMk_left (measurable_smul hs)) _

/-- The convolution is homogeneous in the measure on `G`. -/
@[to_additive vaddConv_smul_left /-- The convolution is homogeneous in the measure on `G`. -/]
theorem smulConv_smul_left (c : ℝ≥0∞) (μ : Measure G) (ν : Measure X) :
    (c • μ).smulConv ν = c • μ.smulConv ν := by
  by_cases hν : SFinite ν
  · rw [smulConv_def, prod_smul_left, Measure.map_smul _ (by fun_prop),
      ← smulConv_def]
  · simp only [smulConv_eq_zero_of_not_sfinite _ hν, smul_zero]

/-- The convolution is homogeneous in the measure on `X`. -/
@[to_additive vaddConv_smul_right /-- The convolution is homogeneous in the measure on `X`. -/]
theorem smulConv_smul_right (c : ℝ≥0∞) (μ : Measure G) (ν : Measure X) :
    μ.smulConv (c • ν) = c • μ.smulConv ν := by
  by_cases hν : SFinite ν
  · rw [smulConv_def, prod_smul_right, Measure.map_smul _ (by fun_prop),
      ← smulConv_def]
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_smul, smulConv_zero]
    · have hcν : ¬ SFinite (c • ν) := fun _ ↦
        hν (sfinite_of_absolutelyContinuous (absolutelyContinuous_smul hc))
      simp only [smulConv_eq_zero_of_not_sfinite _ hν, smulConv_eq_zero_of_not_sfinite _ hcν,
        smul_zero]

/-- The convolution commutes with sums of measures on `G`. -/
@[to_additive /-- The convolution commutes with sums of measures on `G`. -/]
theorem sum_smulConv {ι : Type*} (μ : ι → Measure G) (ν : Measure X) :
    (Measure.sum μ).smulConv ν = Measure.sum fun i ↦ (μ i).smulConv ν := by
  by_cases hν : SFinite ν
  · rw [smulConv_def, prod_sum_left, map_sum (by fun_prop)]
    simp only [smulConv_def]
  · simp only [smulConv_eq_zero_of_not_sfinite _ hν, Measure.sum_zero]

/-- The convolution commutes with countable sums of s-finite measures on `X`. -/
@[to_additive /-- The convolution commutes with countable sums of s-finite measures on `X`. -/]
theorem smulConv_sum {ι : Type*} [Countable ι] (μ : Measure G) (ν : ι → Measure X)
    [∀ i, SFinite (ν i)] :
    μ.smulConv (Measure.sum ν) = Measure.sum fun i ↦ μ.smulConv (ν i) := by
  rw [smulConv_def, prod_sum_right, map_sum (by fun_prop)]
  simp only [smulConv_def]

omit [MeasurableSMul₂ G X] in
/-- Replacing the acting variable `g` by `f g`, where `f g` and `g` act in the same way almost
everywhere, does not change the convolution. For the inclusion `f` of a submonoid `G` of `H` this
says that a measure carried by `G` has the same convolution when it is read on `H`. -/
@[to_additive
  /-- Replacing the acting variable `g` by `f g`, where `f g` and `g` act in the same way almost
  everywhere, does not change the convolution. For the inclusion `f` of an additive submonoid `G`
  of `H` this says that a measure carried by `G` has the same convolution when it is read on
  `H`. -/]
theorem map_left_smulConv [SMul H X] [MeasurableSMul₂ H X] {μ : Measure G} {ν : Measure X}
    {f : G → H} (hf : AEMeasurable f μ) (h : ∀ᵐ p ∂μ.prod ν, f p.1 • p.2 = p.1 • p.2) :
    (μ.map f).smulConv ν = μ.smulConv ν := by
  by_cases hν : SFinite ν
  · have hprod : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
      simpa only [Measure.map_id] using map_prod_map_of_aemeasurable μ ν hf aemeasurable_id
    rw [smulConv_def, hprod, AEMeasurable.map_map_of_aemeasurable (f := Prod.map f id)
      (by fun_prop) (by fun_prop), smulConv_def]
    exact map_congr h
  · simp only [smulConv_eq_zero_of_not_sfinite _ hν]

/-- For s-finite `ν`, an almost everywhere equivariant map, a.e. measurable for both `ν` and
the convolution, carries the convolution to the convolution with the image of `ν`. -/
@[to_additive
  /-- For s-finite `ν`, an almost everywhere equivariant map, a.e. measurable for both `ν` and
  the convolution, carries the convolution to the convolution with the image of `ν`. -/]
theorem map_smulConv_of_equivariant [SMul G Y] [MeasurableSMul₂ G Y] {μ : Measure G}
    {ν : Measure X} [SFinite ν] {φ : X → Y} (hφ : AEMeasurable φ ν)
    (hφ' : AEMeasurable φ (μ.smulConv ν)) (h : ∀ᵐ p ∂μ.prod ν, φ (p.1 • p.2) = p.1 • φ p.2) :
    (μ.smulConv ν).map φ = μ.smulConv (ν.map φ) := by
  have hprod : μ.prod (ν.map φ) = (μ.prod ν).map (Prod.map id φ) := by
    simpa only [Measure.map_id] using map_prod_map_of_aemeasurable μ ν aemeasurable_id hφ
  rw [smulConv_def μ (ν.map φ), hprod, AEMeasurable.map_map_of_aemeasurable (f := Prod.map id φ)
    (by fun_prop) (by fun_prop), smulConv_def,
    AEMeasurable.map_map_of_aemeasurable hφ' (by fun_prop)]
  exact map_congr h

/-- For a measurable action and s-finite `μ`, the kernel sends `x` to the image of `μ`
under `g ↦ g • x`. Otherwise the kernel is zero.
When `μ` is a probability measure, this is the transition kernel of the random walk on `X`
with step law `μ`. The opposite action by right multiplication gives `multiplicativeWalk`. -/
@[to_additive
  /-- For a measurable action and s-finite `μ`, the kernel sends `x` to the image of `μ`
  under `g ↦ g +ᵥ x`. Otherwise the kernel is zero.
  When `μ` is a probability measure, this is the transition kernel of the random walk on `X`
  with step law `μ`. The opposite action by right addition gives `additiveWalk`. -/]
noncomputable def smulKernel (μ : Measure G) : Kernel X X :=
  (Kernel.id ×ₖ Kernel.const X μ).map fun p ↦ p.2 • p.1

omit [MeasurableSMul₂ G X] in
/-- The action kernel maps the product of the state and the increment by the action. -/
@[to_additive /-- The action kernel maps the product of the state and the increment by the
  action. -/]
theorem smulKernel_def (μ : Measure G) :
    (μ.smulKernel : Kernel X X) = (Kernel.id ×ₖ Kernel.const X μ).map fun p ↦ p.2 • p.1 :=
  (rfl)

/-- The kernel of `μ` sends `x` to the image of `μ` under the orbit map of `x`. -/
@[to_additive (attr := simp) /-- The kernel of `μ` sends `x` to the image of `μ` under the orbit
  map of `x`. -/]
theorem smulKernel_apply (μ : Measure G) [SFinite μ] (x : X) :
    μ.smulKernel x = μ.map (· • x) :=
  Kernel.map_id_prod_const_apply μ (fun p : X × G ↦ p.2 • p.1) (by fun_prop) x

/-- The mass that the kernel of `μ` at `x` gives to a measurable set `s` is `μ {g | g • x ∈ s}`. -/
@[to_additive /-- The mass that the kernel of `μ` at `x` gives to a measurable set `s` is
  `μ {g | g +ᵥ x ∈ s}`. -/]
theorem smulKernel_apply' (μ : Measure G) [SFinite μ] (x : X) {s : Set X} (hs : MeasurableSet s) :
    μ.smulKernel x s = μ {g | g • x ∈ s} := by
  rw [smulKernel_apply]; exact map_apply (measurable_smul_const x) hs

/-- The kernel of a finite measure is finite. -/
@[to_additive /-- The kernel of a finite measure is finite. -/]
instance isFiniteKernel_smulKernel (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteKernel (μ.smulKernel : Kernel X X) := by
  unfold smulKernel
  infer_instance

/-- The kernel of a probability measure is Markov. -/
@[to_additive /-- The kernel of a probability measure is Markov. -/]
instance isMarkovKernel_smulKernel (μ : Measure G) [IsProbabilityMeasure μ] :
    IsMarkovKernel (μ.smulKernel : Kernel X X) :=
  ⟨fun x ↦ by rw [smulKernel_apply]; infer_instance⟩

/-- The action kernel is always s-finite. -/
@[to_additive /-- The action kernel is always s-finite. -/]
instance isSFiniteKernel_smulKernel (μ : Measure G) :
    IsSFiniteKernel (μ.smulKernel : Kernel X X) := by
  unfold smulKernel
  infer_instance

omit [MeasurableSMul₂ G X] in
/-- The action kernel vanishes for a step law that is not s-finite. -/
@[to_additive /-- The action kernel vanishes for a step law that is not s-finite. -/]
theorem smulKernel_eq_zero_of_not_sfinite {μ : Measure G} (hμ : ¬ SFinite μ) :
    (μ.smulKernel : Kernel X X) = 0 := by
  ext1 x
  have : Nonempty X := ⟨x⟩
  rw [smulKernel_def, Kernel.prod_of_not_isSFiniteKernel_right _
    (mt Kernel.isSFiniteKernel_const.mp hμ), Kernel.map_zero]

/-- For s-finite `μ` and `ν`, the image of `ν` under the kernel of `μ` is their convolution. -/
@[to_additive (attr := simp) /-- For s-finite `μ` and `ν`, the image of `ν` under the kernel of `μ`
  is their convolution. -/]
theorem bind_smulKernel (μ : Measure G) (ν : Measure X) [SFinite μ] [SFinite ν] :
    ν.bind μ.smulKernel = μ.smulConv ν := by
  ext s hs
  simp only [bind_apply hs (Kernel.aemeasurable _), smulConv_apply_symm _ _ hs,
    smulKernel_apply' _ _ hs]

end SMul

section Monoid

/-- For a monoid acting on itself by left multiplication, the convolution along the action is the
convolution of measures on the monoid. -/
@[to_additive (attr := simp) /-- For an additive monoid acting on itself by left addition, the
  convolution along the action is the convolution of measures on the monoid. -/]
theorem smulConv_eq_mconv [Monoid G] (μ ν : Measure G) : μ.smulConv ν = μ ∗ₘ ν := by
  simp only [smulConv_def, mconv, smul_eq_mul]

section

variable [Monoid G] [MulAction G X] [MeasurableSMul₂ G X]

/-- The point mass at `1` is a left unit for the convolution with s-finite measures. -/
@[to_additive (attr := simp) /-- The point mass at `0` is a left unit for the convolution with
  s-finite measures. -/]
theorem dirac_one_smulConv (ν : Measure X) [SFinite ν] : (dirac (1 : G)).smulConv ν = ν := by
  simp only [dirac_smulConv, one_smul, Measure.map_id']

/-- The kernel of the point mass at `1` is the identity kernel. -/
@[to_additive (attr := simp) /-- The kernel of the point mass at `0` is the identity kernel. -/]
theorem smulKernel_dirac_one : ((dirac (1 : G)).smulKernel : Kernel X X) = Kernel.id := by
  ext1 x
  rw [smulKernel_apply, ← smulConv_dirac, dirac_one_smulConv, Kernel.id_apply]

end

variable [Monoid G] [SemigroupAction G X] [MeasurableSMul₂ G X] [MeasurableMul₂ G]

/-- For s-finite `μ₂`, acting by `μ₁ ∗ₘ μ₂` amounts to acting by `μ₂` and then by `μ₁`. -/
@[to_additive
  /-- For s-finite `μ₂`, acting by `μ₁ ∗ μ₂` amounts to acting by `μ₂` and then by `μ₁`. -/]
theorem smulConv_assoc (μ₁ μ₂ : Measure G) (ν : Measure X) [SFinite μ₂] :
    (μ₁ ∗ₘ μ₂).smulConv ν = μ₁.smulConv (μ₂.smulConv ν) := by
  by_cases hν : SFinite ν
  · refine ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_smulConv hf.aemeasurable, lintegral_smulConv hf.aemeasurable,
      lintegral_mconv (Measurable.lintegral_prod_right (by fun_prop))]
    refine lintegral_congr fun g ↦ ?_
    rw [lintegral_smulConv (f := fun x ↦ f (g • x)) (by fun_prop)]
    simp only [mul_smul]
  · simp only [smulConv_eq_zero_of_not_sfinite _ hν, smulConv_zero]

omit [MeasurableSMul₂ G X] in
/-- For s-finite `μ₁`, the kernel of `μ₁ ∗ₘ μ₂` is the kernel of `μ₂` followed by that of `μ₁`. -/
@[to_additive
  /-- For s-finite `μ₁`, the kernel of `μ₁ ∗ μ₂` is the kernel of `μ₂` followed by that of `μ₁`. -/]
theorem smulKernel_mconv (μ₁ μ₂ : Measure G) [SFinite μ₁] :
    ((μ₁ ∗ₘ μ₂).smulKernel : Kernel X X) = μ₁.smulKernel ∘ₖ μ₂.smulKernel := by
  by_cases hm : Measurable (fun p : X × G ↦ p.2 • p.1)
  case neg => simp only [smulKernel_def, Kernel.map_of_not_measurable _ hm, Kernel.comp_zero]
  have : MeasurableSMul₂ G X := ⟨hm.comp measurable_swap⟩
  by_cases h : SFinite μ₂
  · ext1 x
    rw [Kernel.comp_apply, smulKernel_apply, smulKernel_apply, ← smulConv_dirac, ← smulConv_dirac,
      bind_smulKernel, smulConv_assoc]
  · rw [mconv_eq_zero_of_not_sfinite_right _ h, smulKernel_eq_zero_of_not_sfinite h,
      Kernel.comp_zero]
    ext1 x
    simp

end Monoid

end Measure

section Integral

variable {G X F : Type*} [MeasurableSpace G] [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
  {μ : Measure G} {ν : Measure X} [SFinite ν] {f : X → F}

/-- For s-finite `ν`, an a.e. strongly measurable function for the convolution is integrable
if and only if its translates by `μ`-almost every `g` are integrable for `ν` and the integrals
of their norms are integrable for `μ`. -/
@[to_additive
  /-- For s-finite `ν`, an a.e. strongly measurable function for the convolution is integrable
  if and only if its translates by `μ`-almost every `g` are integrable for `ν` and the integrals
  of their norms are integrable for `μ`. -/]
theorem integrable_smulConv_iff [SeminormedAddGroup F]
    (hf : AEStronglyMeasurable f (μ.smulConv ν)) :
    Integrable f (μ.smulConv ν) ↔
      (∀ᵐ g ∂μ, Integrable (fun x ↦ f (g • x)) ν) ∧
        Integrable (fun g ↦ ∫ x, ‖f (g • x)‖ ∂ν) μ := by
  have hf' : AEStronglyMeasurable (fun p : G × X ↦ f (p.1 • p.2)) (μ.prod ν) :=
    hf.comp_measurable measurable_smul
  have hnorm : Integrable (fun x ↦ ‖f x‖) (μ.smulConv ν) ↔
      Integrable (fun p : G × X ↦ ‖f (p.1 • p.2)‖) (μ.prod ν) :=
    integrable_map_measure (continuous_norm.comp_aestronglyMeasurable hf)
      measurable_smul.aemeasurable
  rw [← hf.integrable_norm_iff, hnorm,
    integrable_prod_iff (continuous_norm.comp_aestronglyMeasurable hf')]
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  refine and_congr_left fun _ ↦ Filter.eventually_congr ?_
  filter_upwards [hf'.prodMk_left] with g hg using hg.integrable_norm_iff

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For s-finite `ν`, integrate an integrable function against the
convolution by integrating first over `x` and then over `g`. -/
@[to_additive /-- For s-finite `ν`, integrate an integrable function against the
  convolution by integrating first over `x` and then over `g`. -/]
theorem integral_smulConv (hf : Integrable f (μ.smulConv ν)) :
    ∫ x, f x ∂μ.smulConv ν = ∫ g, ∫ x, f (g • x) ∂ν ∂μ := by
  have hK : AEMeasurable (fun g : G ↦ ν.map (g • ·)) μ :=
    (TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry measurable_smul).aemeasurable
  rw [Measure.smulConv_eq_bind] at hf ⊢
  exact Measure.integral_bind_map hK (.of_forall fun g ↦ (measurable_const_smul g).aemeasurable) hf

/-- For s-finite `μ` and `ν`, integrate an integrable function against the
convolution by integrating first over `g` and then over `x`. -/
@[to_additive /-- For s-finite `μ` and `ν`, integrate an integrable function against the
  convolution by integrating first over `g` and then over `x`. -/]
theorem integral_smulConv_symm [SFinite μ] (hf : Integrable f (μ.smulConv ν)) :
    ∫ x, f x ∂μ.smulConv ν = ∫ x, ∫ g, f (g • x) ∂μ ∂ν :=
  (integral_map measurable_smul.aemeasurable hf.1).trans
    (integral_prod_symm _ (hf.comp_measurable measurable_smul))

end Integral

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- If `g` and `x` are independent and the law of `x` is σ-finite, the law of `g • x` is the
convolution of their laws. -/
@[to_additive
  /-- If `g` and `x` are independent and the law of `x` is σ-finite, the law of `g +ᵥ x` is the
  convolution of their laws. -/]
theorem IndepFun.map_smul_eq_map_smulConv_map₀ {Ω G X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    {P : Measure Ω} {g : Ω → G} {x : Ω → X}
    [SigmaFinite (P.map x)] (h : g ⟂ᵢ[P] x) (hg : AEMeasurable g P) (hx : AEMeasurable x P) :
    P.map (fun ω ↦ g ω • x ω) = (P.map g).smulConv (P.map x) := by
  have : IsFiniteMeasure P := h.symm.isFiniteMeasure_of_sigmaFinite_map hx
  rw [Measure.smulConv_def, ← (indepFun_iff_map_prod_eq_prod_map_map hg hx).1 h,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hg.prodMk hx), Function.comp_def]

/-- For a σ-finite initial law and steps each independent of the state they act on, the law
of successive actions is the ordered convolution of the laws. The last list entry acts first. -/
@[to_additive /-- For a σ-finite initial law and steps each independent of the state they act on,
  the law of successive additive actions is the ordered convolution of the laws. The last list
  entry acts first. -/]
theorem map_foldr_smul_eq_foldr_smulConv {Ω G X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace G] [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X]
    {P : Measure Ω} {x : Ω → X} [SigmaFinite (P.map x)] (l : List (Ω → G))
    (hx : AEMeasurable x P) (hg : ∀ g ∈ l, AEMeasurable g P)
    (hind : ∀ a g b, l = a ++ g :: b → g ⟂ᵢ[P] (fun ω ↦ b.foldr (fun k y ↦ k ω • y) (x ω))) :
    P.map (fun ω ↦ l.foldr (fun g y ↦ g ω • y) (x ω)) =
      l.foldr (fun g ν ↦ (P.map g).smulConv ν) (P.map x) := by
  suffices AEMeasurable (fun ω ↦ l.foldr (fun g y ↦ g ω • y) (x ω)) P ∧
      SigmaFinite (P.map (fun ω ↦ l.foldr (fun g y ↦ g ω • y) (x ω))) ∧
      P.map (fun ω ↦ l.foldr (fun g y ↦ g ω • y) (x ω)) =
        l.foldr (fun g ν ↦ (P.map g).smulConv ν) (P.map x) from this.2.2
  induction l with
  | nil => exact ⟨hx, inferInstanceAs (SigmaFinite (P.map x)), rfl⟩
  | cons g l ih =>
    obtain ⟨hm, hs, he⟩ := ih (fun k hk ↦ hg k (List.mem_cons_of_mem _ hk))
      (fun a k b e ↦ hind (g :: a) k b (by rw [e]; rfl))
    have hi := hind [] g l rfl
    have : IsFiniteMeasure P := hi.symm.isFiniteMeasure_of_sigmaFinite_map hm
    have hmg := hg g List.mem_cons_self
    simp only [List.foldr_cons]
    exact ⟨hmg.smul hm, inferInstance, (hi.map_smul_eq_map_smulConv_map₀ hmg hm).trans
      (congrArg (P.map g).smulConv he)⟩

end ProbabilityTheory
