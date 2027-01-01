/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The composition-product of a measure and a kernel, in the reversed coordinate order

Mathlib's `μ ⊗ₘ κ` records the joint law of "draw `q` from `μ`, then `p` from `κ q`" as a measure
on `V × Ω`, the base coordinate first. `μ.swapCompProd κ` is that same joint law written
on `Ω × V`, the kernel coordinate first, which is the order some product semigroups come in.

Everything Mathlib proves about `⊗ₘ` transports across the swap, and this file records the
transported statements that are awkward to reconstruct at each use: the mass of a measurable
rectangle, the integral of a general function, the monotonicity in the measure and the kernel, the
homogeneity in the measure, the second marginal of a Markov composition, and — for a nonempty
standard Borel kernel target — the converse, that *every* finite measure on `Ω × V` is such a
composition of its second marginal and its conditional kernel.

## Main declarations

* `MeasureTheory.Measure.swapCompProd`: the measure `(μ ⊗ₘ κ).map Prod.swap` on `Ω × V`, with
  `MeasureTheory.Measure.swapCompProd_prod` and `MeasureTheory.Measure.lintegral_swapCompProd`
  evaluating it.
* `AEMeasurable.lintegral_swapCompProd`: the inner integrals of the iterated integral are almost
  everywhere measurable for the base measure.
* `MeasureTheory.Measure.swapCompProd_mono`, `MeasureTheory.Measure.swapCompProd_smul_left`:
  monotonicity in the base measure and the kernel, and homogeneity in the base measure.
* `MeasureTheory.Integrable.integral_swapCompProd` and
  `MeasureTheory.Measure.integral_swapCompProd`: Fubini's theorem for the Bochner integral of a
  function integrable against `μ.swapCompProd κ`, with
  `MeasureTheory.Measure.setIntegral_swapCompProd_prod` for the integral over a rectangle.
* `MeasureTheory.Measure.swapCompProd_snd_condKernel`: every finite measure whose first
  coordinate is nonempty standard Borel is the `swapCompProd` of its second marginal and its
  conditional kernel, by disintegration.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory.Measure

variable {V Ω : Type*} [MeasurableSpace V] [MeasurableSpace Ω]

/-- The measure on `Ω × V` assembled from a measure `μ` on `V` and a kernel `κ` from `V` to
`Ω`: draw the `V` coordinate from `μ`, then the `Ω` coordinate from `κ`, and swap the pair. -/
def swapCompProd (μ : Measure V) (κ : Kernel V Ω) : Measure (Ω × V) :=
  (μ ⊗ₘ κ).map Prod.swap

/-- The assembled measure is the swap-map of Mathlib's composition-product measure. -/
theorem swapCompProd_def (μ : Measure V) (κ : Kernel V Ω) :
    μ.swapCompProd κ = (μ ⊗ₘ κ).map Prod.swap :=
  (rfl)

instance isFiniteMeasure_swapCompProd (μ : Measure V) [IsFiniteMeasure μ]
    (κ : Kernel V Ω) [IsFiniteKernel κ] : IsFiniteMeasure (μ.swapCompProd κ) := by
  rw [swapCompProd]
  infer_instance

/-- The mass an assembled measure gives to a measurable rectangle: integrate the kernel mass of
the first-coordinate side over the second-coordinate side. -/
theorem swapCompProd_prod (μ : Measure V) [SFinite μ] (κ : Kernel V Ω)
    [IsSFiniteKernel κ] {A : Set Ω} (hA : MeasurableSet A) {B : Set V} (hB : MeasurableSet B) :
    μ.swapCompProd κ (A ×ˢ B) = ∫⁻ q in B, κ q A ∂μ := by
  rw [swapCompProd, map_apply measurable_swap (hA.prod hB),
    Set.preimage_swap_prod, compProd_apply_prod hB hA]

/-- Integrating against an assembled measure means first integrating over the kernel fibre and
then over the base measure. -/
theorem lintegral_swapCompProd (μ : Measure V) [SFinite μ] (κ : Kernel V Ω)
    [IsSFiniteKernel κ] {f : Ω × V → ℝ≥0∞} (hf : AEMeasurable f (μ.swapCompProd κ)) :
    ∫⁻ y, f y ∂(μ.swapCompProd κ) = ∫⁻ q, ∫⁻ p, f (p, q) ∂(κ q) ∂μ := by
  rw [swapCompProd] at hf ⊢
  rw [lintegral_map' hf measurable_swap.aemeasurable, compProd,
    Kernel.lintegral_compProd₀ (f := fun z => f z.swap) _ _ _
      (hf.comp_measurable measurable_swap)]
  simp

/-- If `f` is almost everywhere measurable for an assembled measure, then its integral over the
kernel fibre is almost everywhere measurable for the base measure. -/
theorem _root_.AEMeasurable.lintegral_swapCompProd {μ : Measure V} [SFinite μ] {κ : Kernel V Ω}
    [IsSFiniteKernel κ] {f : Ω × V → ℝ≥0∞} (hf : AEMeasurable f (μ.swapCompProd κ)) :
    AEMeasurable (fun q ↦ ∫⁻ p, f (p, q) ∂κ q) μ := by
  rw [swapCompProd_def] at hf
  exact (hf.comp_measurable measurable_swap).lintegral_compProd

/-- The assembled measure is monotone in the base measure and in the kernel. Only the larger base
measure and the larger kernel have to be s-finite. -/
theorem swapCompProd_mono {μ ν : Measure V} [SFinite ν] {κ η : Kernel V Ω} [IsSFiniteKernel η]
    (hμν : μ ≤ ν) (hκη : ∀ᵐ q ∂μ, κ q ≤ η q) : μ.swapCompProd κ ≤ ν.swapCompProd η := by
  rw [swapCompProd_def, swapCompProd_def]
  exact map_mono (compProd_mono hμν hκη) measurable_swap

/-- Scaling the base measure scales the assembled measure. No finiteness is needed: if `μ` or `κ`
is not s-finite, then both sides are `0`. -/
theorem swapCompProd_smul_left (c : ℝ≥0∞) (μ : Measure V) (κ : Kernel V Ω) :
    (c • μ).swapCompProd κ = c • μ.swapCompProd κ := by
  rw [swapCompProd_def, swapCompProd_def, compProd_smul_left',
    Measure.map_smul _ measurable_swap.aemeasurable]

/-- If `f` is integrable against an assembled measure, then its integral over the kernel fibre is
integrable against the base measure. -/
theorem _root_.MeasureTheory.Integrable.integral_swapCompProd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure V} [SFinite μ] {κ : Kernel V Ω} [IsSFiniteKernel κ]
    {f : Ω × V → E} (hf : Integrable f (μ.swapCompProd κ)) :
    Integrable (fun q ↦ ∫ p, f (p, q) ∂κ q) μ := by
  rw [swapCompProd] at hf
  exact (hf.comp_measurable measurable_swap).integral_measure_compProd

/-- **Fubini's theorem for an assembled measure**: the Bochner integral of an integrable function
is obtained by integrating over the kernel fibre and then over the base measure. -/
theorem integral_swapCompProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} [SFinite μ] {κ : Kernel V Ω} [IsSFiniteKernel κ] {f : Ω × V → E}
    (hf : Integrable f (μ.swapCompProd κ)) :
    ∫ y, f y ∂(μ.swapCompProd κ) = ∫ q, ∫ p, f (p, q) ∂κ q ∂μ := by
  rw [swapCompProd] at hf ⊢
  rw [integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  exact integral_compProd (hf.comp_measurable measurable_swap)

/-- For an s-finite base measure and an s-finite kernel, the integral over a measurable rectangle of
a function which is integrable on it for the assembled measure is obtained by integrating over the
first-coordinate side against the kernel, and then over the second-coordinate side against the base
measure. -/
theorem setIntegral_swapCompProd_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure V} [SFinite μ] {κ : Kernel V Ω} [IsSFiniteKernel κ] {f : Ω × V → E}
    {A : Set Ω} (hA : MeasurableSet A) {B : Set V} (hB : MeasurableSet B)
    (hf : IntegrableOn f (A ×ˢ B) (μ.swapCompProd κ)) :
    ∫ y in A ×ˢ B, f y ∂(μ.swapCompProd κ) = ∫ q in B, ∫ p in A, f (p, q) ∂κ q ∂μ := by
  have h_emb : MeasurableEmbedding (Prod.swap : V × Ω → Ω × V) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [swapCompProd, h_emb.integrableOn_map_iff, Set.preimage_swap_prod] at hf
  rw [swapCompProd, h_emb.setIntegral_map, Set.preimage_swap_prod]
  exact setIntegral_compProd (f := fun p ↦ f p.swap) hB hA hf

/-- The second marginal of an assembled measure is the measure it was assembled from. -/
@[simp]
theorem snd_swapCompProd (μ : Measure V) [SFinite μ] (κ : Kernel V Ω) [IsMarkovKernel κ] :
    (μ.swapCompProd κ).snd = μ := by
  rw [swapCompProd, snd_map_swap, fst_compProd]

/-- **Every finite measure on `Ω × V` is assembled from its second marginal and its conditional
kernel.** The kernel is the conditional distribution of the first coordinate given the second,
which exists because `Ω` is a nonempty standard Borel space; it is a Markov kernel. -/
@[simp]
theorem swapCompProd_snd_condKernel [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure (Ω × V)) [IsFiniteMeasure μ] :
    μ.snd.swapCompProd (μ.map Prod.swap).condKernel = μ := by
  rw [swapCompProd, ← fst_map_swap, disintegrate,
    map_map measurable_swap measurable_swap, Prod.swap_swap_eq, map_id]

end MeasureTheory.Measure

end

end
