/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ProductMeasure

/-!
# Conditional expectation given finitely many coordinates of an infinite product

Let `μ = Measure.infinitePi P` be a product of probability measures and `F` a finite set of
indices. Given the coordinates in `F`, the conditional expectation of an integrable function `f`
integrates out the other coordinates: it is the function
`x ↦ ∫ f (F.piecewise x y) dμ(y)`, which keeps the coordinates of `x` in `F` and resamples the
others independently. The σ-algebra of events depending only on the coordinates in `F` is
Mathlib's `MeasureTheory.Filtration.piFinset F`.

## Main results

* `TauCeti.condExp_piFinset_infinitePi_ae_eq`: the conditional expectation given the coordinates
  in a finite set `F` is the partial integral over the coordinates outside `F`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The conditional expectation given the coordinates in `F` of a strongly measurable integrable
function is the partial integral over the other coordinates. -/
private theorem condExp_piFinset_infinitePi_ae_eq_of_stronglyMeasurable [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (P : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] (F : Finset ι) {f : (∀ i, X i) → E}
    (hf : StronglyMeasurable f) (hfi : Integrable f (Measure.infinitePi P)) :
    (Measure.infinitePi P)[f | Filtration.piFinset F] =ᵐ[Measure.infinitePi P]
      fun x ↦ ∫ y, f (F.piecewise x y) ∂Measure.infinitePi P := by
  set μ := Measure.infinitePi P
  have hmp := measurePreserving_piecewise_infinitePi P (F : Set ι)
  simp only [Finset.piecewise_coe] at hmp
  -- The resampled function is integrable for the product of two copies of `μ`.
  have hint : Integrable (fun z : (∀ i, X i) × (∀ i, X i) ↦ f (F.piecewise z.1 z.2))
      (μ.prod μ) :=
    (hmp.integrable_comp hfi.aestronglyMeasurable).2 hfi
  -- The partial integral is a function of the coordinates in `F` only.
  let ext : (∀ i : F, X i) → (∀ i, X i) → ∀ i, X i :=
    fun a y i ↦ if h : i ∈ F then a ⟨i, h⟩ else y i
  have hext : ∀ x y, F.piecewise x y = ext (F.restrict x) y := fun x y ↦ by
    funext i
    by_cases hi : i ∈ F <;> simp [ext, Finset.piecewise, hi]
  have hextm : Measurable fun z : (∀ i : F, X i) × (∀ i, X i) ↦ ext z.1 z.2 := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hi : i ∈ F <;> simp only [ext, hi, dite_true, dite_false] <;> fun_prop
  have hgm : StronglyMeasurable[Filtration.piFinset F]
      fun x ↦ ∫ y, f (F.piecewise x y) ∂μ := by
    simp_rw [hext]
    exact (StronglyMeasurable.integral_prod_right (f := fun a y ↦ f (ext a y))
      (hf.comp_measurable hextm)).comp_measurable (comap_measurable _)
  have hm : (Filtration.piFinset F : MeasurableSpace (∀ i, X i)) ≤ MeasurableSpace.pi :=
    Filtration.le _ F
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfi
    (fun _ _ _ ↦ hint.integral_prod_left.integrableOn) (fun s hs _ ↦ ?_)
    hgm.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  have hs : MeasurableSet (F.restrict ⁻¹' B) := Finset.measurable_restrict F hB
  -- Membership in an event depending on the coordinates in `F` is unchanged by resampling.
  have hmem : ∀ x y, F.piecewise x y ∈ F.restrict ⁻¹' B ↔ x ∈ F.restrict ⁻¹' B := fun x y ↦ by
    simp only [Set.mem_preimage]
    rw [show F.restrict (F.piecewise x y) = F.restrict x from funext fun i ↦ by simp]
  have hind : (F.restrict ⁻¹' B).indicator (fun x ↦ ∫ y, f (F.piecewise x y) ∂μ) =
      fun x ↦ ∫ y, (F.restrict ⁻¹' B).indicator f (F.piecewise x y) ∂μ := by
    funext x
    by_cases hx : x ∈ F.restrict ⁻¹' B
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x _).2 hx)]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x _).1 hx)]
  rw [← integral_indicator hs, ← integral_indicator hs, hind,
    ← integral_prod (fun z : (∀ i, X i) × (∀ i, X i) ↦
      (F.restrict ⁻¹' B).indicator f (F.piecewise z.1 z.2)) (hint.indicator
        (hmp.measurable hs)),
    ← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ (hfi.indicator hs).aestronglyMeasurable), hmp.map_eq]

/-- **Conditional expectation given finitely many coordinates.** Under a product `μ` of
probability measures, the conditional expectation of an integrable function `f` given the
coordinates in a finite set `F` is almost everywhere the partial integral
`x ↦ ∫ f (F.piecewise x y) dμ(y)`, which integrates out the coordinates outside `F`. -/
theorem condExp_piFinset_infinitePi_ae_eq [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (P : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] (F : Finset ι) {f : (∀ i, X i) → E}
    (hf : Integrable f (Measure.infinitePi P)) :
    (Measure.infinitePi P)[f | Filtration.piFinset F] =ᵐ[Measure.infinitePi P]
      fun x ↦ ∫ y, f (F.piecewise x y) ∂Measure.infinitePi P := by
  -- Replace `f` by a strongly measurable version; both sides change only on a null set.
  have hmp := measurePreserving_piecewise_infinitePi P (F : Set ι)
  simp only [Finset.piecewise_coe] at hmp
  have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hf.1.ae_eq_mk
  refine (condExp_congr_ae hf.1.ae_eq_mk).trans <|
    (condExp_piFinset_infinitePi_ae_eq_of_stronglyMeasurable P F hf.1.stronglyMeasurable_mk
      (hf.congr hf.1.ae_eq_mk)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hcomp] with x hx
  exact integral_congr_ae (hx.mono fun y hy ↦ hy.symm)

end TauCeti
