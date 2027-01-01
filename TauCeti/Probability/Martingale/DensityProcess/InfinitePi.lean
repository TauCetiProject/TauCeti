/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Martingale.DensityProcess
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.ProductMeasure

/-!
# The density process of an infinite product measure

Let `μ i` and `ν i` be probability measures such that `μ i` has density `f i` with respect to
`ν i`. On the events that depend only on a finite set `I` of coordinates, the product of the `μ i`
has density `x ↦ ∏ i ∈ I, f i (x i)` with respect to the product of the `ν i`.

For a sequence of factors, the partial products `∏ i < n, f i (x i)` are therefore a density process
along the filtration of the first coordinates, and the dichotomy of
`TauCeti.Probability.Martingale.DensityProcess` applies to them. They converge almost surely
for the product of the `ν i`, to the density of the product of the `μ i`. The two products are
mutually singular exactly when the partial products tend to `0` almost surely for the product of the
`ν i`, and exactly when they tend to `∞` almost surely for the product of the `μ i`.

In statistical terms, `∏ i < n, f i (x i)` is the likelihood ratio of the first `n` observations.

## Main results

* `MeasureTheory.Measure.infinitePi_apply_eq_setLIntegral_prod`: the density on finitely many
  coordinates, for an arbitrary index type.
* `MeasureTheory.Measure.ae_tendsto_prod_range_rnDeriv_infinitePi`: the partial products converge to
  the density of the product measure.
* `MeasureTheory.Measure.infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_zero` and
  `MeasureTheory.Measure.infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_top`: the two
  criteria for mutual singularity.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2, for the dichotomy.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
-/

public section

open Filter Finset TauCeti.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- **The density of a product measure on finitely many coordinates.** If `μ i` has density `f i`
with respect to `ν i` for every `i` in a finite set `I`, then on the events that depend only on the
coordinates in `I` the product of the `μ i` has density `x ↦ ∏ i ∈ I, f i (x i)` with respect to the
product of the `ν i`. -/
theorem infinitePi_apply_eq_setLIntegral_prod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : ∀ i, X i → ℝ≥0∞} {I : Finset ι}
    (hf : ∀ i ∈ I, AEMeasurable (f i) (ν i)) (hμ : ∀ i ∈ I, μ i = (ν i).withDensity (f i))
    {s : Set (∀ i, X i)} (hs : MeasurableSet[MeasurableSpace.pi.comap I.restrict] s) :
    infinitePi μ s = ∫⁻ x in s, ∏ i ∈ I, f i (x i) ∂infinitePi ν := by
  obtain ⟨t, ht, rfl⟩ := hs
  have hpi : Measure.pi (fun i : I ↦ μ i) =
      (Measure.pi fun i : I ↦ ν i).withDensity fun y ↦ ∏ i : I, f i (y i) := by
    have (i : I) : SigmaFinite ((ν i).withDensity (f i)) := hμ i i.property ▸ inferInstance
    rw [← TauCeti.pi_withDensity₀ _ fun i : I ↦ hf i i.property]
    exact congrArg Measure.pi (funext fun i ↦ hμ i i.property)
  have hr : Measurable (I.restrict (π := X)) := Finset.measurable_restrict I
  have hprod : AEMeasurable (fun y : ∀ i : I, X i ↦ ∏ i : I, f i (y i))
      (Measure.pi fun i : I ↦ ν i) :=
    Finset.aemeasurable_fun_prod _ fun i _ ↦
      (hf i i.property).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  rw [← map_apply hr ht, infinitePi_map_restrict, hpi, withDensity_apply _ ht,
    ← infinitePi_map_restrict ν, restrict_map hr ht, lintegral_map' ?_ hr.aemeasurable]
  · exact lintegral_congr fun x ↦ Finset.prod_coe_sort I fun i ↦ f i (x i)
  · rw [← restrict_map hr ht, infinitePi_map_restrict]
    exact hprod.restrict

section Sequence

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {μ ν : ∀ n, Measure (X n)}
  {f : ∀ n, X n → ℝ≥0∞}

/-- The product of the densities of the coordinates `0, …, n` is measurable with respect to these
coordinates. -/
private theorem measurable_piLE_prod_Iic (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    Measurable[Filtration.piLE (X := X) n] fun x : ∀ n, X n ↦ ∏ i ∈ Iic n, f i (x i) :=
  Finset.measurable_fun_prod _ fun i hi ↦
    (hf i).comp <| (Filtration.adapted_piLE i).mono (Filtration.piLE.mono (mem_Iic.1 hi)) le_rfl

/-- Passing from the products over `i ≤ n` to those over `i < n` does not change the limit. -/
private theorem tendsto_prod_Iic_iff {g : ℕ → ℝ≥0∞} {l : Filter ℝ≥0∞} :
    Tendsto (fun n ↦ ∏ i ∈ Iic n, g i) atTop l ↔
      Tendsto (fun n ↦ ∏ i ∈ range n, g i) atTop l := by
  simp only [← Nat.range_succ_eq_Iic]
  exact tendsto_add_atTop_iff_nat (f := fun n ↦ ∏ i ∈ range n, g i) 1

/-- Almost everywhere equal functions of the coordinates agree at almost every point of the
product. -/
private theorem ae_infinitePi_forall_eval_eq [∀ n, IsProbabilityMeasure (ν n)]
    {g : ∀ n, X n → ℝ≥0∞} (h : ∀ n, f n =ᵐ[ν n] g n) :
    ∀ᵐ x ∂infinitePi ν, ∀ n, f n (x n) = g n (x n) :=
  ae_all_iff.2 fun n ↦ (measurePreserving_eval_infinitePi ν n).quasiMeasurePreserving.ae (h n)

/-- The products over the first coordinates form a density process along `Filtration.piLE`. -/
private theorem infinitePi_apply_eq_setLIntegral_prod_Iic [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, IsProbabilityMeasure (ν n)] (hf : ∀ n, Measurable (f n))
    (hμ : ∀ n, μ n = (ν n).withDensity (f n)) (n : ℕ) (s : Set (∀ n, X n))
    (hs : MeasurableSet[Filtration.piLE n] s) :
    infinitePi μ s = ∫⁻ x in s, ∏ i ∈ Iic n, f i (x i) ∂infinitePi ν := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  exact infinitePi_apply_eq_setLIntegral_prod (fun i _ ↦ (hf i).aemeasurable) (fun i _ ↦ hμ i) hs

/-- **Convergence of likelihood ratios.** Let the `μ n` be probability measures. If `μ n` has
density `f n` with respect to `ν n` for every `n`, then the partial products `∏ i < n, f i (x i)`
converge, for almost every `x` under the product of the `ν n`, to the density of the product of the
`μ n`. The product of the `μ n` need not be absolutely continuous: the limit is the density of its
absolutely continuous part. -/
theorem ae_tendsto_prod_range_rnDeriv_infinitePi [∀ n, IsProbabilityMeasure (μ n)]
    (hf : ∀ n, AEMeasurable (f n) (ν n)) (hμ : ∀ n, μ n = (ν n).withDensity (f n)) :
    ∀ᵐ x ∂infinitePi ν, Tendsto (fun n ↦ ∏ i ∈ range n, f i (x i)) atTop
      (𝓝 ((infinitePi μ).rnDeriv (infinitePi ν) x)) := by
  -- Unless all `ν n` are probability measures, their product is `0`.
  by_cases hν : ∀ n, IsProbabilityMeasure (ν n)
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hν]
  wlog hf' : ∀ n, Measurable (f n) generalizing f
  · have h := this (fun n ↦ (hf n).measurable_mk.aemeasurable)
      (fun n ↦ (hμ n).trans (withDensity_congr_ae (hf n).ae_eq_mk)) fun n ↦ (hf n).measurable_mk
    filter_upwards [h, ae_infinitePi_forall_eval_eq fun n ↦ (hf n).ae_eq_mk] with x hx hfx
    simpa only [hfx] using hx
  have hX := infinitePi_apply_eq_setLIntegral_prod_Iic hf' hμ
  have hconv := ae_tendsto_limsup_of_forall_setLIntegral_eq (measurable_piLE_prod_Iic hf') hX
  filter_upwards [(ae_add_measure_iff.1 hconv).2,
    limsup_ae_eq_rnDeriv Filtration.iSup_piLE (measurable_piLE_prod_Iic hf') hX] with x hx hlim
  exact tendsto_prod_Iic_iff.1 (hlim ▸ hx)

/-- **Singularity of product measures, seen from the reference measure.** Let the `μ n` be
probability measures. If `μ n` has density `f n` with respect to `ν n` for every `n`, then the
product measures are mutually singular if and only if the partial products `∏ i < n, f i (x i)` tend
to `0` for almost every `x` under the product of the `ν n`. -/
theorem infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_zero
    [∀ n, IsProbabilityMeasure (μ n)] (hf : ∀ n, AEMeasurable (f n) (ν n))
    (hμ : ∀ n, μ n = (ν n).withDensity (f n)) :
    infinitePi μ ⟂ₘ infinitePi ν ↔
      ∀ᵐ x ∂infinitePi ν, Tendsto (fun n ↦ ∏ i ∈ range n, f i (x i)) atTop (𝓝 0) := by
  rw [← rnDeriv_eq_zero]
  refine eventually_congr ?_
  filter_upwards [ae_tendsto_prod_range_rnDeriv_infinitePi hf hμ] with x hx
  exact ⟨fun h ↦ by simpa [h] using hx, tendsto_nhds_unique hx⟩

/-- **Singularity of product measures, seen from the weighted measure.** Let the `ν n` be
probability measures. If `μ n` has density `f n` with respect to `ν n` for every `n`, then the
product measures are mutually singular if and only if the partial products `∏ i < n, f i (x i)` tend
to `∞` for almost every `x` under the product of the `μ n`. -/
theorem infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_top
    [∀ n, IsProbabilityMeasure (ν n)] (hf : ∀ n, AEMeasurable (f n) (ν n))
    (hμ : ∀ n, μ n = (ν n).withDensity (f n)) :
    infinitePi μ ⟂ₘ infinitePi ν ↔
      ∀ᵐ x ∂infinitePi μ, Tendsto (fun n ↦ ∏ i ∈ range n, f i (x i)) atTop (𝓝 ∞) := by
  -- Unless all `μ n` are probability measures, their product is `0`.
  by_cases hμ' : ∀ n, IsProbabilityMeasure (μ n)
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure hμ']
  wlog hf' : ∀ n, Measurable (f n) generalizing f
  · rw [this (fun n ↦ (hf n).measurable_mk.aemeasurable)
      (fun n ↦ (hμ n).trans (withDensity_congr_ae (hf n).ae_eq_mk)) fun n ↦ (hf n).measurable_mk]
    have hac (n : ℕ) : μ n ≪ ν n := hμ n ▸ withDensity_absolutelyContinuous _ _
    refine eventually_congr ?_
    filter_upwards [ae_infinitePi_forall_eval_eq fun n ↦ (hac n).ae_eq (hf n).ae_eq_mk] with x hfx
    simp only [hfx]
  have hX := infinitePi_apply_eq_setLIntegral_prod_Iic hf' hμ
  have hconv := ae_tendsto_limsup_of_forall_setLIntegral_eq (measurable_piLE_prod_Iic hf') hX
  rw [mutuallySingular_iff_ae_limsup_eq_top Filtration.iSup_piLE (measurable_piLE_prod_Iic hf') hX]
  refine eventually_congr ?_
  filter_upwards [(ae_add_measure_iff.1 hconv).1] with x hx
  rw [← tendsto_prod_Iic_iff]
  exact ⟨fun h ↦ h ▸ hx, Tendsto.limsup_eq⟩

end Sequence

end MeasureTheory.Measure
