/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.ProductMeasure
import TauCeti.Order.Filter.AtTopBot.PartialProduct
import TauCeti.Probability.Martingale.DensityProcess
import TauCeti.Probability.Process.Adapted.PartialProduct
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.ProductMeasure.AlmostEverywhere
import TauCeti.Probability.ProductMeasure.WithDensity

/-!
# The density process of an infinite product measure

Let `μ n` and `ν n` be probability measures such that `μ n` has density `f n` with respect to `ν n`.
The partial products `∏ i < n, f i (x i)` are a density process of the product of the `μ n` with
respect to the product of the `ν n`, along the filtration of the first coordinates
(`TauCeti.MeasureTheory.Measure.infinitePi_apply_eq_setLIntegral_prod`), and the dichotomy of
`TauCeti.Probability.Martingale.DensityProcess` applies to them. They converge almost surely for the
product of the `ν n`, to the density of the absolutely continuous part of the product of the `μ n`.
The two products are mutually singular exactly when the partial products tend to `0` almost surely
for the product of the `ν n`, and exactly when they tend to `∞` almost surely for the product of the
`μ n`.

In statistical terms, `∏ i < n, f i (x i)` is the likelihood ratio of the first `n` observations.

## Main results

* `TauCeti.MeasureTheory.Measure.ae_tendsto_prod_range_rnDeriv_infinitePi`: the partial products
  converge to the density of the absolutely continuous part of the product measure.
* `TauCeti.MeasureTheory.Measure.infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_zero` and
  `TauCeti.MeasureTheory.Measure.infinitePi_mutuallySingular_iff_ae_tendsto_prod_range_top`: the two
  criteria for mutual singularity.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  Lemma 12.2, for the dichotomy.
* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
-/

public section

open Filter Finset MeasureTheory Measure
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory.Measure

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {μ ν : ∀ n, Measure (X n)}
  {f : ∀ n, X n → ℝ≥0∞}

/-- The products of the densities over the first coordinates are adapted to `Filtration.piLE`. -/
private theorem adapted_piLE_prod_Iic (hf : ∀ n, Measurable (f n)) :
    Adapted (Filtration.piLE (X := X)) fun n x ↦ ∏ i ∈ Iic n, f i (x i) :=
  Adapted.prod_Iic fun n ↦ (hf n).comp (Filtration.adapted_piLE n)

/-- The products over the first coordinates form a density process along `Filtration.piLE`. -/
private theorem infinitePi_apply_eq_setLIntegral_prod_Iic [∀ n, IsProbabilityMeasure (μ n)]
    [∀ n, IsProbabilityMeasure (ν n)] (hf : ∀ n, AEMeasurable (f n) (ν n))
    (hμ : ∀ n, μ n = (ν n).withDensity (f n)) (n : ℕ) (s : Set (∀ n, X n))
    (hs : MeasurableSet[Filtration.piLE n] s) :
    infinitePi μ s = ∫⁻ x in s, ∏ i ∈ Iic n, f i (x i) ∂infinitePi ν := by
  rw [Filtration.piLE_eq_comap_frestrictLe, Preorder.frestrictLe] at hs
  exact infinitePi_apply_eq_setLIntegral_prod (fun i _ ↦ hf i) (fun i _ ↦ hμ i) hs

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
  · simp [infinitePi_of_not_isProbabilityMeasure hν]
  wlog hf' : ∀ n, Measurable (f n) generalizing f
  · have h := this (fun n ↦ (hf n).measurable_mk.aemeasurable)
      (fun n ↦ (hμ n).trans (withDensity_congr_ae (hf n).ae_eq_mk)) fun n ↦ (hf n).measurable_mk
    filter_upwards [h, ae_forall_eval_infinitePi fun n ↦ (hf n).ae_eq_mk] with x hx hfx
    simpa only [hfx] using hx
  have hX := infinitePi_apply_eq_setLIntegral_prod_Iic hf hμ
  have hconv := ae_tendsto_limsup_of_forall_setLIntegral_eq (adapted_piLE_prod_Iic hf') hX
  filter_upwards [(ae_add_measure_iff.1 hconv).2,
    limsup_ae_eq_rnDeriv Filtration.iSup_piLE (adapted_piLE_prod_Iic hf') hX] with x hx hlim
  exact tendsto_prod_Iic_iff_tendsto_prod_range.1 (hlim ▸ hx)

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
  · simp [infinitePi_of_not_isProbabilityMeasure hμ']
  wlog hf' : ∀ n, Measurable (f n) generalizing f
  · rw [this (fun n ↦ (hf n).measurable_mk.aemeasurable)
      (fun n ↦ (hμ n).trans (withDensity_congr_ae (hf n).ae_eq_mk)) fun n ↦ (hf n).measurable_mk]
    have hac (n : ℕ) : μ n ≪ ν n := hμ n ▸ withDensity_absolutelyContinuous _ _
    refine eventually_congr ?_
    filter_upwards [ae_forall_eval_infinitePi fun n ↦ (hac n).ae_eq (hf n).ae_eq_mk] with x hfx
    simp only [hfx]
  have hX := infinitePi_apply_eq_setLIntegral_prod_Iic hf hμ
  have hconv := ae_tendsto_limsup_of_forall_setLIntegral_eq (adapted_piLE_prod_Iic hf') hX
  rw [mutuallySingular_iff_ae_limsup_eq_top Filtration.iSup_piLE (adapted_piLE_prod_Iic hf') hX]
  refine eventually_congr ?_
  filter_upwards [(ae_add_measure_iff.1 hconv).1] with x hx
  rw [← tendsto_prod_Iic_iff_tendsto_prod_range]
  exact ⟨fun h ↦ h ▸ hx, Tendsto.limsup_eq⟩

end TauCeti.MeasureTheory.Measure
