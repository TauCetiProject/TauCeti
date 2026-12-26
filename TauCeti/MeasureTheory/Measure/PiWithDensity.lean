/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# A finite product of weighted measures is the product measure with the product weight

`MeasureTheory.Measure.pi (fun i => (μ i).withDensity (f i))` is
`(MeasureTheory.Measure.pi μ).withDensity (fun x => ∏ i, f i (x i))`: putting a density on each
factor of a finite product measure is the same as putting the product of the densities on the
product measure.

As a consequence, a finite product of σ-finite measures absolutely continuous with respect to
σ-finite reference measures is absolutely continuous with respect to their product.

Weighting a product of copies of one σ-finite measure by a density invariant under a permutation
of the coordinates gives a measure invariant under that permutation. This is the exchangeability
of the weighted point ensembles of random matrix theory, whose densities are symmetric functions.

Mathlib has the two-factor versions `MeasureTheory.Measure.prod_withDensity₀` and
`MeasureTheory.Measure.prod_withDensity` but not the `MeasureTheory.Measure.pi` version, which is
what a coordinatewise weight on `ℝ^ι` needs. The motivating instance is the multivariate Gaussian,
whose product measure is Lebesgue measure on `ℝ^ι` weighted by the product of the one-dimensional
Gaussian densities.

The proof identifies the two measures on measurable boxes via `MeasureTheory.Measure.pi_eq`; the
box computation is `TauCeti.lintegral_fintype_prod_eq_prod₀` applied to the
indicator-truncated densities.

## Main statements

* `TauCeti.pi_withDensity₀`: the identification, for almost everywhere measurable densities.
* `TauCeti.pi_withDensity`: the same for measurable densities.
* `TauCeti.measurePreserving_comp_perm_withDensity_pi`: a coordinate permutation preserves a
  product measure weighted by a density invariant under it.
* `MeasureTheory.Measure.pi_eq_withDensity_prod_rnDeriv`: a finite product of σ-finite measures
  `μ i ≪ ν i` has the product of the densities `d(μ i)/d(ν i)` as its density.
* `MeasureTheory.Measure.map_removeNth_withDensity_pi`: if a measure on `Fin (n + 1)`-tuples has an
  almost everywhere measurable density with respect to a product of σ-finite measures, its marginal
  without the coordinate `i` has as density the integral of the density over this coordinate.
* `MeasureTheory.Measure.AbsolutelyContinuous.pi`: finite products preserve absolute continuity.
-/

public section

open MeasureTheory MeasureTheory.Measure

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)}

/-- **Coordinatewise densities multiply.** For a finite family of σ-finite measures `μ i` and
almost everywhere measurable densities `f i`, the product of the weighted measures
`(μ i).withDensity (f i)` is the product measure weighted by the product density
`x ↦ ∏ i, f i (x i)`.

The σ-finiteness assumption on the weighted factors is what `MeasureTheory.Measure.pi_eq` needs to
recognize the left-hand side as *the* product measure; it is automatic when the weighted factors
are finite (as for probability densities). -/
theorem pi_withDensity₀ (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (μ i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  -- On a measurable box the product density truncates coordinatewise.
  have hbox : ∀ x : ∀ i, α i, (Set.pi Set.univ s).indicator (fun x => ∏ i, f i (x i)) x
      = ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (Set.mem_univ_pi.1 hx i) (f i)).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ := not_forall.1 fun h => hx (Set.mem_univ_pi.2 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr hbox,
    lintegral_fintype_prod_eq_prod₀ μ fun i => (hf i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

/-- **Coordinatewise densities multiply**, for measurable densities; see
`TauCeti.pi_withDensity₀` for the almost everywhere measurable version. -/
theorem pi_withDensity (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, α i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) :=
  pi_withDensity₀ μ fun i => (hf i).aemeasurable

/-- Weighting a product measure by a density invariant under a permutation `σ` of the
coordinates gives a measure invariant under `σ`. No measurability of the density is needed. -/
theorem measurePreserving_comp_perm_withDensity_pi {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} [SigmaFinite ν] {f : (ι → γ) → ℝ≥0∞} {σ : Equiv.Perm ι}
    (hf : ∀ x, f (x ∘ σ) = f x) :
    MeasurePreserving (fun x : ι → γ ↦ x ∘ σ) ((Measure.pi fun _ ↦ ν).withDensity f)
      ((Measure.pi fun _ ↦ ν).withDensity f) := by
  let e : (ι → γ) ≃ᵐ (ι → γ) := MeasurableEquiv.arrowCongr' σ.symm (.refl γ)
  have he : ⇑e = fun x ↦ x ∘ σ := MeasurableEquiv.coe_arrowCongr'_symm_refl σ
  have hpi : MeasurePreserving e (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_arrowCongr' (fun _ ↦ ν) (fun _ ↦ ν) σ.symm (.refl γ) fun _ ↦ .id ν
  have hfe : f ∘ e = f := funext fun x ↦ by rw [Function.comp_apply, he, hf]
  refine he ▸ ⟨e.measurable, ?_⟩
  conv_lhs => rw [← hfe]
  rw [e.measurableEmbedding.map_withDensity_comp, hpi.map_eq]

end TauCeti

namespace MeasureTheory.Measure

/-- A finite product of σ-finite measures `μ i ≪ ν i`, with `ν i` σ-finite, is the product of the
`ν i` weighted by the product of the densities `d(μ i)/d(ν i)`. -/
theorem pi_eq_withDensity_prod_rnDeriv {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ = (Measure.pi ν).withDensity fun x => ∏ i, (μ i).rnDeriv (ν i) (x i) := by
  have hμ (i : ι) : (ν i).withDensity ((μ i).rnDeriv (ν i)) = μ i :=
    withDensity_rnDeriv_eq _ _ (h i)
  let (i : ι) : SigmaFinite ((ν i).withDensity ((μ i).rnDeriv (ν i))) := by
    rw [hμ]
    infer_instance
  rw [← TauCeti.pi_withDensity _ fun i => measurable_rnDeriv _ _]
  exact congrArg Measure.pi (funext fun i => (hμ i).symm)

/-- **Integrating out one coordinate**: if a measure on `Fin (n + 1)`-tuples has an almost
everywhere measurable density `f` with respect to a product of σ-finite measures, then its image
under forgetting the coordinate `i` has as density the integral of `f` over this coordinate. -/
theorem map_removeNth_withDensity_pi {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n + 1)) {f : (∀ i, α i) → ℝ≥0∞} (hf : AEMeasurable f (Measure.pi μ)) :
    ((Measure.pi μ).withDensity f).map i.removeNth =
      (Measure.pi fun j ↦ μ (i.succAbove j)).withDensity
        fun x ↦ ∫⁻ y, f (i.insertNth y x) ∂μ i := by
  -- Split the tuples into the remaining coordinates and the coordinate `i`.
  let e := (MeasurableEquiv.piFinSuccAbove α i).trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e (Measure.pi μ)
      ((Measure.pi fun j ↦ μ (i.succAbove j)).prod (μ i)) :=
    measurePreserving_swap.comp (measurePreserving_piFinSuccAbove μ i)
  have hf' : AEMeasurable (fun z ↦ f (e.symm z))
      ((Measure.pi fun j ↦ μ (i.succAbove j)).prod (μ i)) :=
    hf.comp_quasiMeasurePreserving (he.symm e).quasiMeasurePreserving
  have hfst : Prod.fst ∘ e = i.removeNth := by
    ext x j
    simp [e]
  have hsymm (x : ∀ j, α (i.succAbove j)) (y : α i) : e.symm (x, y) = i.insertNth y x := by
    rw [e.symm_apply_eq]
    simp [e]
  have hmap : ((Measure.pi μ).withDensity f).map e =
      ((Measure.pi fun j ↦ μ (i.succAbove j)).prod (μ i)).withDensity fun z ↦ f (e.symm z) := by
    rw [e.map_withDensity, he.map_eq]
  rw [← hfst, ← Measure.map_map measurable_fst e.measurable, hmap, ← Measure.fst,
    fst_withDensity_prod hf']
  simp only [hsymm]

/-- Finite products preserve absolute continuity between σ-finite measures. -/
theorem AbsolutelyContinuous.pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  rw [pi_eq_withDensity_prod_rnDeriv h]
  exact withDensity_absolutelyContinuous _ _

end MeasureTheory.Measure
