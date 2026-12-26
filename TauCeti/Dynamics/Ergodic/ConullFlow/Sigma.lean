/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
public import TauCeti.MeasureTheory.Measure.Sigma

/-!
# Disjoint unions of flows defined almost everywhere

Let `Φ i` be conull flows on `(X i, μ i)` for `i` in a countable type. The dependent sum `Σ i, X i`
with the measure `∑ i, (μ i).map (Sigma.mk i)`, whose restriction to each summand `X i` is `μ i`,
carries the componentwise conull flow `TauCeti.ConullFlow.sigma Φ`. For instance the flow of a
system of finitely many particles, the number of particles varying, is the disjoint union of the
flows for each number of particles.

A measure on the union is invariant exactly when each of its restrictions to the summands is
(`TauCeti.ConullFlow.measurePreserving_timeMap_sigma_iff`).

## Main definitions

* `TauCeti.ConullFlow.sigma`: the componentwise conull flow on a countable disjoint union.

## Main results

* `TauCeti.ConullFlow.timeMap_sigma`: its time-`t` map sends `⟨i, x⟩` to `⟨i, Φ_t x⟩`.
* `TauCeti.ConullFlow.measurePreserving_timeMap_sigma_iff`: invariant measures of the union.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

namespace ConullFlow

variable {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} (Φ : ∀ i, ConullFlow (μ i))

/-- The componentwise conull flow on the disjoint union of countably many conull flows. -/
noncomputable def sigma : ConullFlow (Measure.sum fun i ↦ (μ i).map (Sigma.mk i)) :=
  ofFamily (univ.sigma fun i ↦ (Φ i).carrier)
    (measurableSet_sigma_iff.2 fun i ↦ by
      simpa only [mk_preimage_sigma (mem_univ i)] using (Φ i).measurableSet_carrier)
    (Measure.sum_apply_eq_zero.2 fun i ↦ by
      rw [(measurableEmbedding_sigmaMk i).map_apply, preimage_compl, mk_preimage_sigma (mem_univ i),
        (Φ i).measure_compl_carrier])
    (fun t ↦ Sigma.map id fun i ↦ (Φ i).timeMap t)
    (measurable_prod_sigma_iff.2 fun i ↦
      (measurable_sigmaMk i).comp (Φ i).measurable_uncurry_timeMap)
    (fun t ↦ measurePreserving_sigmaMap_iff.2 fun i ↦ by
      simpa only [comap_sigmaMk_sum_map] using (Φ i).measurePreserving_timeMap t)
    (fun t p hp ↦ ⟨mem_univ _, (Φ p.1).mapsTo_timeMap t hp.2⟩)
    (fun p _ ↦ by simp [Sigma.map])
    fun a b p _ ↦ Sigma.ext rfl (heq_of_eq ((Φ p.fst).timeMap_add_apply a b p.snd))

/-- The carrier of a disjoint union consists of the points of the carriers of the components. -/
@[simp]
theorem carrier_sigma : (sigma Φ).carrier = univ.sigma fun i ↦ (Φ i).carrier :=
  carrier_ofFamily ..

/-- The time-`t` map of a disjoint union acts summand by summand. -/
theorem timeMap_sigma (t : ℝ) :
    (sigma Φ).timeMap t = Sigma.map id fun i ↦ (Φ i).timeMap t := by
  ext1 p
  by_cases hp : p ∈ univ.sigma fun i ↦ (Φ i).carrier
  · exact timeMap_ofFamily _ _ _ _ _ _ _ _ _ t hp
  · rw [timeMap_of_notMem t (by rwa [carrier_sigma])]
    have hp' : p.2 ∉ (Φ p.1).carrier := fun h ↦ hp ⟨mem_univ _, h⟩
    simp only [Sigma.map, timeMap_of_notMem t hp', id]

/-- The time-`t` map of a disjoint union sends `⟨i, x⟩` to `⟨i, Φ_t x⟩`. -/
@[simp]
theorem timeMap_sigma_mk (t : ℝ) (i : ι) (x : X i) :
    (sigma Φ).timeMap t ⟨i, x⟩ = ⟨i, (Φ i).timeMap t x⟩ :=
  congrFun (timeMap_sigma Φ t) ⟨i, x⟩

/-- **Invariant measures of a disjoint union.** A measure on a countable disjoint union is
preserved by the time-`t` map of the componentwise flow exactly when each of its restrictions to the
summands is preserved by the time-`t` map of the component. The measure need not be related to the
measures `μ i`. -/
theorem measurePreserving_timeMap_sigma_iff {t : ℝ} {ν : Measure (Σ i, X i)} :
    MeasurePreserving ((sigma Φ).timeMap t) ν ν ↔
      ∀ i, MeasurePreserving ((Φ i).timeMap t) (ν.comap (Sigma.mk i)) (ν.comap (Sigma.mk i)) := by
  rw [timeMap_sigma, measurePreserving_sigmaMap_iff]

end ConullFlow

end TauCeti
