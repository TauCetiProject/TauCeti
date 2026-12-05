/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.KakutaniTower
import TauCeti.Dynamics.Ergodic.InducedMap.Kac

/-!
# The Kakutani tower over an induced map

Let `T` be a measure-preserving map of a finite measure space `(X, μ)` and `A` a measurable set
whose forward saturation `⋃ n, T^[n] ⁻¹' A` has full measure. Build the Kakutani tower over the
induced map `TauCeti.inducedMap T A` on `(X, μ.restrict A)`, with the return time as height
(`TauCeti.returnHeight T A`, set to `1` where the return time is infinite, a null set of `A`).
The tower projection `TauCeti.kakutaniTowerProjection T (y, k) = T^[k] y` is a factor map from
the tower onto `(X, T, μ)` (`TauCeti.isFactorMap_kakutaniTowerProjection`): it sends the tower
measure to `μ` and intertwines the tower map with `T` almost everywhere. Every such system is thus
a factor of the tower built from its first-return map; no invertibility is needed.

So the tower has total mass `μ univ` (`TauCeti.kakutaniTowerMeasure_univ_returnHeight`), and the
projection is also a factor map between the normalized probabilities: from the normalized tower
measure `TauCeti.kakutaniTowerNormalizedMeasure` to `μ[|univ] = (μ univ)⁻¹ • μ`
(`TauCeti.isFactorMap_kakutaniTowerProjection_normalized`). The base may equally carry the
normalized restriction `(μ A)⁻¹ • μ.restrict A`, which the induced map preserves
(`TauCeti.isFactorMap_kakutaniTowerProjection_normalized_smul`).

The measure identity behind this is the level decomposition
`μ E = ∑' k, μ ({x | k < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)`
(`TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`), whose levels are those of the
tower.

## Main definitions

* `TauCeti.returnHeight T A`: the positive return time to `A` as an `ℕ+`-valued height.
* `TauCeti.kakutaniTowerProjection T`: the projection `(y, k) ↦ T^[k] y` of a Kakutani tower.

## Main results

* `TauCeti.measurePreserving_kakutaniTowerProjection`: the projection sends the tower measure
  over the induced map to `μ`.
* `TauCeti.kakutaniTowerProjection_kakutaniTowerMap`: the projection intertwines the tower map
  with `T` on columns with finite return time.
* `TauCeti.isFactorMap_kakutaniTowerProjection`: the projection is a factor map.
* `TauCeti.kakutaniTowerMeasure_univ_returnHeight`: the tower over the induced map has mass
  `μ univ`.
* `TauCeti.isFactorMap_kakutaniTowerProjection_normalized`,
  `TauCeti.isFactorMap_kakutaniTowerProjection_normalized_smul`: the normalized form of the factor
  map, with base measure `μ.restrict A` or `(μ A)⁻¹ • μ.restrict A`.

## References

* S. Kakutani, *Induced measure preserving transformations*, Proc. Imp. Acad. Tokyo 19 (1943),
  635–641.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), the sections on
  induced transformations and Kakutani skyscrapers.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X}

/-- The positive return time to `A` as a positive height: `positiveReturnTime T A x` where it is
finite, and `1` where it is infinite. -/
noncomputable def returnHeight (T : X → X) (A : Set X) (x : X) : ℕ+ :=
  (positiveReturnTime T A x).toNat.toPNat'

theorem returnHeight_def (T : X → X) (A : Set X) (x : X) :
    returnHeight T A x = (positiveReturnTime T A x).toNat.toPNat' :=
  (rfl)

/-- Where the return time is finite, the height is the return time. -/
theorem coe_returnHeight_of_ne_top {x : X} (h : positiveReturnTime T A x ≠ ⊤) :
    ((returnHeight T A x : ℕ) : ℕ∞) = positiveReturnTime T A x := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have h1 := one_le_positiveReturnTime T A x
  rw [← hn] at h1
  have hpos : 0 < n := Nat.one_le_cast.1 h1
  rw [returnHeight_def, ← hn, ENat.toNat_natCast, Nat.toPNat'_coe]
  simp [hpos]

/-- Where the return time is infinite, the height is `1`. -/
@[simp]
theorem returnHeight_of_eq_top {x : X} (h : positiveReturnTime T A x = ⊤) :
    returnHeight T A x = 1 := by
  rw [returnHeight_def, h, ENat.toNat_top, Nat.toPNat'_zero]

/-- A point `(y, k)` of the tower with the return time as height has `k` less than the return time
of `y`; where the return time is infinite the height is `1` and the bound holds trivially. -/
theorem lt_positiveReturnTime_of_mem_kakutaniTowerSet {p : X × ℕ}
    (hp : p ∈ kakutaniTowerSet (returnHeight T A)) :
    (p.2 : ℕ∞) < positiveReturnTime T A p.1 := by
  by_cases hr : positiveReturnTime T A p.1 = ⊤
  · rw [hr]
    exact ENat.natCast_lt_top _
  · rw [← coe_returnHeight_of_ne_top hr]
    exact_mod_cast (mem_kakutaniTowerSet.1 hp)

/-- The projection of a Kakutani tower to `X`: the level `k` of the column over `y` goes to
`T^[k] y`. -/
def kakutaniTowerProjection (T : X → X) (p : X × ℕ) : X :=
  T^[p.2] p.1

theorem kakutaniTowerProjection_def (T : X → X) (p : X × ℕ) :
    kakutaniTowerProjection T p = T^[p.2] p.1 :=
  (rfl)

@[simp]
theorem kakutaniTowerProjection_mk (T : X → X) (y : X) (k : ℕ) :
    kakutaniTowerProjection T (y, k) = T^[k] y :=
  (rfl)

/-- **The projection intertwines the tower map with `T`.** On the tower over the induced map with
the return time as height, `kakutaniTowerProjection T` turns the tower map into `T` at every point
of a column whose return time is finite. -/
theorem kakutaniTowerProjection_kakutaniTowerMap {p : X × ℕ}
    (hp : p ∈ kakutaniTowerSet (returnHeight T A)) (hr : positiveReturnTime T A p.1 ≠ ⊤) :
    kakutaniTowerProjection T (kakutaniTowerMap (inducedMap T A) (returnHeight T A) p) =
      T (kakutaniTowerProjection T p) := by
  obtain ⟨y, k⟩ := p
  rw [mem_kakutaniTowerSet] at hp
  by_cases hk : k + 1 < (returnHeight T A y : ℕ)
  · rw [kakutaniTowerMap_of_lt hk, kakutaniTowerProjection_mk, kakutaniTowerProjection_mk,
      Function.iterate_succ_apply']
  · have hk' : (returnHeight T A y : ℕ) = k + 1 := by
      simp only at hp
      omega
    rw [kakutaniTowerMap_of_le (Nat.not_lt.1 hk), kakutaniTowerProjection_mk,
      kakutaniTowerProjection_mk, Function.iterate_zero_apply, ← Function.iterate_succ_apply' T k,
      inducedMap_eq_iterate_of_positiveReturnTime_eq
        ((coe_returnHeight_of_ne_top hr).symm.trans (by rw [hk']))]

variable [MeasurableSpace X] {μ : Measure X}

/-- The return height is measurable. -/
theorem measurable_returnHeight (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable fun x ↦ (returnHeight T A x : ℕ) :=
  (measurable_of_countable fun r : ℕ∞ ↦ (r.toNat.toPNat' : ℕ)).comp
    (measurable_positiveReturnTime hT hA)

/-- For the tower measure over the induced map of a measurable `T`, with the return time as
height, almost every point `(y, k)` has `y ∈ A` and `k` less than the return time of `y`. -/
theorem ae_kakutaniTowerMeasure_mem_lt_positiveReturnTime (hT : Measurable T)
    (hA : MeasurableSet A) :
    ∀ᵐ p ∂kakutaniTowerMeasure (μ.restrict A) (returnHeight T A),
      p.1 ∈ A ∧ (p.2 : ℕ∞) < positiveReturnTime T A p.1 := by
  filter_upwards [ae_mem_kakutaniTowerSet _ (measurable_returnHeight hT hA),
    ae_kakutaniTowerMeasure_of_ae (ae_restrict_mem hA)] with p hp hpA
  exact ⟨hpA, lt_positiveReturnTime_of_mem_kakutaniTowerSet hp⟩

/-- The tower projection is measurable. -/
theorem measurable_kakutaniTowerProjection (hT : Measurable T) :
    Measurable (kakutaniTowerProjection T) :=
  measurable_from_prod_countable_left fun k ↦ hT.iterate k

/-- **The projection preserves the measure.** For a measure-preserving map `T` of a finite measure
space and a measurable set `A` whose forward saturation has full measure, the projection
`(y, k) ↦ T^[k] y` sends the tower measure over the induced map, with base measure
`μ.restrict A` and the return time as height, to `μ`. -/
theorem measurePreserving_kakutaniTowerProjection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    MeasurePreserving (kakutaniTowerProjection T)
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) μ := by
  have hh := measurable_returnHeight hT.measurable hA
  have hP := measurable_kakutaniTowerProjection hT.measurable
  refine ⟨hP, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hP hE, kakutaniTowerMeasure_apply hh (hP hE),
    measure_eq_tsum_lt_positiveReturnTime_inter_preimage hT hA hsat hE]
  -- the levels agree off the null set of points of `A` that never return
  have hfin := hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet
  refine tsum_congr fun k ↦ ?_
  rw [Measure.restrict_apply' hA]
  refine measure_congr ?_
  filter_upwards [hfin] with x hx
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, kakutaniTowerProjection_mk]
  refine ⟨fun ⟨⟨hE', hk⟩, hxA⟩ ↦ ⟨⟨?_, hxA⟩, hE'⟩, fun ⟨⟨hk, hxA⟩, hE'⟩ ↦ ⟨⟨hE', ?_⟩, hxA⟩⟩
  · rw [← coe_returnHeight_of_ne_top (hx hxA)]
    exact_mod_cast hk
  · rw [← coe_returnHeight_of_ne_top (hx hxA)] at hk
    exact_mod_cast hk

/-- **The tower over the induced map is an extension of the system.** For a measure-preserving
map `T` of a finite measure space and a measurable set `A` whose forward saturation has full
measure, the projection `(y, k) ↦ T^[k] y` is a factor map from the Kakutani tower over the
induced map on `(X, μ.restrict A)`, with the return time as height, onto `(X, T, μ)`. -/
theorem isFactorMap_kakutaniTowerProjection [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (kakutaniTowerProjection T)
      (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) μ := by
  refine ⟨measurePreserving_kakutaniTowerProjection hT hA hsat, ?_⟩
  have hfin := hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet
  -- the columns over points of `A` that never return form a null set of the tower
  filter_upwards [ae_mem_kakutaniTowerSet _ (measurable_returnHeight hT.measurable hA),
    ae_kakutaniTowerMeasure_of_ae ((ae_restrict_iff' hA).2 hfin)] with p hp hr
  exact kakutaniTowerProjection_kakutaniTowerMap hp hr

/-- **Mass of the tower over the induced map.** For a measure-preserving `T` of a finite measure
space and a measurable `A` whose forward saturation has full measure, the tower over the induced
map, with base measure `μ.restrict A` and the return time as height, has total mass `μ univ`. -/
theorem kakutaniTowerMeasure_univ_returnHeight [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    kakutaniTowerMeasure (μ.restrict A) (returnHeight T A) univ = μ univ := by
  have h := measurePreserving_kakutaniTowerProjection hT hA hsat
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ]

/-- **The normalized tower over the induced map is an extension of the normalized system.** For
a measure-preserving `T` of a finite measure space and a measurable `A` whose forward saturation
has full measure, the projection `(y, k) ↦ T^[k] y` is a factor map from the normalized Kakutani
tower over the induced map on `(X, μ.restrict A)`, with the return time as height, onto
`(X, T, μ[|univ])`. -/
theorem isFactorMap_kakutaniTowerProjection_normalized [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (kakutaniTowerProjection T)
      (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerNormalizedMeasure (μ.restrict A) (returnHeight T A)) μ[|univ] := by
  rw [kakutaniTowerNormalizedMeasure_eq_inv_smul, kakutaniTowerMeasure_univ_returnHeight hT hA hsat,
    ProbabilityTheory.cond, Measure.restrict_univ]
  exact (isFactorMap_kakutaniTowerProjection hT hA hsat).smul_measure (μ univ)⁻¹

/-- The normalized form with the normalized restriction `(μ A)⁻¹ • μ.restrict A` as base measure,
which the induced map preserves (`TauCeti.measurePreserving_inducedMap_smul`). -/
theorem isFactorMap_kakutaniTowerProjection_normalized_smul [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (kakutaniTowerProjection T)
      (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerNormalizedMeasure ((μ A)⁻¹ • μ.restrict A) (returnHeight T A)) μ[|univ] := by
  have hbase : kakutaniTowerNormalizedMeasure ((μ A)⁻¹ • μ.restrict A) (returnHeight T A) =
      kakutaniTowerNormalizedMeasure (μ.restrict A) (returnHeight T A) := by
    rcases eq_or_ne (μ A) 0 with hμA | hμA
    · simp [Measure.restrict_eq_zero.2 hμA]
    · exact kakutaniTowerNormalizedMeasure_smul _ _ (ENNReal.inv_ne_zero.2 (measure_ne_top μ A))
        (ENNReal.inv_ne_top.2 hμA)
  rw [hbase]
  exact isFactorMap_kakutaniTowerProjection_normalized hT hA hsat

end TauCeti
