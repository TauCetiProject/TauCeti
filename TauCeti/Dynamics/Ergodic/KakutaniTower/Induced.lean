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
The tower projection `TauCeti.towerProjection T (y, k) = T^[k] y` is a factor map from the tower
onto `(X, T, μ)` (`TauCeti.isFactorMap_towerProjection`): it sends the tower measure to `μ` and
intertwines the tower map with `T` almost everywhere. Every such system is thus a factor of the
tower built from its first-return map; no invertibility is needed.

The measure identity behind this is the level decomposition
`μ E = ∑' k, μ ({x | k < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)`
(`TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`), which for `E = univ` is Kac's
formula. It follows from the telescoping of `μ (E \ A)` along the first entrance to `A`
(`TauCeti.measure_eq_sum_preimage_firstEntrySet_inter_add`).

## Main definitions

* `TauCeti.returnHeight T A`: the positive return time to `A` as an `ℕ+`-valued height.
* `TauCeti.towerProjection T`: the projection `(y, k) ↦ T^[k] y` of a Kakutani tower.

## Main results

* `TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`: the level decomposition.
* `TauCeti.measurePreserving_towerProjection`: the projection sends the tower measure over the
  induced map to `μ`.
* `TauCeti.towerProjection_kakutaniTowerMap`: the projection intertwines the tower map with `T`
  on columns with finite return time.
* `TauCeti.isFactorMap_towerProjection`: the projection is a factor map.

## References

The converse tower representation of ClassicalErgodicTheory §0.4 in the Tau Ceti roadmap.
-/

public section

open MeasureTheory Set Filter Topology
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
    (((returnHeight T A x : ℕ) : ℕ) : ℕ∞) = positiveReturnTime T A x := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have h1 := one_le_positiveReturnTime T A x
  rw [← hn] at h1
  have hpos : 0 < n := Nat.one_le_cast.1 h1
  rw [returnHeight_def, ← hn, ENat.toNat_natCast, Nat.toPNat'_coe]
  simp [hpos]

/-- Where the return time is infinite, the height is `1`. -/
theorem returnHeight_of_eq_top {x : X} (h : positiveReturnTime T A x = ⊤) :
    returnHeight T A x = 1 := by
  rw [returnHeight_def, h, ENat.toNat_top]
  rfl

/-- The projection of a Kakutani tower to `X`: the level `k` of the column over `y` goes to
`T^[k] y`. -/
def towerProjection (T : X → X) (p : X × ℕ) : X :=
  T^[p.2] p.1

theorem towerProjection_def (T : X → X) (p : X × ℕ) : towerProjection T p = T^[p.2] p.1 :=
  (rfl)

/-- **The projection intertwines the tower map with `T`.** On the tower over the induced map with
the return time as height, `towerProjection T` turns the tower map into `T` at every point of a
column whose return time is finite. -/
theorem towerProjection_kakutaniTowerMap {p : X × ℕ} (hp : p ∈ kakutaniTowerSet (returnHeight T A))
    (hr : positiveReturnTime T A p.1 ≠ ⊤) :
    towerProjection T (kakutaniTowerMap (inducedMap T A) (returnHeight T A) p) =
      T (towerProjection T p) := by
  obtain ⟨y, k⟩ := p
  rw [mem_kakutaniTowerSet] at hp
  by_cases hk : k + 1 < (returnHeight T A y : ℕ)
  · rw [kakutaniTowerMap_of_lt hk, towerProjection_def, towerProjection_def,
      Function.iterate_succ_apply']
  · have hk' : (returnHeight T A y : ℕ) = k + 1 := by
      simp only at hp
      omega
    rw [kakutaniTowerMap_of_le (Nat.not_lt.1 hk), towerProjection_def, towerProjection_def,
      Function.iterate_zero_apply, ← Function.iterate_succ_apply' T k,
      inducedMap_eq_iterate_of_positiveReturnTime_eq
        ((coe_returnHeight_of_ne_top hr).symm.trans (by rw [hk']))]

/-- The points of `A` returning after time `k + 1`, whose `(k + 1)`-st iterate lies in `E`, are the
points of `A` whose first `k` steps avoid `A` and land in `E \ A`. -/
theorem preimage_firstEntrySet_sdiff_inter (E : Set X) (k : ℕ) :
    T ⁻¹' firstEntrySet T A (E \ A) k ∩ A =
      {x | ((k + 1 : ℕ) : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k + 1] ⁻¹' E := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, Set.mem_sdiff, mem_ofPred_eq,
    lt_positiveReturnTime_iff, ← Function.iterate_succ_apply]
  constructor
  · rintro ⟨⟨h, hE, hA'⟩, hx⟩
    refine ⟨⟨fun i hi hik hiA ↦ ?_, hx⟩, hE⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hik)) with hj | rfl
    · exact h j hj hiA
    · exact hA' hiA
  · rintro ⟨⟨h, hx⟩, hE⟩
    exact ⟨⟨fun i hi ↦ h (i + 1) (by omega) (by omega), hE, h (k + 1) (by omega) le_rfl⟩, hx⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- **Level decomposition.** For a measure-preserving map `T` of a finite measure space and a
measurable set `A` whose forward saturation has full measure, every measurable `E` satisfies
`μ E = ∑' k, μ ({x | k < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)`. -/
theorem measure_eq_tsum_lt_positiveReturnTime_inter_preimage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ)
    {E : Set X} (hE : MeasurableSet E) :
    μ E = ∑' k : ℕ, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E) := by
  set f : ℕ → ℝ≥0∞ := fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)
  have hEA : MeasurableSet (E \ A) := hE.diff hA
  -- the remainders avoid `A` before time `n`, so they shrink to a null set
  have hG (n : ℕ) : MeasurableSet (firstEntrySet T A univ n) :=
    measurableSet_firstEntrySet hT.measurable hA MeasurableSet.univ n
  have hanti : Antitone (firstEntrySet T A univ) := antitone_nat_of_succ_le fun n x hx ↦ by
    rw [mem_firstEntrySet_iff] at hx ⊢
    exact ⟨fun i hi ↦ hx.1 i (by omega), mem_univ _⟩
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hnull : μ (⋃ n, T^[n] ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl hU (measure_ne_top _ _), hsat, tsub_self]
  have hlim : Tendsto (fun n ↦ μ (firstEntrySet T A univ n)) atTop (𝓝 0) := by
    rw [← hnull, ← iInter_firstEntrySet_univ]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hG n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hrem : Tendsto (fun n ↦ μ (firstEntrySet T A (E \ A) n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ measure_mono fun x hx ↦ by
        rw [mem_firstEntrySet_iff] at hx ⊢
        exact ⟨hx.1, mem_univ _⟩
  -- telescoping `μ (E \ A)` along the splitting by `A`
  have htel (n : ℕ) : μ (E \ A) = ∑ k ∈ Finset.range n, f (k + 1) +
      μ (firstEntrySet T A (E \ A) n) := by
    simpa only [preimage_firstEntrySet_sdiff_inter] using
      measure_eq_sum_preimage_firstEntrySet_inter_add hT hA hEA n
  have hsum := (ENNReal.tendsto_nat_tsum fun k ↦ f (k + 1)).add hrem
  rw [add_zero] at hsum
  have hdiff : μ (E \ A) = ∑' k, f (k + 1) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr htel) hsum
  have hf0 : f 0 = μ (E ∩ A) := by
    simp only [f, Nat.cast_zero, Function.iterate_zero, preimage_id_eq, id_eq]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦
      ⟨⟨(zero_lt_one.trans_le (one_le_positiveReturnTime T A x)), h.2⟩, h.1⟩⟩
  rw [← measure_inter_add_sdiff E hA, hdiff, ← hf0]
  exact (tsum_eq_zero_add' CompleteLattice.summable).symm

/-- The return height is measurable. -/
theorem measurable_returnHeight (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable fun x ↦ (returnHeight T A x : ℕ) :=
  (measurable_of_countable fun r : ℕ∞ ↦ (r.toNat.toPNat' : ℕ)).comp
    (measurable_positiveReturnTime hT hA)

/-- The tower projection is measurable. -/
theorem measurable_towerProjection (hT : Measurable T) : Measurable (towerProjection T) :=
  measurable_from_prod_countable_left fun k ↦ hT.iterate k

/-- **The projection preserves the measure.** For a measure-preserving map `T` of a finite measure
space and a measurable set `A` whose forward saturation has full measure, the projection
`(y, k) ↦ T^[k] y` sends the tower measure over the induced map, with base measure
`μ.restrict A` and the return time as height, to `μ`. -/
theorem measurePreserving_towerProjection [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    MeasurePreserving (towerProjection T)
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) μ := by
  have hh := measurable_returnHeight hT.measurable hA
  have hP := measurable_towerProjection hT.measurable
  refine ⟨hP, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hP hE, kakutaniTowerMeasure_apply hh (hP hE),
    measure_eq_tsum_lt_positiveReturnTime_inter_preimage hT hA hsat hE]
  -- the levels agree off the null set of points of `A` that never return
  have hfin := hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet
  refine tsum_congr fun k ↦ ?_
  rw [Measure.restrict_apply' hA]
  refine measure_congr ?_
  filter_upwards [hfin] with x hx
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, towerProjection_def]
  refine ⟨fun ⟨⟨hE', hk⟩, hxA⟩ ↦ ⟨⟨?_, hxA⟩, hE'⟩, fun ⟨⟨hk, hxA⟩, hE'⟩ ↦ ⟨⟨hE', ?_⟩, hxA⟩⟩
  · rw [← coe_returnHeight_of_ne_top (hx hxA)]
    exact_mod_cast hk
  · rw [← coe_returnHeight_of_ne_top (hx hxA)] at hk
    exact_mod_cast hk

/-- **The tower over the induced map is an extension of the system.** For a measure-preserving
map `T` of a finite measure space and a measurable set `A` whose forward saturation has full
measure, the projection `(y, k) ↦ T^[k] y` is a factor map from the Kakutani tower over the
induced map on `(X, μ.restrict A)`, with the return time as height, onto `(X, T, μ)`. -/
theorem isFactorMap_towerProjection [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    IsFactorMap (towerProjection T) (kakutaniTowerMap (inducedMap T A) (returnHeight T A)) T
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) μ := by
  refine ⟨measurePreserving_towerProjection hT hA hsat, ?_⟩
  have hh := measurable_returnHeight hT.measurable hA
  have hfin := hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet
  -- the columns over points of `A` that never return form a null set of the tower
  have hbad : MeasurableSet {p : X × ℕ | positiveReturnTime T A p.1 = ⊤} :=
    ((measurable_positiveReturnTime hT.measurable hA).comp measurable_fst)
      (measurableSet_singleton ⊤)
  have hnull : kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)
      {p : X × ℕ | positiveReturnTime T A p.1 = ⊤} = 0 := by
    rw [kakutaniTowerMeasure_apply hh hbad]
    have h0 : μ.restrict A {y | positiveReturnTime T A y = ⊤} = 0 :=
      measure_mono_null (fun y (hy : positiveReturnTime T A y = ⊤) ↦
        show ¬ positiveReturnTime T A y ≠ ⊤ from not_not_intro hy)
        (ae_iff.1 ((ae_restrict_iff' hA).2 hfin))
    exact tsum_eq_zero_iff.2 fun k ↦ measure_mono_null (fun y hy ↦ hy.1) h0
  have htower : ∀ᵐ p ∂kakutaniTowerMeasure (μ.restrict A) (returnHeight T A),
      p ∈ kakutaniTowerSet (returnHeight T A) :=
    by rw [kakutaniTowerMeasure_def]; exact ae_restrict_mem (measurableSet_kakutaniTowerSet hh)
  filter_upwards [htower, measure_eq_zero_iff_ae_notMem.1 hnull] with p hp hr
  exact towerProjection_kakutaniTowerMap hp hr

end TauCeti
