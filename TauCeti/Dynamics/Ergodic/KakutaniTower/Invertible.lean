/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.IsomorphicModNull
public import TauCeti.Dynamics.Ergodic.KakutaniTower.Induced
public import TauCeti.Dynamics.Ergodic.Rokhlin

/-!
# An invertible system is isomorphic to the tower over its induced map

Let `T : X ≃ᵐ X` preserve a finite measure `μ` and let `A` be a measurable set whose forward
saturation `⋃ n, T^[n] ⁻¹' A` has full measure, for instance a complete section
(`MeasurableEquiv.IsCompleteSection`), or any set of positive measure when `T` is ergodic. The
tower projection `(y, k) ↦ T^[k] y` from the Kakutani tower over the induced map
`TauCeti.inducedMap T A`, with the return time as height, is a factor map onto `(X, T, μ)`
(`TauCeti.isFactorMap_kakutaniTowerProjection`). For invertible `T` it is an isomorphism mod 0
(`TauCeti.exists_isomorphismModNull_kakutaniTowerProjection`).

The inverse is the tower section `TauCeti.kakutaniTowerSection T A`, which sends `x` to
`(T.symm^[k] x, k)` where `k` is the backward hitting time of `A`
(`TauCeti.backwardHittingTime T A`), the number of steps since the backward orbit of `x` last
visited `A`. The projection undoes the section at every point, and the section undoes the
projection at every point `(y, k)` of the tower with `y ∈ A` and `k` less than the return time of
`y`: there `T.symm^[j] (T^[k] y) = T^[k - j] y` misses `A` for `j < k`, since `y` has not returned
to `A` yet. This uses only injectivity of `T`.

## Main definitions

* `TauCeti.backwardHittingTime T A`: the least `k ≥ 0` with `T.symm^[k] x ∈ A`, or `∞`.
* `TauCeti.kakutaniTowerSection T A`: the inverse `x ↦ (T.symm^[k] x, k)` of the tower
  projection, with `k` the backward hitting time.

## Main results

* `TauCeti.kakutaniTowerProjection_kakutaniTowerSection`: the projection undoes the section.
* `TauCeti.kakutaniTowerSection_kakutaniTowerProjection`: the section undoes the projection on the
  columns over `A`, below the return time.
* `TauCeti.measurePreserving_kakutaniTowerSection`: the section sends `μ` to the tower measure.
* `TauCeti.exists_isomorphismModNull_kakutaniTowerProjection`: the projection and the section are
  the maps of an isomorphism mod 0 between the tower and `(X, T, μ)`.
* `TauCeti.isIsomorphicModNull_kakutaniTower_of_isCompleteSection` and
  `TauCeti.isIsomorphicModNull_kakutaniTower_of_ergodic`: the complete-section and ergodic cases.

## References

* S. Kakutani, *Induced measure preserving transformations*, Proc. Imp. Acad. Tokyo 19 (1943),
  635–641.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), the sections on
  induced transformations and Kakutani skyscrapers.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {A : Set X}

/-- The backward hitting time of `A` under `T`: the least `k ≥ 0` with `T.symm^[k] x ∈ A`, and
`∞` if there is none. It is Mathlib's hitting time of the backward orbit process. -/
noncomputable def backwardHittingTime (T : X ≃ᵐ X) (A : Set X) : X → ℕ∞ :=
  hittingAfter (fun n x ↦ T.symm^[n] x) A 0

theorem backwardHittingTime_def (T : X ≃ᵐ X) (A : Set X) :
    backwardHittingTime T A = hittingAfter (fun n x ↦ T.symm^[n] x) A 0 :=
  (rfl)

/-- The backward hitting time of `T^[k] y` is `k` when `y ∈ A` and `y` has not returned to `A` by
time `k`. -/
theorem backwardHittingTime_iterate {y : X} (hy : y ∈ A) {k : ℕ}
    (hk : (k : ℕ∞) < positiveReturnTime T A y) :
    backwardHittingTime T A (T^[k] y) = k := by
  have hl : LeftInverse T.symm T := T.symm_apply_apply
  have hle : backwardHittingTime T A (T^[k] y) ≤ k := by
    rw [backwardHittingTime_def]
    refine hittingAfter_le_of_mem (Nat.zero_le k) ?_
    simpa only [hl.iterate k y] using hy
  refine le_antisymm hle (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 (hlt.trans (ENat.natCast_lt_top k)).ne
  have hjk : j < k := by exact_mod_cast hj ▸ hlt
  have hmem' := hittingAfter_mem_set_of_ne_top (u := fun n x ↦ T.symm^[n] x) (s := A) (n := 0)
    (ω := T^[k] y) (hlt.trans (ENat.natCast_lt_top k)).ne
  rw [← backwardHittingTime_def, ← hj] at hmem'
  have hmem : T.symm^[j] (T^[k] y) ∈ A := by simpa using hmem'
  rw [hl.iterate_iterate_of_le hjk.le] at hmem
  exact lt_positiveReturnTime_iff.1 hk (k - j) (Nat.sub_pos_of_lt hjk) (Nat.sub_le k j) hmem

/-- The backward hitting time to a measurable set is measurable. -/
theorem measurable_backwardHittingTime (hA : MeasurableSet A) :
    Measurable (backwardHittingTime T A) := by
  rw [backwardHittingTime_def]
  exact fun s _ ↦ (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ _ le_rfl)
    (u := fun n x ↦ T.symm^[n] x) (fun i ↦ T.symm.measurable.iterate i) hA (n := 0)).measurable'
    (@Set.Countable.measurableSet (WithTop ℕ) _ _ s s.to_countable)

/-- The section of the Kakutani tower over the induced map: `x` goes to `(T.symm^[k] x, k)`, where
`k` is the backward hitting time of `A` (taken to be `0` where it is infinite). -/
noncomputable def kakutaniTowerSection (T : X ≃ᵐ X) (A : Set X) (x : X) : X × ℕ :=
  (T.symm^[(backwardHittingTime T A x).toNat] x, (backwardHittingTime T A x).toNat)

theorem kakutaniTowerSection_def (T : X ≃ᵐ X) (A : Set X) (x : X) :
    kakutaniTowerSection T A x =
      (T.symm^[(backwardHittingTime T A x).toNat] x, (backwardHittingTime T A x).toNat) :=
  (rfl)

/-- **The projection undoes the section**, at every point. -/
@[simp]
theorem kakutaniTowerProjection_kakutaniTowerSection (x : X) :
    kakutaniTowerProjection T (kakutaniTowerSection T A x) = x := by
  rw [kakutaniTowerSection_def, kakutaniTowerProjection_mk]
  exact (LeftInverse.iterate (f := T.symm) T.apply_symm_apply _) x

/-- **The section undoes the projection** at every point `(y, k)` with `y ∈ A` and `k` less than
the return time of `y`. -/
theorem kakutaniTowerSection_kakutaniTowerProjection {p : X × ℕ} (hp : p.1 ∈ A)
    (hk : (p.2 : ℕ∞) < positiveReturnTime T A p.1) :
    kakutaniTowerSection T A (kakutaniTowerProjection T p) = p := by
  obtain ⟨y, k⟩ := p
  have hl : LeftInverse T.symm T := T.symm_apply_apply
  rw [kakutaniTowerProjection_mk, kakutaniTowerSection_def, backwardHittingTime_iterate hp hk,
    ENat.toNat_natCast, hl.iterate k y]

/-- The tower section is measurable. -/
theorem measurable_kakutaniTowerSection (hA : MeasurableSet A) :
    Measurable (kakutaniTowerSection T A) := by
  have hk : Measurable fun x ↦ (backwardHittingTime T A x).toNat :=
    (measurable_of_countable ENat.toNat).comp (measurable_backwardHittingTime hA)
  have hit : Measurable fun q : X × ℕ ↦ T.symm^[q.2] q.1 :=
    measurable_from_prod_countable_left fun k ↦ T.symm.measurable.iterate k
  exact (hit.comp (measurable_id.prodMk hk)).prodMk hk

variable {μ : Measure X}

omit [MeasurableSpace X] in
/-- A point `(y, k)` of the tower with the return time as height has `k` less than the return time
of `y`; where the return time is infinite the height is `1` and the bound holds trivially. -/
theorem lt_positiveReturnTime_of_mem_kakutaniTowerSet {f : X → X} {p : X × ℕ}
    (hp : p ∈ kakutaniTowerSet (returnHeight f A)) :
    (p.2 : ℕ∞) < positiveReturnTime f A p.1 := by
  by_cases hr : positiveReturnTime f A p.1 = ⊤
  · rw [hr]
    exact ENat.natCast_lt_top _
  · rw [← coe_returnHeight_of_ne_top hr]
    exact_mod_cast (mem_kakutaniTowerSet.1 hp)

/-- For the tower measure over the induced map of a measurable `f`, with the return time as
height, almost every point `(y, k)` has `y ∈ A` and `k` less than the return time of `y`. -/
theorem ae_kakutaniTowerMeasure_mem_lt_positiveReturnTime {f : X → X} (hf : Measurable f)
    (hA : MeasurableSet A) :
    ∀ᵐ p ∂kakutaniTowerMeasure (μ.restrict A) (returnHeight f A),
      p.1 ∈ A ∧ (p.2 : ℕ∞) < positiveReturnTime f A p.1 := by
  filter_upwards [ae_mem_kakutaniTowerSet _ (measurable_returnHeight hf hA),
    ae_kakutaniTowerMeasure_of_ae (ae_restrict_mem hA)] with p hp hpA
  exact ⟨hpA, lt_positiveReturnTime_of_mem_kakutaniTowerSet hp⟩

/-- **The section preserves the measure.** For a measure-preserving `T : X ≃ᵐ X` of a finite
measure space and a measurable set `A` whose forward saturation has full measure, the section
sends `μ` to the tower measure over the induced map. -/
theorem measurePreserving_kakutaniTowerSection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    MeasurePreserving (kakutaniTowerSection T A) μ
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) := by
  have hP := measurePreserving_kakutaniTowerProjection hT hA hsat
  refine ⟨measurable_kakutaniTowerSection hA, ?_⟩
  conv_lhs => rw [← hP.map_eq]
  rw [Measure.map_map (measurable_kakutaniTowerSection hA) hP.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_kakutaniTowerMeasure_mem_lt_positiveReturnTime T.measurable hA] with p hp
  exact kakutaniTowerSection_kakutaniTowerProjection hp.1 hp.2

/-- **The tower over the induced map is isomorphic to the system.** For a measure-preserving
`T : X ≃ᵐ X` of a finite measure space and a measurable set `A` whose forward saturation has full
measure, the tower projection `(y, k) ↦ T^[k] y` and the tower section are the maps of an
isomorphism mod 0 from the Kakutani tower over the induced map on `(X, μ.restrict A)`, with the
return time as height, to `(X, T, μ)`. -/
theorem exists_isomorphismModNull_kakutaniTowerProjection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    ∃ e : IsomorphismModNull (kakutaniTowerMap (inducedMap T A) (returnHeight T A))
        (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) T μ,
      e.toFun = kakutaniTowerProjection T ∧ e.invFun = kakutaniTowerSection T A := by
  have hh := measurable_returnHeight T.measurable hA
  have hS := measurePreserving_kakutaniTowerMap (measurePreserving_inducedMap hT hA) hh
  have hF := isFactorMap_kakutaniTowerProjection hT hA hsat
  have hl : kakutaniTowerSection T A ∘ kakutaniTowerProjection T
      =ᵐ[kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)] id := by
    filter_upwards [ae_kakutaniTowerMeasure_mem_lt_positiveReturnTime T.measurable hA] with p hp
    exact kakutaniTowerSection_kakutaniTowerProjection hp.1 hp.2
  have hr : kakutaniTowerProjection T ∘ kakutaniTowerSection T A =ᵐ[μ] id :=
    .of_forall fun x ↦ kakutaniTowerProjection_kakutaniTowerSection x
  have hsec := measurePreserving_kakutaniTowerSection hT hA hsat
  obtain ⟨e, he, he'⟩ := exists_isomorphismModNull_of_ae hS.measurable hS.quasiMeasurePreserving
    T.measurable hT.quasiMeasurePreserving
    (.ofMeasurePreserving hF.measurePreserving hsec hl hr)
    (by rw [Mod0MeasureIso.ofMeasurePreserving_toFun]; exact hF.comp_ae_eq)
  exact ⟨e, he.trans (Mod0MeasureIso.ofMeasurePreserving_toFun _ _ _ _),
    he'.trans (Mod0MeasureIso.ofMeasurePreserving_invFun _ _ _ _)⟩

/-- A complete section of a measure-preserving `T : X ≃ᵐ X` of a finite measure space has a
forward saturation of full measure. -/
theorem measure_iUnion_preimage_iterate_eq_of_isCompleteSection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hcs : T.IsCompleteSection μ A) :
    μ (⋃ n, T^[n] ⁻¹' A) = μ univ := by
  have hcs' : T.symm.IsCompleteSection μ A := by
    refine MeasurableEquiv.isCompleteSection_iff.2 ?_
    filter_upwards [MeasurableEquiv.isCompleteSection_iff.1 hcs] with x ⟨k, hk⟩
    exact ⟨k, by simpa only [MeasurableEquiv.symm_symm, or_comm] using hk⟩
  have h := hT.symm.ae_exists_symm_iterate_mem hA.nullMeasurableSet hcs'
  simp only [MeasurableEquiv.symm_symm] at h
  refine measure_congr (ae_eq_univ.2 (measure_eq_zero_iff_ae_notMem.2 ?_))
  filter_upwards [h] with x ⟨k, hk⟩ hx
  exact hx (mem_iUnion.2 ⟨k, hk⟩)

/-- **Converse tower representation.** A measure-preserving `T : X ≃ᵐ X` of a finite measure
space is isomorphic mod 0 to the Kakutani tower over its induced map on a measurable complete
section `A`, with base measure `μ.restrict A` and the return time as height. -/
theorem isIsomorphicModNull_kakutaniTower_of_isCompleteSection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hcs : T.IsCompleteSection μ A) :
    IsIsomorphicModNull (kakutaniTowerMap (inducedMap T A) (returnHeight T A))
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) T μ :=
  let ⟨e, _⟩ := exists_isomorphismModNull_kakutaniTowerProjection hT hA
    (measure_iUnion_preimage_iterate_eq_of_isCompleteSection hT hA hcs)
  e.isIsomorphicModNull

/-- **Converse tower representation, ergodic case.** An ergodic `T : X ≃ᵐ X` of a finite measure
space is isomorphic mod 0 to the Kakutani tower over its induced map on any measurable set `A` of
positive measure, with base measure `μ.restrict A` and the return time as height. -/
theorem isIsomorphicModNull_kakutaniTower_of_ergodic [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    IsIsomorphicModNull (kakutaniTowerMap (inducedMap T A) (returnHeight T A))
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) T μ :=
  let ⟨e, _⟩ := exists_isomorphismModNull_kakutaniTowerProjection hT.toMeasurePreserving hA
    (hT.measure_iUnion_preimage_iterate_eq_measure_univ hA hμA)
  e.isIsomorphicModNull

end TauCeti
