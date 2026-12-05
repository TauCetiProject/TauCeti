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
* `TauCeti.backwardHittingTime_eq_zero_iff`, `TauCeti.iterate_toNat_backwardHittingTime_mem` and
  `TauCeti.fst_kakutaniTowerSection_mem`: where the backward hitting time and the section land.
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
  fun x ↦ Function.hittingAfter (fun n ↦ T.symm^[n] x) A 0

theorem backwardHittingTime_def (T : X ≃ᵐ X) (A : Set X) :
    backwardHittingTime T A = fun x ↦ Function.hittingAfter (fun n ↦ T.symm^[n] x) A 0 :=
  (rfl)

/-- The backward hitting time is at most `k` when the backward orbit is in `A` at time `k`. -/
theorem backwardHittingTime_le_of_mem {x : X} {k : ℕ} (hx : T.symm^[k] x ∈ A) :
    backwardHittingTime T A x ≤ k := by
  rw [backwardHittingTime_def]
  exact Function.hittingAfter_le_of_mem (Nat.zero_le k) hx

/-- The backward hitting time is `∞` exactly when the backward orbit never visits `A`. -/
theorem backwardHittingTime_eq_top_iff {x : X} :
    backwardHittingTime T A x = ⊤ ↔ ∀ k, T.symm^[k] x ∉ A := by
  rw [backwardHittingTime_def]
  exact Function.hittingAfter_eq_top_iff.trans <| forall_congr' fun k ↦ by simp

/-- At a finite backward hitting time, the backward orbit is in `A`. -/
theorem iterate_toNat_backwardHittingTime_mem {x : X} (h : backwardHittingTime T A x ≠ ⊤) :
    T.symm^[(backwardHittingTime T A x).toNat] x ∈ A := by
  have hmem : T.symm^[(backwardHittingTime T A x).untopA] x ∈ A :=
    Function.hittingAfter_mem_of_ne_top (f := fun n ↦ T.symm^[n] x) (A := A) (t₀ := 0) h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  simpa [← hn] using hmem

/-- The backward hitting time is `0` exactly at the points of `A`. -/
@[simp]
theorem backwardHittingTime_eq_zero_iff {x : X} : backwardHittingTime T A x = 0 ↔ x ∈ A := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simpa using backwardHittingTime_le_of_mem (k := 0) hx⟩
  simpa [h] using iterate_toNat_backwardHittingTime_mem (T := T) (A := A) (x := x) (by simp [h])

/-- The backward hitting time of `T^[k] y` is `k` when `y ∈ A` and `y` has not returned to `A` by
time `k`. -/
theorem backwardHittingTime_iterate {y : X} (hy : y ∈ A) {k : ℕ}
    (hk : (k : ℕ∞) < positiveReturnTime T A y) :
    backwardHittingTime T A (T^[k] y) = k := by
  have h : T^[k] y ∈ {z | T.symm^[k] z ∈ A ∧ ∀ j < k, T.symm^[j] z ∉ A} := by
    rw [← mem_preimage, ← lt_positiveReturnTime_inter_eq_preimage T.symm_apply_apply A k]
    exact ⟨hk, hy⟩
  refine le_antisymm (backwardHittingTime_le_of_mem h.1) (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨j, hj, hjA⟩ := Function.hittingAfter_lt_iff.1 hlt
  exact h.2 j hj.2 hjA

/-- The backward hitting time to a measurable set is measurable. -/
theorem measurable_backwardHittingTime (hA : MeasurableSet A) :
    Measurable (backwardHittingTime T A) :=
  measurable_hittingAfter_iterate T.symm.measurable hA 0

/-- The section of the Kakutani tower over the induced map: `x` goes to `(T.symm^[k] x, k)`, where
`k` is the backward hitting time of `A` (taken to be `0` where it is infinite). -/
noncomputable def kakutaniTowerSection (T : X ≃ᵐ X) (A : Set X) (x : X) : X × ℕ :=
  (T.symm^[(backwardHittingTime T A x).toNat] x, (backwardHittingTime T A x).toNat)

theorem kakutaniTowerSection_def (T : X ≃ᵐ X) (A : Set X) (x : X) :
    kakutaniTowerSection T A x =
      (T.symm^[(backwardHittingTime T A x).toNat] x, (backwardHittingTime T A x).toNat) :=
  (rfl)

/-- Where the backward hitting time is finite, the section lands over a point of `A`. -/
theorem fst_kakutaniTowerSection_mem {x : X} (h : backwardHittingTime T A x ≠ ⊤) :
    (kakutaniTowerSection T A x).1 ∈ A :=
  iterate_toNat_backwardHittingTime_mem h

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
  simp_rw [funext (kakutaniTowerSection_def T A), ← kakutaniTowerProjection_mk T.symm]
  exact ((measurable_kakutaniTowerProjection T.symm.measurable).comp
    (measurable_id.prodMk hk)).prodMk hk

variable {μ : Measure X}

/-- The section undoes the projection almost everywhere for the tower measure over the induced
map, with the return time as height. -/
theorem kakutaniTowerSection_comp_kakutaniTowerProjection_ae_eq (hA : MeasurableSet A) :
    kakutaniTowerSection T A ∘ kakutaniTowerProjection T
      =ᵐ[kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)] id := by
  filter_upwards [ae_kakutaniTowerMeasure_mem_lt_positiveReturnTime T.measurable hA] with p hp
  exact kakutaniTowerSection_kakutaniTowerProjection hp.1 hp.2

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
  exact (Measure.map_congr (kakutaniTowerSection_comp_kakutaniTowerProjection_ae_eq hA)).trans
    Measure.map_id

/-- For a measure-preserving `T : X ≃ᵐ X` of a finite measure space and a measurable set `A` whose
forward saturation has full measure, the section sends almost every point into the tower over the
induced map, with the return time as height. -/
theorem ae_kakutaniTowerSection_mem_kakutaniTowerSet [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    ∀ᵐ x ∂μ, kakutaniTowerSection T A x ∈ kakutaniTowerSet (returnHeight T A) :=
  (measurePreserving_kakutaniTowerSection hT hA hsat).quasiMeasurePreserving.ae
    (ae_mem_kakutaniTowerSet _ (measurable_returnHeight T.measurable hA))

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
  have hl := kakutaniTowerSection_comp_kakutaniTowerProjection_ae_eq (μ := μ) (T := T) hA
  have hr : kakutaniTowerProjection T ∘ kakutaniTowerSection T A =ᵐ[μ] id :=
    .of_forall fun x ↦ kakutaniTowerProjection_kakutaniTowerSection x
  have hsec := measurePreserving_kakutaniTowerSection hT hA hsat
  obtain ⟨e, he, he'⟩ := exists_isomorphismModNull_of_ae hS.measurable hS.quasiMeasurePreserving
    T.measurable hT.quasiMeasurePreserving
    (.ofMeasurePreserving hF.measurePreserving hsec hl hr)
    (by rw [Mod0MeasureIso.ofMeasurePreserving_toFun]; exact hF.comp_ae_eq)
  exact ⟨e, he.trans (Mod0MeasureIso.ofMeasurePreserving_toFun _ _ _ _),
    he'.trans (Mod0MeasureIso.ofMeasurePreserving_invFun _ _ _ _)⟩

/-- **Converse tower representation.** A measure-preserving `T : X ≃ᵐ X` of a finite measure
space is isomorphic mod 0 to the Kakutani tower over its induced map on a measurable complete
section `A`, with base measure `μ.restrict A` and the return time as height. -/
theorem isIsomorphicModNull_kakutaniTower_of_isCompleteSection [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hcs : T.IsCompleteSection μ A) :
    IsIsomorphicModNull (kakutaniTowerMap (inducedMap T A) (returnHeight T A))
      (kakutaniTowerMeasure (μ.restrict A) (returnHeight T A)) T μ :=
  let ⟨e, _⟩ := exists_isomorphismModNull_kakutaniTowerProjection hT hA
    (hT.measure_iUnion_preimage_iterate_eq_measure_univ_of_isCompleteSection
      hA.nullMeasurableSet hcs)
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
