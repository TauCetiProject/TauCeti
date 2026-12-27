/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Kakutani towers

For a map `S : Y → Y` and a height function `h : Y → ℕ+`, the Kakutani tower (skyscraper) over
`S` with height `h` lives on the set `TauCeti.kakutaniTowerSet h = {(y, k) | k < h y}` of
`Y × ℕ`: the level `k` of the column over `y` is `(y, k)`. The tower map
`TauCeti.kakutaniTowerMap S h` climbs a column, `(y, k) ↦ (y, k + 1)` while `k + 1 < h y`, and sends
the top `(y, h y - 1)` of a column to the bottom `(S y, 0)` of the column over `S y`.

For a measure `ν` on `Y`, the tower measure `TauCeti.kakutaniTowerMeasure ν h` is the product of
`ν` and counting measure on `ℕ`, restricted to the tower, and the normalized tower measure
`TauCeti.kakutaniTowerNormalizedMeasure ν h` is the tower measure divided by its total mass. Let `ν`
be s-finite and let `h` be measurable as a function to `ℕ`. If `S` preserves `ν`, the tower map
preserves the tower measure (`TauCeti.measurePreserving_kakutaniTowerMap`) and the normalized one;
no invertibility of `S` is needed. The total mass of the tower is `∫⁻ y, h y ∂ν`
(`TauCeti.kakutaniTowerMeasure_univ`); when it is finite and nonzero, the normalized tower measure
is a probability measure. For a height that is not measurable the total mass can differ from this
integral.

On the base `TauCeti.kakutaniTowerBase = {(y, k) | k = 0}`, the point `(y, 0)` returns at time
`h y` (`TauCeti.positiveReturnTime_kakutaniTowerMap`), and the induced map of the tower on its base
is `S`: `inducedMap (kakutaniTowerMap S h) kakutaniTowerBase (y, 0) = (S y, 0)`
(`TauCeti.inducedMap_kakutaniTowerMap`).

## Main definitions

* `TauCeti.kakutaniTowerSet`, `TauCeti.kakutaniTowerBase`, `TauCeti.kakutaniTowerMap`,
  `TauCeti.kakutaniTowerMeasure`, `TauCeti.kakutaniTowerNormalizedMeasure`.

## Main results

* `TauCeti.positiveReturnTime_kakutaniTowerMap`, `TauCeti.inducedMap_kakutaniTowerMap`.
* `TauCeti.kakutaniTowerMeasure_apply`: the tower measure of a measurable set, level by level.
* `TauCeti.measurePreserving_kakutaniTowerMap`,
  `TauCeti.measurePreserving_kakutaniTowerMap_normalizedMeasure`.
* `TauCeti.kakutaniTowerMeasure_univ`,
  `TauCeti.isProbabilityMeasure_kakutaniTowerNormalizedMeasure`.
* `TauCeti.kakutaniTowerNormalizedMeasure_eq_inv_smul`: the normalized tower measure is the tower
  measure divided by its total mass.
* `TauCeti.kakutaniTowerNormalizedMeasure_smul`: the normalized tower measure is unchanged by
  scaling the base measure by a constant `c ≠ 0, ∞`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {Y : Type*}

/-- The Kakutani tower over a height function `h`: the points `(y, k)` of `Y × ℕ` with
`k < h y`. -/
def kakutaniTowerSet (h : Y → ℕ+) : Set (Y × ℕ) :=
  {p | p.2 < (h p.1 : ℕ)}

/-- The base of a Kakutani tower: the level `0`. -/
def kakutaniTowerBase : Set (Y × ℕ) :=
  {p | p.2 = 0}

/-- The Kakutani tower map over `S` with height `h`: climb the column over `y` while
`k + 1 < h y`, and send the top of the column to the bottom of the column over `S y`. -/
def kakutaniTowerMap (S : Y → Y) (h : Y → ℕ+) (p : Y × ℕ) : Y × ℕ :=
  if p.2 + 1 < (h p.1 : ℕ) then (p.1, p.2 + 1) else (S p.1, 0)

theorem kakutaniTowerSet_def (h : Y → ℕ+) :
    kakutaniTowerSet h = {p : Y × ℕ | p.2 < (h p.1 : ℕ)} :=
  (rfl)

theorem kakutaniTowerBase_def : (kakutaniTowerBase : Set (Y × ℕ)) = {p | p.2 = 0} :=
  (rfl)

theorem kakutaniTowerMap_def (S : Y → Y) (h : Y → ℕ+) (p : Y × ℕ) :
    kakutaniTowerMap S h p = if p.2 + 1 < (h p.1 : ℕ) then (p.1, p.2 + 1) else (S p.1, 0) :=
  (rfl)

@[simp]
theorem mem_kakutaniTowerSet {h : Y → ℕ+} {p : Y × ℕ} :
    p ∈ kakutaniTowerSet h ↔ p.2 < (h p.1 : ℕ) :=
  Iff.rfl

@[simp]
theorem mem_kakutaniTowerBase {p : Y × ℕ} : p ∈ kakutaniTowerBase ↔ p.2 = 0 :=
  Iff.rfl

variable {S : Y → Y} {h : Y → ℕ+}

/-- Below the top of a column, the tower map climbs one level. -/
@[simp]
theorem kakutaniTowerMap_of_lt {y : Y} {k : ℕ} (hk : k + 1 < (h y : ℕ)) :
    kakutaniTowerMap S h (y, k) = (y, k + 1) := by
  rw [kakutaniTowerMap_def, ite_eq_left hk]

/-- At (or above) the top of a column, the tower map jumps to the bottom of the column over
`S y`. -/
@[simp]
theorem kakutaniTowerMap_of_le {y : Y} {k : ℕ} (hk : (h y : ℕ) ≤ k + 1) :
    kakutaniTowerMap S h (y, k) = (S y, 0) := by
  rw [kakutaniTowerMap_def, ite_eq_right (Nat.not_lt.2 hk)]

/-- The tower map sends the top of the column over `y` to the bottom of the column over `S y`. -/
theorem kakutaniTowerMap_top (y : Y) :
    kakutaniTowerMap S h (y, (h y : ℕ) - 1) = (S y, 0) :=
  kakutaniTowerMap_of_le (by omega)

/-- The tower map sends the tower into itself. -/
theorem mapsTo_kakutaniTowerMap : MapsTo (kakutaniTowerMap S h) (kakutaniTowerSet h)
    (kakutaniTowerSet h) := by
  rintro ⟨y, k⟩ -
  by_cases hk : k + 1 < (h y : ℕ)
  · rw [kakutaniTowerMap_of_lt hk, mem_kakutaniTowerSet]
    exact hk
  · rw [kakutaniTowerMap_of_le (Nat.not_lt.1 hk), mem_kakutaniTowerSet]
    exact (S y |> h).pos

/-- Starting from the base, the orbit climbs the column: `(y, 0) ↦ (y, j)` after `j < h y`
steps. -/
theorem iterate_kakutaniTowerMap_of_lt (y : Y) {j : ℕ} (hj : j < (h y : ℕ)) :
    (kakutaniTowerMap S h)^[j] (y, 0) = (y, j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih (by omega), kakutaniTowerMap_of_lt hj]

/-- After `h y` steps, the base point `(y, 0)` reaches the base point `(S y, 0)`. -/
theorem iterate_kakutaniTowerMap_height (y : Y) :
    (kakutaniTowerMap S h)^[h y] (y, 0) = (S y, 0) := by
  obtain ⟨m, hm⟩ : ∃ m, (h y : ℕ) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (h y).pos).symm⟩
  rw [hm, Function.iterate_succ_apply', iterate_kakutaniTowerMap_of_lt y (by omega),
    show m = (h y : ℕ) - 1 by omega, kakutaniTowerMap_top]

/-- **Return time to the base.** The base point `(y, 0)` returns to the base at time `h y`. -/
@[simp]
theorem positiveReturnTime_kakutaniTowerMap (y : Y) :
    positiveReturnTime (kakutaniTowerMap S h) kakutaniTowerBase (y, 0) = (h y : ℕ) := by
  rw [positiveReturnTime_eq_coe_iff (h y).pos]
  refine ⟨by rw [iterate_kakutaniTowerMap_height, mem_kakutaniTowerBase], fun i hi hiy ↦ ?_⟩
  rw [iterate_kakutaniTowerMap_of_lt y hiy, mem_kakutaniTowerBase]
  exact hi.ne'

/-- **The induced map of a Kakutani tower on its base is the base map.** -/
@[simp]
theorem inducedMap_kakutaniTowerMap (y : Y) :
    inducedMap (kakutaniTowerMap S h) kakutaniTowerBase (y, 0) = (S y, 0) := by
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq (positiveReturnTime_kakutaniTowerMap y),
    iterate_kakutaniTowerMap_height]

variable [MeasurableSpace Y]

/-- The tower measure: the product of `ν` and counting measure on `ℕ`, restricted to the tower. -/
noncomputable def kakutaniTowerMeasure (ν : Measure Y) (h : Y → ℕ+) : Measure (Y × ℕ) :=
  (ν.prod Measure.count).restrict (kakutaniTowerSet h)

theorem kakutaniTowerMeasure_def (ν : Measure Y) (h : Y → ℕ+) :
    kakutaniTowerMeasure ν h = (ν.prod Measure.count).restrict (kakutaniTowerSet h) :=
  (rfl)

theorem measurableSet_kakutaniTowerSet (hh : Measurable fun y ↦ (h y : ℕ)) :
    MeasurableSet (kakutaniTowerSet h) :=
  measurableSet_lt measurable_snd (hh.comp measurable_fst)

theorem measurableSet_kakutaniTowerBase : MeasurableSet (kakutaniTowerBase : Set (Y × ℕ)) :=
  measurable_snd (measurableSet_singleton 0)

theorem measurable_kakutaniTowerMap (hS : Measurable S) (hh : Measurable fun y ↦ (h y : ℕ)) :
    Measurable (kakutaniTowerMap S h) :=
  Measurable.ite (measurableSet_lt (measurable_snd.add_const 1) (hh.comp measurable_fst))
    (measurable_fst.prodMk (measurable_snd.add_const 1))
    ((hS.comp measurable_fst).prodMk measurable_const)

/-- A property holding `ν`-almost everywhere on the base holds almost everywhere on the tower. -/
theorem ae_kakutaniTowerMeasure_of_ae {ν : Measure Y} {P : Y → Prop} (hP : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ p ∂kakutaniTowerMeasure ν h, P p.1 := by
  rw [kakutaniTowerMeasure_def]
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hP)

/-- If the height is measurable, almost every point for the tower measure lies in the tower. -/
theorem ae_mem_kakutaniTowerSet (ν : Measure Y) (hh : Measurable fun y ↦ (h y : ℕ)) :
    ∀ᵐ p ∂kakutaniTowerMeasure ν h, p ∈ kakutaniTowerSet h := by
  rw [kakutaniTowerMeasure_def]
  exact ae_restrict_mem (measurableSet_kakutaniTowerSet hh)

variable {ν : Measure Y} [SFinite ν]

/-- **The tower measure level by level.** For an s-finite measure `ν` and a measurable height `h`,
the tower measure of a measurable set `E` is the sum over the levels `k` of the `ν`-measure of the
points `y` with `(y, k) ∈ E` and `k < h y`. -/
theorem kakutaniTowerMeasure_apply (hh : Measurable fun y ↦ (h y : ℕ)) {E : Set (Y × ℕ)}
    (hE : MeasurableSet E) :
    kakutaniTowerMeasure ν h E = ∑' k : ℕ, ν {y | (y, k) ∈ E ∧ k < (h y : ℕ)} := by
  rw [kakutaniTowerMeasure_def, Measure.restrict_apply hE,
    Measure.prod_apply_symm (hE.inter (measurableSet_kakutaniTowerSet hh)),
    lintegral_count]
  refine tsum_congr fun k ↦ congrArg ν (ext fun y ↦ ?_)
  simp

/-- For an s-finite measure `ν` and a measurable height `h`, the total mass of the tower is
`∫⁻ y, h y ∂ν`. -/
theorem kakutaniTowerMeasure_univ (hh : Measurable fun y ↦ (h y : ℕ)) :
    kakutaniTowerMeasure ν h univ = ∫⁻ y, ((h y : ℕ) : ℝ≥0∞) ∂ν := by
  rw [kakutaniTowerMeasure_apply hh MeasurableSet.univ]
  have := lintegral_enat_eq_tsum ν (f := fun y ↦ ((h y : ℕ) : ℕ∞)) fun k ↦ by
    simpa using measurableSet_lt measurable_const hh
  simp only [ENat.toENNReal_coe, Nat.cast_lt] at this
  simp [this]

omit [MeasurableSpace Y] in
/-- The level-`k` slice of the preimage of `E` under the tower map splits into the points climbing
to level `k + 1` inside `E` and the tops of columns of height `k + 1` sent into `E` at level `0`. -/
theorem slice_preimage_kakutaniTowerMap (E : Set (Y × ℕ)) (k : ℕ) :
    {y | (y, k) ∈ kakutaniTowerMap S h ⁻¹' E ∧ k < (h y : ℕ)} =
      {y | (y, k + 1) ∈ E ∧ k + 1 < (h y : ℕ)} ∪
        ({y | (h y : ℕ) = k + 1} ∩ S ⁻¹' {y | (y, 0) ∈ E}) := by
  ext y
  simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_inter_iff]
  by_cases hk : k + 1 < (h y : ℕ)
  · rw [kakutaniTowerMap_of_lt hk]
    exact ⟨fun hy ↦ .inl ⟨hy.1, hk⟩, fun hy ↦ hy.elim (fun hy ↦ ⟨hy.1, by omega⟩)
      fun hy ↦ absurd hk (by omega)⟩
  · rw [kakutaniTowerMap_of_le (Nat.not_lt.1 hk)]
    exact ⟨fun hy ↦ .inr ⟨by omega, hy.1⟩, fun hy ↦ hy.elim (fun hy ↦ absurd hy.2 hk)
      fun hy ↦ ⟨hy.2, by omega⟩⟩

/-- **The tower map preserves the tower measure.** If `S` preserves the s-finite measure `ν` and the
height is measurable, then the Kakutani tower map preserves the tower measure. -/
theorem measurePreserving_kakutaniTowerMap (hS : MeasurePreserving S ν ν)
    (hh : Measurable fun y ↦ (h y : ℕ)) :
    MeasurePreserving (kakutaniTowerMap S h) (kakutaniTowerMeasure ν h)
      (kakutaniTowerMeasure ν h) := by
  have hF := measurable_kakutaniTowerMap hS.measurable hh
  refine ⟨hF, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hF hE, kakutaniTowerMeasure_apply hh (hF hE),
    kakutaniTowerMeasure_apply hh hE]
  have hE₀ : MeasurableSet {y | (y, 0) ∈ E} := measurable_prodMk_right hE
  have htop (k : ℕ) : MeasurableSet ({y | (h y : ℕ) = k + 1} ∩ S ⁻¹' {y | (y, 0) ∈ E}) :=
    (hh (measurableSet_singleton _)).inter (hS.measurable hE₀)
  have hslice (k : ℕ) :
      ν {y | (y, k) ∈ kakutaniTowerMap S h ⁻¹' E ∧ k < (h y : ℕ)} =
        ν {y | (y, k + 1) ∈ E ∧ k + 1 < (h y : ℕ)} +
          ν ({y | (h y : ℕ) = k + 1} ∩ S ⁻¹' {y | (y, 0) ∈ E}) := by
    rw [slice_preimage_kakutaniTowerMap, measure_union _ (htop k)]
    exact disjoint_left.2 fun y h1 h2 ↦ by
      simp only [mem_ofPred_eq, mem_inter_iff] at h1 h2
      omega
  have hU : ⋃ k : ℕ, {y | (h y : ℕ) = k + 1} = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨(h y : ℕ) - 1, by
      simp only [mem_ofPred_eq]
      have := (h y).pos
      omega⟩
  have hsum : ∑' k : ℕ, ν ({y | (h y : ℕ) = k + 1} ∩ S ⁻¹' {y | (y, 0) ∈ E}) =
      ν {y | (y, 0) ∈ E ∧ 0 < (h y : ℕ)} := by
    rw [← measure_iUnion (fun i j hij ↦ disjoint_left.2 fun y hi hj ↦ hij (by
        simp only [mem_inter_iff, mem_ofPred_eq] at hi hj
        omega)) htop, ← iUnion_inter, hU, univ_inter,
      hS.measure_preimage hE₀.nullMeasurableSet]
    congr 1
    ext y
    simp
  have key (f : ℕ → ℝ≥0∞) : f 0 + ∑' k, f (k + 1) = ∑' k, f k :=
    (tsum_eq_zero_add' CompleteLattice.summable).symm
  rw [tsum_congr hslice, tsum_add (α := ℝ≥0∞), hsum, add_comm]
  exact key fun k ↦ ν {y | (y, k) ∈ E ∧ k < (h y : ℕ)}

/-- The normalized tower measure: the product of `ν` and counting measure conditioned on the
tower, that is, `kakutaniTowerMeasure ν h` scaled by the inverse of its total mass
(`TauCeti.kakutaniTowerNormalizedMeasure_eq_inv_smul`). If `ν` is s-finite and `h` is measurable,
this mass is `∫⁻ y, h y ∂ν` (`TauCeti.kakutaniTowerMeasure_univ`), and the normalized tower measure
is a probability measure when it is finite and nonzero
(`TauCeti.isProbabilityMeasure_kakutaniTowerNormalizedMeasure`). -/
noncomputable def kakutaniTowerNormalizedMeasure (ν : Measure Y) (h : Y → ℕ+) :
    Measure (Y × ℕ) :=
  ProbabilityTheory.cond (ν.prod Measure.count) (kakutaniTowerSet h)

theorem kakutaniTowerNormalizedMeasure_def (ν : Measure Y) (h : Y → ℕ+) :
    kakutaniTowerNormalizedMeasure ν h =
      ProbabilityTheory.cond (ν.prod Measure.count) (kakutaniTowerSet h) :=
  (rfl)

/-- The normalized tower measure is the tower measure scaled by the inverse of its total mass. -/
theorem kakutaniTowerNormalizedMeasure_eq_inv_smul (ν : Measure Y) (h : Y → ℕ+) :
    kakutaniTowerNormalizedMeasure ν h =
      (kakutaniTowerMeasure ν h univ)⁻¹ • kakutaniTowerMeasure ν h := by
  rw [kakutaniTowerNormalizedMeasure_def, ProbabilityTheory.cond, kakutaniTowerMeasure_def,
    Measure.restrict_apply_univ]

/-- The normalized tower measure does not change when the base measure is multiplied by a
constant `c ≠ 0, ∞`. -/
theorem kakutaniTowerNormalizedMeasure_smul (ν : Measure Y) (h : Y → ℕ+) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    kakutaniTowerNormalizedMeasure (c • ν) h = kakutaniTowerNormalizedMeasure ν h := by
  rw [kakutaniTowerNormalizedMeasure_eq_inv_smul, kakutaniTowerNormalizedMeasure_eq_inv_smul,
    kakutaniTowerMeasure_def, kakutaniTowerMeasure_def, Measure.prod_smul_left,
    Measure.restrict_smul, smul_apply, smul_smul, smul_eq_mul,
    ENNReal.mul_inv (.inl hc₀) (.inl hc), mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc₀ hc,
    mul_one]

/-- For an s-finite measure `ν` and a measurable height `h`, if the total mass `∫⁻ y, h y ∂ν` of the
tower is finite and nonzero, the normalized tower measure is a probability measure. -/
theorem isProbabilityMeasure_kakutaniTowerNormalizedMeasure (hh : Measurable fun y ↦ (h y : ℕ))
    (h₀ : ∫⁻ y, ((h y : ℕ) : ℝ≥0∞) ∂ν ≠ 0) (h_top : ∫⁻ y, ((h y : ℕ) : ℝ≥0∞) ∂ν ≠ ∞) :
    IsProbabilityMeasure (kakutaniTowerNormalizedMeasure ν h) := by
  rw [← kakutaniTowerMeasure_univ hh, kakutaniTowerMeasure_def, Measure.restrict_apply_univ]
    at h₀ h_top
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h₀ h_top

/-- **The tower map preserves the normalized tower measure**, if `S` preserves the s-finite measure
`ν` and the height is measurable. -/
theorem measurePreserving_kakutaniTowerMap_normalizedMeasure (hS : MeasurePreserving S ν ν)
    (hh : Measurable fun y ↦ (h y : ℕ)) :
    MeasurePreserving (kakutaniTowerMap S h) (kakutaniTowerNormalizedMeasure ν h)
      (kakutaniTowerNormalizedMeasure ν h) := by
  rw [kakutaniTowerNormalizedMeasure_eq_inv_smul]
  exact (measurePreserving_kakutaniTowerMap hS hh).smul_measure _

end TauCeti
