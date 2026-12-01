/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import TauCeti.MeasureTheory.VectorMeasure.Operations
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Variation of vector measures: null sets and continuous linear maps

The variation `|μ|` of a vector measure `μ` controls where `μ` lives. A vector measure is
absolutely continuous with respect to a positive measure `ν` exactly when its variation is, and
removing a set of zero variation does not change the values of `μ`.

Applying a continuous linear map `φ` to the values of a vector measure multiplies its variation
by at most `‖φ‖₊`. In particular the image has finite variation when `μ` has, and its variation is
absolutely continuous with respect to `|μ|`. Trimming to a sub-σ-algebra does not increase the
variation either.

## Main declarations

* `MeasureTheory.VectorMeasure.variation_absolutelyContinuous_iff`: `|μ| ≪ ν ↔ μ ≪ᵥ ν`.
* `MeasureTheory.VectorMeasure.variation_absolutelyContinuous_iff_forall_exists_eNorm_lt`: for
  finite variation, `|μ| ≪ ν` exactly when `‖μ s‖ₑ` is small whenever `ν s` is small.
* `MeasureTheory.VectorMeasure.tendsto_eNorm_apply_of_variation_absolutelyContinuous` and
  `MeasureTheory.VectorMeasure.tendsto_apply_of_variation_absolutelyContinuous`: for finite
  variation with `|μ| ≪ ν`, `‖μ (s i)‖ₑ → 0`, and for normed targets `μ (s i) → 0`, whenever
  `ν (s i) → 0`.
* `MeasureTheory.VectorMeasure.apply_sdiff_of_variation_eq_zero`: `μ (s \ t) = μ s` when
  `|μ| t = 0`.
* `MeasureTheory.VectorMeasure.apply_eq_of_ae_eq`: `μ s = μ t` when `s` and `t` agree
  `|μ|`-almost everywhere.
* `MeasureTheory.VectorMeasure.variation_codRestrict`: regarding a vector measure as a measure in
  a submodule containing its values does not change its variation.
* `MeasureTheory.VectorMeasure.variation_mapRangeL_le`: `|φ ∘ μ| ≤ ‖φ‖₊ • |μ|`.
* `MeasureTheory.VectorMeasure.variation_mapRangeL_absolutelyContinuous`: `|φ ∘ μ| ≪ |μ|`.
* `MeasureTheory.VectorMeasure.variation_trim_le`: the variation of the trim of `μ` to a
  sub-σ-algebra is at most the trim of `|μ|`.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Chapter I, §1, and Chapter I, §2, Theorem 1
  (Pettis): the `ε`–`δ` form of absolute continuity of a vector measure.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, Section 1.3: absolute continuity
  of vector measures of bounded variation.
-/

public section

open scoped NNReal ENNReal

namespace MeasureTheory.VectorMeasure

section NullSets

variable {X V : Type*} [MeasurableSpace X] [TopologicalSpace V] [ENormedAddCommMonoid V]
  [T2Space V] {μ : VectorMeasure X V}

/-- The variation of a vector measure is absolutely continuous with respect to a positive measure
`ν` exactly when the vector measure itself vanishes on the `ν`-null sets. -/
theorem variation_absolutelyContinuous_iff {ν : Measure X} :
    μ.variation ≪ ν ↔ μ ≪ᵥ ν.toENNRealVectorMeasure := by
  refine ⟨fun h => AbsolutelyContinuous.mk fun s hs hνs => ?_, fun h s hνs => ?_⟩
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hνs
    exact eNorm_eq_zero.1 <| nonpos_iff_eq_zero.1 <|
      (eNorm_measure_le_variation μ s).trans (h hνs).le
  · -- Pass to a measurable `ν`-null superset, all of whose measurable subsets are `μ`-null.
    have ht : MeasurableSet (toMeasurable ν s) := measurableSet_toMeasurable ν s
    refine measure_mono_null (subset_toMeasurable ν s) <|
      (variation_apply_eq_zero ht).2 fun t hts htm => h ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable htm]
    exact measure_mono_null hts (by rwa [measure_toMeasurable])

/-- Removing a measurable set of zero variation from a measurable set does not change the value of
a vector measure. -/
theorem apply_sdiff_of_variation_eq_zero {s t : Set X} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : μ.variation t = 0) : μ (s \ t) = μ s := by
  have h0 : μ (t ∩ s) = 0 :=
    (variation_apply_eq_zero ht).1 h _ Set.inter_subset_left (ht.inter hs)
  rw [← of_add_of_sdiff (ht.inter hs) hs Set.inter_subset_right, h0, zero_add,
    Set.sdiff_inter_self_eq_sdiff]

/-- A vector measure takes the same value on two measurable sets that agree up to a set of zero
variation. -/
theorem apply_eq_of_ae_eq {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s =ᵐ[μ.variation] t) : μ s = μ t := by
  obtain ⟨hst', hts'⟩ := ae_eq_set.1 hst
  have hst0 : μ (s \ t) = 0 :=
    (variation_apply_eq_zero (hs.diff ht)).1 hst' _ subset_rfl (hs.diff ht)
  have hts0 : μ (t \ s) = 0 :=
    (variation_apply_eq_zero (ht.diff hs)).1 hts' _ subset_rfl (ht.diff hs)
  rw [← of_sdiff_of_sdiff_eq_zero hs ht hts0, hst0, zero_add]

/-- **`ε`–`δ` absolute continuity of a vector measure.** A vector measure of finite variation has
variation absolutely continuous with respect to a positive measure `ν` exactly when `‖μ s‖ₑ` is
uniformly small on the sets `s` of small `ν`-measure. The measure `ν` is arbitrary. This is the
finite-variation case of Pettis' theorem (Diestel–Uhl, Chapter I, §2, Theorem 1), obtained here by
applying the scalar criterion to `|μ|`. -/
theorem variation_absolutelyContinuous_iff_forall_exists_eNorm_lt [IsFiniteMeasure μ.variation]
    {ν : Measure X} :
    μ.variation ≪ ν ↔ ∀ ε ≠ 0, ∃ δ > 0, ∀ s, ν s < δ → ‖μ s‖ₑ < ε := by
  refine ⟨fun h ε hε => ?_, fun h => variation_absolutelyContinuous_iff.2 <|
    AbsolutelyContinuous.mk fun s hs hνs => ?_⟩
  · obtain ⟨δ, hδ, hsmall⟩ := h.exists_pos_measure_lt_of_measure_lt hε
    exact ⟨δ, hδ, fun s hs => (eNorm_measure_le_variation μ s).trans_lt (hsmall s hs)⟩
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hνs
    by_contra hμs
    obtain ⟨δ, hδ, hsmall⟩ := h ‖μ s‖ₑ (eNorm_ne_zero.2 hμs)
    exact (hsmall s (hνs ▸ hδ)).false

/-- If a vector measure of finite variation has variation absolutely continuous with respect to
`ν`, the extended norms of its values on a family of sets whose `ν`-measures tend to zero tend to
zero. The sets need not be measurable, and the index filter is arbitrary. -/
theorem tendsto_eNorm_apply_of_variation_absolutelyContinuous [IsFiniteMeasure μ.variation]
    {ν : Measure X} (h : μ.variation ≪ ν) {ι : Type*} {l : Filter ι} {s : ι → Set X}
    (hs : Filter.Tendsto (fun i => ν (s i)) l (nhds 0)) :
    Filter.Tendsto (fun i => ‖μ (s i)‖ₑ) l (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_measure_zero hs)
    (fun _ => zero_le) fun i => eNorm_measure_le_variation μ (s i)

end NullSets

section Normed

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]

/-- If a vector measure of finite variation has variation absolutely continuous with respect to
`ν`, its values on a family of sets whose `ν`-measures tend to zero tend to zero. The sets need not
be measurable, and the index filter is arbitrary. -/
theorem tendsto_apply_of_variation_absolutelyContinuous {μ : VectorMeasure X F}
    [IsFiniteMeasure μ.variation] {ν : Measure X} (h : μ.variation ≪ ν) {ι : Type*}
    {l : Filter ι} {s : ι → Set X} (hs : Filter.Tendsto (fun i => ν (s i)) l (nhds 0)) :
    Filter.Tendsto (fun i => μ (s i)) l (nhds 0) :=
  tendsto_zero_iff_eNorm_tendsto_zero.2 <|
    tendsto_eNorm_apply_of_variation_absolutelyContinuous h hs

/-- Regarding a vector measure with values in a submodule as a measure in that submodule does not
change its variation. -/
@[simp]
theorem variation_codRestrict {R : Type*} [Ring R] [Module R F] (μ : VectorMeasure X F)
    (p : Submodule R F) (h : ∀ s, μ s ∈ p) : (μ.codRestrict p h).variation = μ.variation := by
  have heq : ∀ s, ‖μ.codRestrict p h s‖ₑ = ‖μ s‖ₑ := fun s => by
    rw [← ofReal_norm, ← ofReal_norm, ← Submodule.norm_coe, coe_codRestrict_apply]
  exact le_antisymm
    (variation_le_of_forall_eNorm_le fun s _ => (heq s).trans_le (eNorm_measure_le_variation μ s))
    (variation_le_of_forall_eNorm_le fun s _ =>
      (heq s).symm.trans_le (eNorm_measure_le_variation _ s))

/-- Regarding a vector measure of finite variation as a measure in a submodule containing its
values gives a vector measure of finite variation. -/
instance isFiniteMeasure_variation_codRestrict {R : Type*} [Ring R] [Module R F]
    (μ : VectorMeasure X F) (p : Submodule R F) (h : ∀ s, μ s ∈ p)
    [IsFiniteMeasure μ.variation] : IsFiniteMeasure (μ.codRestrict p h).variation := by
  rw [variation_codRestrict]
  infer_instance

end Normed

variable {X F F' 𝕜 : Type*} [MeasurableSpace X] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- Applying a continuous linear map to the values of a vector measure multiplies its variation
by at most the operator norm of the map. -/
theorem variation_mapRangeL_le (φ : F →L[𝕜] F') (μ : VectorMeasure X F) :
    (mapRangeL φ μ).variation ≤ ‖φ‖₊ • μ.variation := by
  refine variation_le_of_forall_eNorm_le fun s _ => ?_
  rw [mapRangeL_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul]
  refine (φ.le_opENorm _).trans ?_
  rw [eNorm_eq_nnNorm φ]
  gcongr
  exact eNorm_measure_le_variation μ s

/-- Applying a continuous linear map to the values of a vector measure gives a vector measure whose
variation is absolutely continuous with respect to the original variation. -/
theorem variation_mapRangeL_absolutelyContinuous (φ : F →L[𝕜] F') (μ : VectorMeasure X F) :
    (mapRangeL φ μ).variation ≪ μ.variation :=
  (Measure.absolutelyContinuous_of_le (variation_mapRangeL_le φ μ)).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)

/-- Applying a continuous linear map to the values of a vector measure of finite variation gives a
vector measure of finite variation. -/
instance isFiniteMeasure_variation_mapRangeL (φ : F →L[𝕜] F') (μ : VectorMeasure X F)
    [IsFiniteMeasure μ.variation] : IsFiniteMeasure (mapRangeL φ μ).variation :=
  isFiniteMeasure_of_le _ (variation_mapRangeL_le φ μ)

section Trim

variable {X V : Type*} {m m0 : MeasurableSpace X} [TopologicalSpace V] [ENormedAddCommMonoid V]
  [T2Space V]

/-- Trimming a vector measure to a sub-σ-algebra does not increase its variation: the variation
of the trim is at most the trim of the variation. -/
theorem variation_trim_le (μ : @VectorMeasure X m0 V _ _) (hm : m ≤ m0) :
    (μ.trim hm).variation ≤ μ.variation.trim hm :=
  variation_le_of_forall_eNorm_le fun s hs => by
    rw [trim_measurableSet_eq hm hs, MeasureTheory.trim_measurableSet_eq hm hs]
    exact eNorm_measure_le_variation μ s

end Trim

end MeasureTheory.VectorMeasure
