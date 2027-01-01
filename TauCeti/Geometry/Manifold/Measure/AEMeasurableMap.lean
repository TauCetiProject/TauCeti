/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Atlas
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.MeasureTheory.Measure.Haar.Submersion

/-!
# Chart almost-everywhere measurable maps on a manifold

A map `u : M → N` from a manifold modelled on a finite-dimensional real normed space `E` into a
measurable space `N` is *chart almost-everywhere measurable*,
`TauCeti.IsChartAEMeasurableMap I u`, when each of its preferred chart representatives
`u ∘ (extChartAt I x).symm` is almost everywhere measurable on the chart target for the measure
`volume` on the model. Neither a metric nor a measure on `M`, nor any structure on `N` beyond its
measurable sets, enters the definition; `N` need not be a manifold.

When the model `E` is finite-dimensional with its Borel sets and `volume` is an additive Haar
measure, the notion is independent of the choices made in its definition, in the following sense.

* It does not depend on the additive Haar measure on the model
  (`TauCeti.isChartAEMeasurableMap_iff_of_isAddHaarMeasure`).
* On a boundaryless `C¹` manifold it does not depend on the atlas: a chart almost-everywhere
  measurable map is read as an almost everywhere measurable map in every chart of the `C¹` maximal
  atlas (`TauCeti.IsChartAEMeasurableMap.aemeasurable_extend`), and it suffices to test the charts
  of any atlas (`TauCeti.isChartAEMeasurableMap_iff_of_iUnion_source_eq_univ`). Chart changes are
  `C¹` maps with invertible derivative, which pull back null sets to null sets
  (`ContDiffOn.quasiMeasurePreserving_restrict_of_surjective_fderiv`); a chart target is covered
  by countably many of the open sets on which a given chart change is defined, since the model is
  second countable.

On a normed space seen as a manifold over itself, the notion is almost everywhere measurability
for `volume` (`TauCeti.isChartAEMeasurableMap_modelWithCornersSelf_iff`). Constant maps
(`TauCeti.isChartAEMeasurableMap_const`) and continuous maps into a space with its Borel sets are
chart almost-everywhere measurable (`Continuous.isChartAEMeasurableMap`), the notion is preserved
by composition with measurable maps (`Measurable.comp_isChartAEMeasurableMap`) and by changes on
null sets of `M` (`TauCeti.IsChartAEMeasurableMap.congr_ae`), and locally `Lᵖ`
functions with values in a normed space with its Borel sets are chart almost-everywhere measurable
(`TauCeti.MemLpLocM.isChartAEMeasurableMap`). Preimages of measurable sets are null measurable in
charts (`TauCeti.IsChartAEMeasurableMap.nullMeasurableSet_extChartAt_target_inter_preimage`).

The distance from a chart almost-everywhere measurable map to a point is locally `Lᵖ` when, on
compact sets, it is dominated by an affine function of a locally `Lᵖ` function
(`TauCeti.IsChartAEMeasurableMap.memLpLocM_dist_of_forall_isCompact_le`). For a map into a second
countable normed group it is locally `Lᵖ` exactly when the map is
(`TauCeti.IsChartAEMeasurableMap.memLpLocM_dist_iff`).

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (measurability on a
  manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace N] {u : M → N}

variable (I) in
/-- A map from a manifold into a measurable space is *chart almost-everywhere measurable* when, in
every preferred chart, its chart representative is almost everywhere measurable on the chart
target for the measure `volume` on the model. -/
def IsChartAEMeasurableMap (u : M → N) : Prop :=
  ∀ x : M, AEMeasurable (u ∘ (extChartAt I x).symm) (volume.restrict (extChartAt I x).target)

/-- Unfolding characterization of `IsChartAEMeasurableMap`. -/
theorem isChartAEMeasurableMap_iff :
    IsChartAEMeasurableMap I u ↔
      ∀ x : M, AEMeasurable (u ∘ (extChartAt I x).symm)
        (volume.restrict (extChartAt I x).target) :=
  Iff.rfl

/-- The part of the target of a preferred chart that a chart almost-everywhere measurable map sends
into a measurable set is measurable up to a null set. -/
theorem IsChartAEMeasurableMap.nullMeasurableSet_extChartAt_target_inter_preimage
    [OpensMeasurableSpace E] (hu : IsChartAEMeasurableMap I u) (x : M) {s : Set N}
    (hs : MeasurableSet s) :
    NullMeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (u ⁻¹' s)) volume := by
  rw [inter_comm]
  exact (nullMeasurableSet_restrict (measurableSet_extChartAt_target x).nullMeasurableSet).1
    ((hu x).nullMeasurableSet_preimage hs)

/-- Constant maps are chart almost-everywhere measurable. -/
@[simp]
theorem isChartAEMeasurableMap_const (c : N) : IsChartAEMeasurableMap I (fun _ : M ↦ c) :=
  fun _ ↦ aemeasurable_const

/-- Composition with a measurable map preserves chart almost-everywhere measurability. -/
theorem _root_.Measurable.comp_isChartAEMeasurableMap {N' : Type*} [MeasurableSpace N']
    {g : N → N'} (hg : Measurable g) (hu : IsChartAEMeasurableMap I u) :
    IsChartAEMeasurableMap I (g ∘ u) :=
  fun x ↦ hg.comp_aemeasurable (hu x)

/-- A continuous map into a space with its Borel sets is chart almost-everywhere measurable. -/
theorem _root_.Continuous.isChartAEMeasurableMap [OpensMeasurableSpace E] [TopologicalSpace N]
    [BorelSpace N] (hu : Continuous u) : IsChartAEMeasurableMap I u :=
  fun x ↦ (hu.comp_continuousOn (continuousOn_extChartAt_symm x)).aemeasurable
    (measurableSet_extChartAt_target x)

/-- A locally `Lᵖ` function with values in a normed space with its Borel sets is chart
almost-everywhere measurable. -/
theorem MemLpLocM.isChartAEMeasurableMap [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {p : ℝ≥0∞} {v : M → F}
    (hv : MemLpLocM I p v) : IsChartAEMeasurableMap I v :=
  fun x ↦ ((memLpLocM_iff.1 hv x).aestronglyMeasurable_restrict
    (isLocallyClosed_extChartAt_target x)).aemeasurable

/-- On a normed space seen as a manifold over itself, chart almost-everywhere measurability is
almost everywhere measurability for `volume`. -/
theorem isChartAEMeasurableMap_modelWithCornersSelf_iff {u : E → N} :
    IsChartAEMeasurableMap 𝓘(ℝ, E) u ↔ AEMeasurable u volume := by
  simp only [isChartAEMeasurableMap_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, Measure.restrict_univ,
    forall_const]

/-- **Independence of the Haar measure.** Chart almost-everywhere measurability can be tested in
the preferred charts with any additive Haar measure on the finite-dimensional model. -/
theorem isChartAEMeasurableMap_iff_of_isAddHaarMeasure [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] :
    IsChartAEMeasurableMap I u ↔
      ∀ x : M, AEMeasurable (u ∘ (extChartAt I x).symm) (ν.restrict (extChartAt I x).target) := by
  refine forall_congr' fun x ↦ ?_
  rw [Measure.isAddLeftInvariant_eq_smul ν volume, Measure.restrict_smul, ENNReal.smul_def,
    aemeasurable_smul_measure_iff (by simpa using
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume).ne')]

/-! ### Distance to a point -/

section Dist

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M] {p : ℝ≥0∞}

/-- A chart almost-everywhere measurable map whose distance to `z₀` is, on every compact subset of
`M`, at most `A + B * d` for some constants `A` and `B` and a locally `Lᵖ` function `d`, has locally
`Lᵖ` distance to `z₀`. -/
theorem IsChartAEMeasurableMap.memLpLocM_dist_of_forall_isCompact_le {P : Type*}
    [PseudoMetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] {w : M → P} {z₀ : P}
    {d : M → ℝ} (hw : IsChartAEMeasurableMap I w) (hd : MemLpLocM I p d)
    (h : ∀ K : Set M, IsCompact K → ∃ A B : ℝ, ∀ᶠ x in Manifold.ae I M, x ∈ K →
      dist (w x) z₀ ≤ A + B * d x) : MemLpLocM I p fun x ↦ dist (w x) z₀ := by
  have habs : MemLpLocM I p fun x ↦ |d x| := memLpLocM_iff.2 fun x ↦ (memLpLocM_iff.1 hd x).of_le
    ((memLpLocM_iff.1 hd x).aestronglyMeasurable_restrict
      (isLocallyClosed_extChartAt_target x)).norm (.of_forall fun y ↦ (abs_abs _).le)
  refine ((memLpLocM_const (1 : ℝ)).add habs).of_forall_isCompact_norm_le
    (fun x ↦ (isChartAEMeasurableMap_iff.1 ((continuous_id.dist
      continuous_const).measurable.comp_isChartAEMeasurableMap hw) x).aestronglyMeasurable)
    fun K hK ↦ ?_
  obtain ⟨A, B, hAB⟩ := h K hK
  refine ⟨|A| + |B|, hAB.mono fun x hx hxK ↦ ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  have hBd : B * d x ≤ |B| * |d x| := (le_abs_self _).trans_eq (abs_mul B (d x))
  nlinarith [hx hxK, le_abs_self A, abs_nonneg B, mul_nonneg (abs_nonneg A) (abs_nonneg (d x))]

/-- For a chart almost-everywhere measurable map into a second countable normed group, the distance
to a point is locally `Lᵖ` exactly when the map is. -/
theorem IsChartAEMeasurableMap.memLpLocM_dist_iff {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {v : M → F}
    (hv : IsChartAEMeasurableMap I v) (y₀ : F) :
    MemLpLocM I p (fun x ↦ dist (v x) y₀) ↔ MemLpLocM I p v := by
  have hmeas (x : M) : AEStronglyMeasurable ((v - fun _ ↦ y₀) ∘ (extChartAt I x).symm)
      (volume.restrict (extChartAt I x).target) :=
    ((isChartAEMeasurableMap_iff.1 hv x).sub_const y₀).aestronglyMeasurable
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : MemLpLocM I p (v - fun _ ↦ y₀) := h.of_forall_isCompact_norm_le hmeas
      fun _ _ ↦ ⟨1, .of_forall fun x _ ↦ by simp [dist_eq_norm]⟩
    simpa using hsub.add (memLpLocM_const y₀)
  · exact (h.sub (memLpLocM_const y₀)).of_forall_isCompact_norm_le (fun x ↦ (hmeas x).norm.congr
      (.of_forall fun y ↦ by simp [dist_eq_norm]))
      fun _ _ ↦ ⟨1, .of_forall fun x _ ↦ by simp [dist_eq_norm]⟩

end Dist

/-! ### Independence of the atlas -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] {e e' : OpenPartialHomeomorph M H}

/-- **Change of charts.** If `u` is read as an almost everywhere measurable map in a chart `e` of
the `C¹` maximal atlas, then it is read as one in any other chart `e'` of the maximal atlas, on the
part of the target of `e'` that corresponds to the source of `e`. -/
theorem aemeasurable_extend_target_inter_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (hu : AEMeasurable (u ∘ (e.extend I).symm) (volume.restrict (e.extend I).target)) :
    AEMeasurable (u ∘ (e'.extend I).symm)
      (volume.restrict ((e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source)) := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  -- The chart change `e ∘ e'⁻¹` is `C¹` with surjective derivative on this open set.
  have hΦ := I.contDiffOn_extend_comp_extend_symm he' he
  refine (hu.comp_quasiMeasurePreserving (hΦ.quasiMeasurePreserving_restrict_of_surjective_fderiv
      volume volume hΩ
      (fun y hy ↦ I.surjective_fderiv_extend_comp_extend_symm one_ne_zero he' he
        (hΩ.interior_eq.symm ▸ hy))
      (e'.mapsTo_extend_comp_extend_symm I e))).congr ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
  simp only [Function.comp_apply, e.extend_left_inv hy.2]

/-- **Locality in charts.** If every point of the source of a chart `e'` of the `C¹` maximal atlas
lies in the source of a chart of the maximal atlas in which `u` is read as an almost everywhere
measurable map, then `u` is read as one in `e'`. -/
theorem aemeasurable_extend_of_forall_exists (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (h : ∀ x ∈ e'.source, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      AEMeasurable (u ∘ (e.extend I).symm) (volume.restrict (e.extend I).target)) :
    AEMeasurable (u ∘ (e'.extend I).symm) (volume.restrict (e'.extend I).target) := by
  have hsrc : ∀ y : (e'.extend I).target, (e'.extend I).symm y ∈ e'.source := fun y ↦
    e'.extend_source (I := I) ▸ (e'.extend I).map_target y.property
  choose e he hye hu using fun y : (e'.extend I).target ↦ h _ (hsrc y)
  let V : (e'.extend I).target → Set E := fun y ↦
    (e'.extend I).target ∩ (e'.extend I).symm ⁻¹' (e y).source
  have hV : ∀ y, IsOpen (V y) := fun y ↦ e'.isOpen_extend_target_inter_preimage (e y).open_source
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable V hV
  have hcover : (e'.extend I).target = ⋃ y ∈ T, V y := by
    rw [hT]
    refine subset_antisymm (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, ?_⟩)
      (iUnion_subset fun y ↦ inter_subset_left)
    simp only [V]
    exact mem_inter hz (hye _)
  have : Countable T := hTc.to_subtype
  rw [hcover, biUnion_eq_iUnion, aemeasurable_iUnion_iff]
  exact fun y ↦ aemeasurable_extend_target_inter_of_mem_maximalAtlas (he y) he' (hu y)

variable [IsManifold I 1 M]

omit [I.Boundaryless] in
/-- Changing a chart almost-everywhere measurable map on a null set of `M` keeps it chart
almost-everywhere measurable. -/
theorem IsChartAEMeasurableMap.congr_ae {v : M → N} (hu : IsChartAEMeasurableMap I u)
    (h : u =ᶠ[Manifold.ae I M] v) : IsChartAEMeasurableMap I v := fun x ↦
  (hu x).congr <| (ae_restrict_iff' (measurableSet_extChartAt_target x)).2 <|
    Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume

/-- Chart almost-everywhere measurability is almost everywhere measurability of the
representatives in every chart of the `C¹` maximal atlas. -/
theorem isChartAEMeasurableMap_iff_forall_mem_maximalAtlas :
    IsChartAEMeasurableMap I u ↔ ∀ e ∈ IsManifold.maximalAtlas I 1 M,
      AEMeasurable (u ∘ (e.extend I).symm) (volume.restrict (e.extend I).target) :=
  (forall_mem_iff_of_iUnion_source_eq_univ (fun _ ↦ aemeasurable_extend_of_forall_exists)
    IsManifold.chart_mem_maximalAtlas (iUnion_source_chartAt H M)).symm

/-- A chart almost-everywhere measurable map is read as an almost everywhere measurable map in
every chart of the `C¹` maximal atlas, not only in the preferred charts. -/
theorem IsChartAEMeasurableMap.aemeasurable_extend (hu : IsChartAEMeasurableMap I u)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    AEMeasurable (u ∘ (e.extend I).symm) (volume.restrict (e.extend I).target) :=
  isChartAEMeasurableMap_iff_forall_mem_maximalAtlas.1 hu e he

/-- **Independence of the atlas.** If the sources of a family of charts of the `C¹` maximal atlas
cover `M`, a map is chart almost-everywhere measurable exactly when it is read as an almost
everywhere measurable map in each of these charts. -/
theorem isChartAEMeasurableMap_iff_of_iUnion_source_eq_univ {ι : Sort*}
    {e : ι → OpenPartialHomeomorph M H} (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M)
    (hcover : ⋃ i, (e i).source = univ) :
    IsChartAEMeasurableMap I u ↔
      ∀ i, AEMeasurable (u ∘ ((e i).extend I).symm) (volume.restrict ((e i).extend I).target) :=
  isChartAEMeasurableMap_iff_forall_mem_maximalAtlas.trans <|
    forall_mem_iff_of_iUnion_source_eq_univ (fun _ ↦ aemeasurable_extend_of_forall_exists) he hcover

end Atlas

end TauCeti
