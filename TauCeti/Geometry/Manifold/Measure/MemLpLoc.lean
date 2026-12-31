/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.ExtChartAt.PartialHomeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.MeasureTheory.Function.MemLpLoc.ChangeOfVariables

/-!
# Local `Lᵖ` functions on a manifold

A function `u : M → F` on a manifold modelled on a finite-dimensional real normed space `E` is
*locally `Lᵖ`*, `TauCeti.MemLpLocM I p u`, when each of its preferred chart representatives
`u ∘ (extChartAt I x).symm` is locally `Lᵖ` on the chart target, for the measure `volume` on the
model (`TauCeti.MemLpLoc`). The definition uses neither a metric nor a measure on `M`, and the
codomain `F` is any normed group: strong measurability is part of membership, so for a Banach
space `F` this is the Bochner class. Local `Lᵖ` functions are the order-zero class from which
Sobolev functions and Sobolev maps between manifolds are built by asking the same of weak
derivatives in charts.

The class depends on no choice made in its definition.

* It does not depend on the additive Haar measure on the model
  (`TauCeti.memLpLocM_iff_of_isAddHaarMeasure`).
* On a boundaryless `C¹` manifold it does not depend on the atlas: a locally `Lᵖ` function is read
  as a locally `Lᵖ` function in every chart of the `C¹` maximal atlas
  (`TauCeti.MemLpLocM.memLpLoc_extend`), and it suffices to test the charts of any atlas
  (`TauCeti.memLpLocM_iff_of_iUnion_source_eq_univ`). Chart changes are `C¹` maps with invertible
  derivative, which preserve local `Lᵖ` classes (`TauCeti.MemLpLoc.comp_contDiffOn_diffeo`). Charts
  related only by homeomorphisms would not do: `|x|^{-1/3}` is locally `L²` on `ℝ`, while its
  composition with `y ↦ y³` is `|y|^{-1}`, which is not locally integrable.
* It is the local `Lᵖ` class of every positive continuous density measure `μ` on `M`
  (`TauCeti.IsPositiveDensityMeasure.memLpLocM_iff`): `u` is locally `Lᵖ` exactly when it is in
  `Lᵖ(μ)` on every compact subset of `M`. In a chart, `μ` reads as Haar measure weighted by a
  continuous positive density, which is bounded above and below on compact sets. In particular
  the class does not depend on a Riemannian metric, although the global `Lᵖ` spaces of two
  volume measures may differ. On a compact manifold it is the class of `Lᵖ(μ)` functions
  (`TauCeti.IsPositiveDensityMeasure.memLpLocM_iff_memLp`).

On a normed space seen as a manifold over itself, the class is the local `Lᵖ` class of the whole
space (`TauCeti.memLpLocM_modelWithCornersSelf_iff`). The class is closed under the vector space
operations and continuous linear maps, decreases in the exponent, and contains the continuous
functions.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (measurability and local
  integrability on a manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedAddCommGroup G] {p q : ℝ≥0∞} {u v : M → F}

variable (I) in
/-- A function on a manifold is *locally `Lᵖ`* when, in every preferred chart, its chart
representative is locally `Lᵖ` on the chart target for the measure `volume` on the model. -/
def MemLpLocM (p : ℝ≥0∞) (u : M → F) : Prop :=
  ∀ x : M, MemLpLoc p (extChartAt I x).target (u ∘ (extChartAt I x).symm)

/-- Local `Lᵖ` membership on a manifold is local `Lᵖ` membership of every preferred chart
representative. -/
theorem memLpLocM_iff :
    MemLpLocM I p u ↔ ∀ x : M, MemLpLoc p (extChartAt I x).target (u ∘ (extChartAt I x).symm) :=
  Iff.rfl

/-! ### Algebraic operations, exponents and continuous functions -/

/-- The zero function on a manifold is locally `Lᵖ`. -/
@[simp]
theorem memLpLocM_zero : MemLpLocM I p (0 : M → F) := fun _ ↦ memLpLoc_zero

/-- Sums of locally `Lᵖ` functions on a manifold are locally `Lᵖ`. -/
theorem MemLpLocM.add (hu : MemLpLocM I p u) (hv : MemLpLocM I p v) : MemLpLocM I p (u + v) :=
  fun x ↦ (hu x).add (hv x)

/-- Negatives of locally `Lᵖ` functions on a manifold are locally `Lᵖ`. -/
theorem MemLpLocM.neg (hu : MemLpLocM I p u) : MemLpLocM I p (-u) :=
  fun x ↦ (hu x).neg

/-- Differences of locally `Lᵖ` functions on a manifold are locally `Lᵖ`. -/
theorem MemLpLocM.sub (hu : MemLpLocM I p u) (hv : MemLpLocM I p v) : MemLpLocM I p (u - v) :=
  fun x ↦ (hu x).sub (hv x)

/-- Real multiples of locally `Lᵖ` functions on a manifold are locally `Lᵖ`. -/
theorem MemLpLocM.const_smul [NormedSpace ℝ F] (hu : MemLpLocM I p u) (c : ℝ) :
    MemLpLocM I p (c • u) :=
  fun x ↦ (hu x).const_smul c

/-- Continuous linear maps of the codomain preserve local `Lᵖ` functions on a manifold. -/
theorem MemLpLocM.clm_comp [NormedSpace ℝ F] [NormedSpace ℝ G] (hu : MemLpLocM I p u)
    (A : F →L[ℝ] G) : MemLpLocM I p (fun y ↦ A (u y)) :=
  fun x ↦ (hu x).clm_comp A

/-- Decreasing the exponent preserves local `Lᵖ` functions on a manifold. -/
theorem MemLpLocM.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hu : MemLpLocM I p u) (hqp : q ≤ p) : MemLpLocM I q u :=
  fun x ↦ (hu x).mono_exponent hqp

/-- Continuous functions on a manifold are locally `Lᵖ` for every exponent. -/
theorem _root_.Continuous.memLpLocM [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] (hu : Continuous u) : MemLpLocM I p u :=
  fun x ↦ (hu.comp_continuousOn (continuousOn_extChartAt_symm x)).memLpLoc

/-- Constant functions on a manifold are locally `Lᵖ` for every exponent. -/
@[simp]
theorem memLpLocM_const [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (c : F) : MemLpLocM I p (fun _ : M ↦ c) :=
  continuous_const.memLpLocM

/-! ### Independence of the Haar measure, the normed space case and null sets -/

/-- On a normed space seen as a manifold over itself, local `Lᵖ` membership is membership in the
local `Lᵖ` class of the whole space. -/
theorem memLpLocM_modelWithCornersSelf_iff {u : E → F} :
    MemLpLocM 𝓘(ℝ, E) p u ↔ MemLpLoc p univ u := by
  simp only [memLpLocM_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, forall_const]

section Haar

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Independence of the Haar measure.** Local `Lᵖ` membership on a manifold can be tested in
the preferred charts with any additive Haar measure on the finite-dimensional model. -/
theorem memLpLocM_iff_of_isAddHaarMeasure (ν : Measure E) [ν.IsAddHaarMeasure] :
    MemLpLocM I p u ↔
      ∀ x : M, MemLpLoc p (extChartAt I x).target (u ∘ (extChartAt I x).symm) ν :=
  forall_congr' fun _ ↦ memLpLoc_iff_of_isAddHaarMeasure _ _

variable [IsManifold I 1 M]

/-- Changing a locally `Lᵖ` function on a null set of `M` keeps it locally `Lᵖ`. -/
theorem MemLpLocM.congr_ae (hu : MemLpLocM I p u) (h : u =ᶠ[Manifold.ae I M] v) :
    MemLpLocM I p v := fun x ↦
  (hu x).congr_ae <| (ae_restrict_iff' (measurableSet_extChartAt_target x)).2 <|
    Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume

/-- **Domination on compact sets.** Let `w` be almost everywhere strongly measurable in charts. If
on every compact subset of `M` it is dominated almost everywhere by a multiple of the locally `Lᵖ`
function `u`, then `w` is locally `Lᵖ`. -/
theorem MemLpLocM.of_forall_isCompact_norm_le (hu : MemLpLocM I p u) {w : M → G}
    (hw : ∀ x, AEStronglyMeasurable (w ∘ (extChartAt I x).symm)
      (volume.restrict (extChartAt I x).target))
    (h : ∀ A : Set M, IsCompact A → ∃ c : ℝ, ∀ᶠ x in Manifold.ae I M, x ∈ A → ‖w x‖ ≤ c * ‖u x‖) :
    MemLpLocM I p w := fun x ↦ memLpLoc_iff.2 fun K hKt hK ↦ by
  obtain ⟨c, hc⟩ := h _ (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt))
  refine (memLpLoc_iff.1 (hu x) K hKt hK).of_le_mul (c := c) ((hw x).mono_set hKt)
    ((ae_restrict_iff' hK.measurableSet).2 ?_)
  filter_upwards [Manifold.ae_extend_of_ae hc (IsManifold.chart_mem_maximalAtlas x) volume]
    with y hy hyK
  exact hy (hKt hyK) (mem_image_of_mem _ hyK)

end Haar

/-! ### Independence of the atlas -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] {e e' : OpenPartialHomeomorph M H}

/-- **Change of charts.** If `u` is read as a locally `Lᵖ` function in a chart `e` of the `C¹`
maximal atlas, then it is read as a locally `Lᵖ` function in any other chart `e'` of the maximal
atlas, on the part of the target of `e'` that corresponds to the source of `e`. -/
theorem memLpLoc_extend_target_inter_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (hu : MemLpLoc p (e.extend I).target (u ∘ (e.extend I).symm)) :
    MemLpLoc p ((e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source)
      (u ∘ (e'.extend I).symm) := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  refine (hu.comp_contDiffOn_diffeo hΩ (I.contDiffOn_extend_comp_extend_symm he' he)
    (fun y hy ↦ ?_) subset_rfl (e'.mapsTo_extend_comp_extend_symm I e)).congr fun y hy ↦ ?_
  · exact I.det_fderiv_extendCoordChange_ne_zero one_ne_zero he' he (hΩ.interior_eq.symm ▸ hy)
  · simp only [Function.comp_apply, e.extend_left_inv hy.2]

/-- **Locality in charts.** If every point of the source of a chart `e'` of the `C¹` maximal atlas
lies in the source of a chart of the maximal atlas in which `u` is read as a locally `Lᵖ`
function, then `u` is read as a locally `Lᵖ` function in `e'`. -/
theorem memLpLoc_extend_of_forall_exists (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (h : ∀ x ∈ e'.source, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      MemLpLoc p (e.extend I).target (u ∘ (e.extend I).symm)) :
    MemLpLoc p (e'.extend I).target (u ∘ (e'.extend I).symm) := by
  refine memLpLoc_iff_locally.2 fun y hy ↦ ?_
  obtain ⟨e, he, hxe, hu⟩ := h _ (e'.extend_source (I := I) ▸ (e'.extend I).map_target hy)
  exact ⟨_, Filter.inter_mem self_mem_nhdsWithin <|
      (e'.continuousOn_extend_symm y hy).preimage_mem_nhdsWithin (e.open_source.mem_nhds hxe),
    memLpLoc_extend_target_inter_of_mem_maximalAtlas he he' hu⟩

variable [IsManifold I 1 M]

/-- Local `Lᵖ` membership on a manifold is local `Lᵖ` membership of the representatives in every
chart of the `C¹` maximal atlas. -/
theorem memLpLocM_iff_forall_mem_maximalAtlas :
    MemLpLocM I p u ↔ ∀ e ∈ IsManifold.maximalAtlas I 1 M,
      MemLpLoc p (e.extend I).target (u ∘ (e.extend I).symm) :=
  (forall_mem_iff_of_iUnion_source_eq_univ (fun _ ↦ memLpLoc_extend_of_forall_exists)
    IsManifold.chart_mem_maximalAtlas (iUnion_source_chartAt H M)).symm

/-- A locally `Lᵖ` function on a manifold is read as a locally `Lᵖ` function in every chart of the
`C¹` maximal atlas, not only in the preferred charts. -/
theorem MemLpLocM.memLpLoc_extend (hu : MemLpLocM I p u)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    MemLpLoc p (e.extend I).target (u ∘ (e.extend I).symm) :=
  memLpLocM_iff_forall_mem_maximalAtlas.1 hu e he

/-- **Independence of the atlas.** If the sources of a family of charts of the `C¹` maximal atlas
cover `M`, a function is locally `Lᵖ` exactly when it is read as a locally `Lᵖ` function in each
of these charts. -/
theorem memLpLocM_iff_of_iUnion_source_eq_univ {ι : Sort*} {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) (hcover : ⋃ i, (e i).source = univ) :
    MemLpLocM I p u ↔ ∀ i, MemLpLoc p ((e i).extend I).target (u ∘ ((e i).extend I).symm) :=
  memLpLocM_iff_forall_mem_maximalAtlas.trans <|
    forall_mem_iff_of_iUnion_source_eq_univ (fun _ ↦ memLpLoc_extend_of_forall_exists) he hcover

end Atlas

/-! ### Positive continuous density measures -/

section Density

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {μ : Measure M}

omit [FiniteDimensional ℝ E] in
/-- **Local `Lᵖ` in a chart.** For a positive continuous density measure `μ`, a function is
locally `Lᵖ(μ)` on the source of the preferred chart at `x` exactly when its chart representative
is locally `Lᵖ` on the chart target. -/
theorem IsPositiveDensityMeasure.memLpLoc_extChartAt_source_iff
    (hμ : IsPositiveDensityMeasure I μ) (x : M) :
    MemLpLoc p (extChartAt I x).source u μ ↔
      MemLpLoc p (extChartAt I x).target (u ∘ (extChartAt I x).symm) := by
  have htransport := (extChartAtPartialHomeomorph I x).memLpLoc_source_iff (p := p) (f := u)
    (μ := μ) <| by
      rw [extChartAtPartialHomeomorph_source]
      exact (isOpen_extChartAt_source x).measurableSet
  rw [extChartAtPartialHomeomorph_source, extChartAtPartialHomeomorph_target,
    extChartAtPartialHomeomorph_coe, extChartAtPartialHomeomorph_coe_symm] at htransport
  obtain ⟨w, hwc, hwpos, hw⟩ := hμ.exists_density x volume
  rw [htransport, hw, memLpLoc_withDensity_iff hwc hwpos, memLpLoc_restrict_iff]

/-- **Local `Lᵖ` for a density measure.** For a positive continuous density measure `μ` on `M`, a
function is locally `Lᵖ` on `M` exactly when it is in `Lᵖ(μ)` on every compact subset of `M`. In
particular the class is the same for all such measures, for instance for the Riemannian volume
measures of all continuous metrics. -/
theorem IsPositiveDensityMeasure.memLpLocM_iff (hμ : IsPositiveDensityMeasure I μ) :
    MemLpLocM I p u ↔ MemLpLoc p univ u μ := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  rw [memLpLoc_iff_forall_inter (fun x : M ↦ (⟨_, isOpen_extChartAt_source (I := I) x⟩ : Opens M))
    fun x _ ↦ mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩]
  simp only [Opens.coe_mk, univ_inter]
  exact forall_congr' fun x ↦ (hμ.memLpLoc_extChartAt_source_iff x).symm

/-- On a compact manifold, the local `Lᵖ` functions are the `Lᵖ(μ)` functions, for every positive
continuous density measure `μ`. -/
theorem IsPositiveDensityMeasure.memLpLocM_iff_memLp [CompactSpace M]
    (hμ : IsPositiveDensityMeasure I μ) : MemLpLocM I p u ↔ MemLp u p μ := by
  rw [hμ.memLpLocM_iff]
  exact ⟨fun h ↦ Measure.restrict_univ (μ := μ) ▸ memLpLoc_iff.1 h univ subset_rfl isCompact_univ,
    fun h ↦ (Measure.restrict_univ (μ := μ) ▸ h).memLpLoc⟩

end Density

end TauCeti
