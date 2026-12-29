/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Measure.Atlas

/-!
# First-order local Sobolev functions on a manifold

A function `u : M → F` on a manifold modelled on a finite-dimensional real normed space `E`, with
values in a Banach space `F`, is in `W^{1,p}_loc(M; F)`, `TauCeti.MemW1pLocM I p u`, when each of
its preferred chart representatives `u ∘ (extChartAt I x).symm` is in the Euclidean class
`TauCeti.MemW1pLoc p` on the interior of the chart target, for the measure `volume` on the model.
On a manifold without boundary the chart targets are open, and the interior is the target itself.
The definition uses neither a metric nor a measure on `M`, and members need not be continuous.

The class does not depend on the Haar measure, and on a boundaryless `C¹` manifold it does not
depend on the atlas.

* It does not depend on the additive Haar measure on the model
  (`TauCeti.memW1pLocM_iff_of_isAddHaarMeasure`).
* On a boundaryless `C¹` manifold it does not depend on the atlas: a member is read as a member of
  the Euclidean class in every chart of the `C¹` maximal atlas
  (`TauCeti.MemW1pLocM.memW1pLoc_extend`), and it suffices to test the charts of any atlas
  (`TauCeti.memW1pLocM_iff_of_iUnion_source_eq_univ`). Chart changes are `C¹` maps with invertible
  derivative, which preserve the Euclidean class (`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`), and
  membership is local (`TauCeti.memW1pLoc_iff_locally`).

On a normed space seen as a manifold over itself, the class is the Euclidean class of the whole
space (`TauCeti.memW1pLocM_modelWithCornersSelf_iff`). On a manifold without boundary, a member
is locally `Lᵖ` (`TauCeti.MemW1pLocM.memLpLocM`). The class is closed under the vector space
operations and continuous linear maps `F → G`, decreases in the exponent, and contains the `C¹`
functions (`ContMDiff.memW1pLocM`). It does not see changes on null sets
(`TauCeti.MemW1pLocM.congr_ae`), and it is contained in `W^{1,1}_loc(M; F)` for every exponent, also
`p < 1` (`TauCeti.MemW1pLocM.memW1pLocM_one`): a weak derivative is locally integrable by
definition.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (Sobolev functions on a
  manifold, defined in charts).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p q : ℝ≥0∞} {u v : M → F}

variable (I) in
/-- A function on a manifold is in `W^{1,p}_loc` when, in every preferred chart, its chart
representative is in the Euclidean class `MemW1pLoc p` on the interior of the chart target, for
the measure `volume` on the model. -/
def MemW1pLocM (p : ℝ≥0∞) (u : M → F) : Prop :=
  ∀ x : M, MemW1pLoc p ⟨interior (extChartAt I x).target, isOpen_interior⟩
    (u ∘ (extChartAt I x).symm)

/-- Unfolding characterization of `MemW1pLocM`. -/
theorem memW1pLocM_iff :
    MemW1pLocM I p u ↔ ∀ x : M, MemW1pLoc p ⟨interior (extChartAt I x).target, isOpen_interior⟩
      (u ∘ (extChartAt I x).symm) :=
  Iff.rfl

/-- The zero function is in `W^{1,p}_loc` on a manifold with Banach values. -/
@[simp]
theorem memW1pLocM_zero [CompleteSpace F] : MemW1pLocM I p (0 : M → F) :=
  fun _ ↦ memW1pLoc_zero

/-- Constant functions are in `W^{1,p}_loc` on a manifold with Banach values. -/
@[simp]
theorem memW1pLocM_const [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [CompleteSpace F] (c : F) :
    MemW1pLocM I p (fun _ : M ↦ c) :=
  fun _ ↦ memW1pLoc_const c

/-- The sum of two members of `W^{1,p}_loc` on a manifold is a member. -/
theorem MemW1pLocM.add [OpensMeasurableSpace E] (hu : MemW1pLocM I p u)
    (hv : MemW1pLocM I p v) : MemW1pLocM I p (u + v) :=
  fun x ↦ (hu x).add (hv x)

/-- The negative of a member of `W^{1,p}_loc` on a manifold is a member. -/
theorem MemW1pLocM.neg (hu : MemW1pLocM I p u) : MemW1pLocM I p (-u) :=
  fun x ↦ (hu x).neg

/-- The difference of two members of `W^{1,p}_loc` on a manifold is a member. -/
theorem MemW1pLocM.sub [OpensMeasurableSpace E] (hu : MemW1pLocM I p u)
    (hv : MemW1pLocM I p v) : MemW1pLocM I p (u - v) :=
  fun x ↦ (hu x).sub (hv x)

/-- A scalar multiple of a member of `W^{1,p}_loc` on a manifold is a member. -/
theorem MemW1pLocM.const_smul (hu : MemW1pLocM I p u) (c : ℝ) : MemW1pLocM I p (c • u) :=
  fun x ↦ (hu x).const_smul c

/-- A continuous linear map `F → G` carries members of `W^{1,p}_loc(M; F)` to members of
`W^{1,p}_loc(M; G)`. -/
theorem MemW1pLocM.clm_comp [OpensMeasurableSpace E] [CompleteSpace G] (hu : MemW1pLocM I p u)
    (L : F →L[ℝ] G) : MemW1pLocM I p (fun x ↦ L (u x)) :=
  fun x ↦ (hu x).clm_comp L

/-- `W^{1,p}_loc` on a manifold decreases in the exponent. -/
theorem MemW1pLocM.mono_exponent [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (hu : MemW1pLocM I p u) (hqp : q ≤ p) : MemW1pLocM I q u :=
  fun x ↦ (hu x).mono_exponent hqp

/-- Every class `W^{1,p}_loc(M; F)`, also for `p < 1`, is contained in `W^{1,1}_loc(M; F)`: a weak
derivative is locally integrable by definition. -/
theorem MemW1pLocM.memW1pLocM_one [FiniteDimensional ℝ E] (hu : MemW1pLocM I p u) :
    MemW1pLocM I 1 u := fun x ↦ by
  obtain ⟨_, hD, -⟩ := (hu x).exists_hasWeakFDerivOn
  exact hD.memW1pLoc_one

/-- Changing a function on a null set of `M` keeps it in `W^{1,p}_loc(M; F)`. -/
theorem MemW1pLocM.congr_ae [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M] (hu : MemW1pLocM I p u)
    (h : u =ᶠ[Manifold.ae I M] v) : MemW1pLocM I p v := fun x ↦ by
  refine (hu x).congr_ae ((ae_restrict_iff' isOpen_interior.measurableSet).2 ?_)
  filter_upwards [Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x) volume]
    with y hy hyΩ
  exact hy (interior_subset hyΩ)

/-- On a normed space seen as a manifold over itself, `W^{1,p}_loc` membership is membership in
the Euclidean class of the whole space. -/
theorem memW1pLocM_modelWithCornersSelf_iff {u : E → F} :
    MemW1pLocM 𝓘(ℝ, E) p u ↔ MemW1pLoc p ⊤ u := by
  have h : (⟨interior univ, isOpen_interior⟩ : Opens E) = ⊤ := by ext; simp
  simp only [memW1pLocM_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, h, forall_const]

/-- **Independence of the Haar measure.** `W^{1,p}_loc` membership on a manifold can be tested in
the preferred charts with any additive Haar measure on the finite-dimensional model. -/
theorem memW1pLocM_iff_of_isAddHaarMeasure [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure] :
    MemW1pLocM I p u ↔ ∀ x : M, MemW1pLoc p ⟨interior (extChartAt I x).target, isOpen_interior⟩
      (u ∘ (extChartAt I x).symm) ν :=
  forall_congr' fun _ ↦ memW1pLoc_iff_of_isAddHaarMeasure _ _

/-- A `C¹` function on a manifold is in `W^{1,p}_loc` for every exponent. -/
theorem _root_.ContMDiff.memW1pLocM [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [CompleteSpace F] [IsManifold I 1 M]
    (hu : ContMDiff I 𝓘(ℝ, F) 1 u) : MemW1pLocM I p u := by
  refine fun x ↦ ContDiffOn.memW1pLoc (ContDiffOn.mono ?_ interior_subset)
  have h := (contMDiff_iff.1 hu).2 x 0
  simpa [extChartAt_model_space_eq_id] using h

/-! ### Boundaryless manifolds -/

section Boundaryless

variable [I.Boundaryless]

/-- On a manifold without boundary, the open set of the definition is the chart target. -/
theorem memW1pLocM_iff_of_boundaryless :
    MemW1pLocM I p u ↔ ∀ x : M, MemW1pLoc p ⟨(extChartAt I x).target, isOpen_extChartAt_target x⟩
      (u ∘ (extChartAt I x).symm) := by
  refine forall_congr' fun x ↦ ?_
  have h : (⟨interior (extChartAt I x).target, isOpen_interior⟩ : Opens E) =
      ⟨(extChartAt I x).target, isOpen_extChartAt_target x⟩ :=
    Opens.ext (isOpen_extChartAt_target x).interior_eq
  rw [h]

/-- On a manifold without boundary, a member of `W^{1,p}_loc` is locally `Lᵖ`. -/
theorem MemW1pLocM.memLpLocM (hu : MemW1pLocM I p u) : MemLpLocM I p u :=
  memLpLocM_iff.2 fun x ↦ (memW1pLocM_iff_of_boundaryless.1 hu x).memLpLoc

end Boundaryless

/-! ### Independence of the atlas -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [CompleteSpace F] {e e' : OpenPartialHomeomorph M H}

omit [CompleteSpace F] in
/-- **Change of charts.** If `u` is read as a member of the Euclidean class `W^{1,p}_loc` in a
chart `e` of the `C¹` maximal atlas, then it is read as a member in any other chart `e'` of the
maximal atlas, on the part of the target of `e'` that corresponds to the source of `e`. -/
theorem memW1pLoc_extend_target_inter_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (hu : MemW1pLoc p ⟨(e.extend I).target, e.isOpen_extend_target⟩ (u ∘ (e.extend I).symm)) :
    MemW1pLoc p ⟨(e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source,
      e'.isOpen_extend_target_inter_preimage e.open_source⟩ (u ∘ (e'.extend I).symm) := by
  have hΩ := e'.isOpen_extend_target_inter_preimage (I := I) e.open_source
  -- The chart change `e ∘ e'⁻¹` is `C¹` with invertible derivative on this open set.
  have hΦ := I.contDiffOn_extend_comp_extend_symm he' he
  refine (hu.comp_contDiffOn_diffeo (Ω' := ⟨_, hΩ⟩) hΦ (fun y hy ↦ ?_)
    (e'.mapsTo_extend_comp_extend_symm I e)).congr fun y hy ↦ ?_
  · exact I.det_fderiv_extendCoordChange_ne_zero one_ne_zero he' he (hΩ.interior_eq.symm ▸ hy)
  · simp only [Function.comp_apply, e.extend_left_inv hy.2]

/-- **Locality in charts.** If every point of the source of a chart `e'` of the `C¹` maximal atlas
lies in the source of a chart of the maximal atlas in which `u` is read as a member of the
Euclidean class `W^{1,p}_loc`, then `u` is read as a member in `e'`. -/
theorem memW1pLoc_extend_of_forall_exists (he' : e' ∈ IsManifold.maximalAtlas I 1 M)
    (h : ∀ x ∈ e'.source, ∃ e ∈ IsManifold.maximalAtlas I 1 M, x ∈ e.source ∧
      MemW1pLoc p ⟨(e.extend I).target, e.isOpen_extend_target⟩ (u ∘ (e.extend I).symm)) :
    MemW1pLoc p ⟨(e'.extend I).target, e'.isOpen_extend_target⟩ (u ∘ (e'.extend I).symm) := by
  refine memW1pLoc_iff_locally.2 fun y hy ↦ ?_
  obtain ⟨e, he, hxe, hu⟩ := h _ (e'.extend_source (I := I) ▸ (e'.extend I).map_target hy)
  refine ⟨⟨(e'.extend I).target ∩ (e'.extend I).symm ⁻¹' e.source,
    e'.isOpen_extend_target_inter_preimage e.open_source⟩, ⟨hy, hxe⟩, fun z hz ↦ hz.1,
    memW1pLoc_extend_target_inter_of_mem_maximalAtlas he he' hu⟩

variable [IsManifold I 1 M]

/-- `W^{1,p}_loc` membership on a manifold is membership of the representatives in every chart of
the `C¹` maximal atlas. -/
theorem memW1pLocM_iff_forall_mem_maximalAtlas :
    MemW1pLocM I p u ↔ ∀ e ∈ IsManifold.maximalAtlas I 1 M,
      MemW1pLoc p ⟨(e.extend I).target, e.isOpen_extend_target⟩ (u ∘ (e.extend I).symm) :=
  memW1pLocM_iff_of_boundaryless.trans (forall_mem_iff_of_iUnion_source_eq_univ
    (fun _ ↦ memW1pLoc_extend_of_forall_exists) IsManifold.chart_mem_maximalAtlas
    (iUnion_source_chartAt H M)).symm

/-- A member of `W^{1,p}_loc` on a manifold is read as a member of the Euclidean class in every
chart of the `C¹` maximal atlas, not only in the preferred charts. -/
theorem MemW1pLocM.memW1pLoc_extend (hu : MemW1pLocM I p u)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) :
    MemW1pLoc p ⟨(e.extend I).target, e.isOpen_extend_target⟩ (u ∘ (e.extend I).symm) :=
  memW1pLocM_iff_forall_mem_maximalAtlas.1 hu e he

/-- **Independence of the atlas.** If the sources of a family of charts of the `C¹` maximal atlas
cover `M`, a function is in `W^{1,p}_loc` exactly when it is read as a member of the Euclidean
class in each of these charts. -/
theorem memW1pLocM_iff_of_iUnion_source_eq_univ {ι : Sort*} {e : ι → OpenPartialHomeomorph M H}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I 1 M) (hcover : ⋃ i, (e i).source = univ) :
    MemW1pLocM I p u ↔ ∀ i, MemW1pLoc p ⟨((e i).extend I).target, (e i).isOpen_extend_target⟩
      (u ∘ ((e i).extend I).symm) :=
  memW1pLocM_iff_forall_mem_maximalAtlas.trans <|
    forall_mem_iff_of_iUnion_source_eq_univ (fun _ ↦ memW1pLoc_extend_of_forall_exists) he hcover

end Atlas

end TauCeti
