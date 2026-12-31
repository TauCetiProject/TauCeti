/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.DifferentialForm
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange

/-!
# Restriction and locality of locally `Lᵖ` differential forms

On the chart target that an open subset `U` of a manifold `M` inherits at a point `x`, the
coordinate expression of the restriction of a form to `U` is that of the form in the chart of `M` at
`x` (`TauCeti.RoughForm.inChartAt_mpullback_subtype_val`). Hence a locally `Lᵖ` form
(`TauCeti.MemLpLocForm`) restricts to a locally `Lᵖ` form on `U`. Conversely, on a boundaryless `C¹`
manifold, the class is local: the coordinate expression of a form in one preferred chart is obtained
from that in another by a `C¹` change of variables and by composition with the derivative of the
change of charts, which is a locally bounded family of continuous linear maps between spaces of
alternating forms.

## Main results

* `TauCeti.MemLpLocForm.mpullback_subtype_val`: restriction to an open subset.
* `TauCeti.memLpLocForm_of_forall_exists_opens`, `TauCeti.memLpLocForm_iff_of_iSup_eq_top`: locality
  on boundaryless `C¹` manifolds. These are the versions for forms of
  `TauCeti.memLpLocM_of_forall_exists_opens` and `TauCeti.memLpLocM_iff_of_iSup_eq_top`.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {p : ℝ≥0∞} {θ : RoughForm I M F k}
  [IsManifold I 1 M]

/-- On the target of the chart that an open subset `U` inherits at a point `x`, the
coordinate expression of the restriction of a form to `U` is that of the form in the chart of the
ambient manifold at `x`. -/
theorem RoughForm.inChartAt_mpullback_subtype_val {U : Opens M} (γ : RoughForm I M F k) (x : U)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    (mpullback I I (Subtype.val : U → M) γ).inChartAt x z = γ.inChartAt (x : M) z := by
  have hev : (extChartAt I (x : M)).symm =ᶠ[𝓝[range I] z]
      Subtype.val ∘ (extChartAt I x).symm := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hz] with w hw
    exact (U.coe_extChartAt_symm_apply x hw).symm
  have hpt : (extChartAt I (x : M)).symm z = (Subtype.val ∘ (extChartAt I x).symm) z :=
    (U.coe_extChartAt_symm_apply x hz).symm
  have hd : mfderivWithin 𝓘(ℝ, E) I (Subtype.val ∘ (extChartAt I x).symm) (range I) z =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I (x : M)).symm (range I) z :=
    hev.symm.mfderivWithin_eq hpt.symm
  rw [RoughForm.inChartAt_mpullback γ _ x hz, hd, ← Function.comp_apply (f := Subtype.val), ← hpt]
  ext v
  exact (RoughForm.inChartAt_apply γ (x : M) z v).symm

variable [MeasureSpace E]

/-- The restriction of a locally `Lᵖ` form to an open subset `U` is locally `Lᵖ`, for the charts
that `U` inherits from `M`. -/
theorem MemLpLocForm.mpullback_subtype_val [OpensMeasurableSpace E] (hθ : MemLpLocForm I p θ)
    (U : Opens M) : MemLpLocForm I p (mpullback I I (Subtype.val : U → M) θ) :=
  memLpLocForm_iff.2 fun x ↦ (memLpLocForm_iff.1 hθ x).congr_mono
    (fun _ hz ↦ RoughForm.inChartAt_mpullback_subtype_val θ x hz) (U.extChartAt_target_subset x)

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless]

/-- **Locality.** On a boundaryless `C¹` manifold, a form is locally `Lᵖ` when every point has an
open neighbourhood `U` on which its restriction is locally `Lᵖ`. -/
theorem memLpLocForm_of_forall_exists_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧
      MemLpLocForm I p (mpullback I I (Subtype.val : U → M) θ)) :
    MemLpLocForm I p θ := by
  refine memLpLocForm_iff.2 fun c ↦ memLpLoc_iff_locally.2 fun z₀ hz₀ ↦ ?_
  obtain ⟨U, hyU, hU⟩ := h ((extChartAt I c).symm z₀)
  set y : M := (extChartAt I c).symm z₀
  -- Read `θ` near `y` in the chart at `y` restricted to `U`.
  let e := (chartAt H y).restr U
  have he : e ∈ IsManifold.maximalAtlas I 1 M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas y) U.isOpen
  have hes : e.source = (chartAt H y).source ∩ U := by simp [e, U.isOpen.interior_eq]
  have hu : MemLpLoc p (e.extend I).target
      ((θ.inChartAt y ∘ extChartAt I y) ∘ (e.extend I).symm) := by
    rw [U.extend_restr_chartAt_target hyU]
    refine (memLpLocForm_iff.1 hU ⟨y, hyU⟩).congr fun w hw ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, U.extend_restr_chartAt_symm_apply hyU hw,
      U.coe_extChartAt_symm_apply _ hw, (extChartAt I y).right_inv
        (U.extChartAt_target_subset ⟨y, hyU⟩ hw), RoughForm.inChartAt_mpullback_subtype_val θ _ hw]
  -- Change variables to the chart at `c`.
  let V : Set E := (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' e.source
  have hV : IsOpen V := (chartAt H c).isOpen_extend_target_inter_preimage (I := I) e.open_source
  have huV : MemLpLoc p V ((θ.inChartAt y ∘ extChartAt I y) ∘ (extChartAt I c).symm) :=
    memLpLoc_extend_target_inter_of_mem_maximalAtlas he (IsManifold.chart_mem_maximalAtlas c) hu
  -- The derivative of the change of charts acts by a continuous family of linear maps.
  let f : E → E := extChartAt I y ∘ (extChartAt I c).symm
  have hf : ContDiffOn ℝ 1 f V :=
    (I.contDiffOn_extend_comp_extend_symm (IsManifold.chart_mem_maximalAtlas c)
      (IsManifold.chart_mem_maximalAtlas y)).mono
        (inter_subset_inter_right _ (preimage_mono (hes ▸ inter_subset_left)))
  have hA : MemLpLoc ∞ V fun z ↦ ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k)
      (F := F) (fderiv ℝ f z) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hV le_rfl)).memLpLoc
  refine ⟨V, inter_mem_nhdsWithin _ ((((chartAt H c).continuousOn_extend_symm (I := I)) z₀
    hz₀).continuousAt ((isOpen_extChartAt_target c).mem_nhds hz₀) |>.preimage_mem_nhds
      (e.open_source.mem_nhds (hes ▸ ⟨mem_chart_source H y, hyU⟩))),
    (hA.clm_apply (r := p) huV).congr fun z hz ↦ ?_⟩
  rw [RoughForm.inChartAt_eq_compContinuousLinearMap θ hz.1
    (by rw [extChartAt_source]; exact (hes ▸ hz.2 : _ ∈ (chartAt H y).source ∩ U).1),
    I.range_eq_univ, fderivWithin_univ]
  -- `compContinuousLinearMapCLM` is `compContinuousLinearMap`, and `f` is the change of charts.
  rfl

/-- **Sheaf property.** On a boundaryless `C¹` manifold covered by open sets `U i`, a form is
locally `Lᵖ` exactly when each restriction is. -/
theorem memLpLocForm_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    MemLpLocForm I p θ ↔
      ∀ i, MemLpLocForm I p (mpullback I I (Subtype.val : U i → M) θ) := by
  refine ⟨fun hθ i ↦ hθ.mpullback_subtype_val (U i), fun h ↦ memLpLocForm_of_forall_exists_opens
    fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.symm ▸ Opens.mem_top x : x ∈ iSup U)
  exact ⟨U i, hi, h i⟩

end TauCeti
