/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Geometry.Manifold.Sobolev.Map.Opens
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# Restriction and locality of weak differentials of functions

A weak differential `Du` of a function `u : M → F` (`TauCeti.HasWeakMFDerivFun`), possibly
discontinuous, restricts to every open subset `U` of `M`, with the charts that `U` inherits: the
restriction of `u` has the weak differential `x ↦ Du x ∘ dι_x`, with `ι : U → M` the inclusion
(`TauCeti.HasWeakMFDerivFun.comp_subtypeVal`). Conversely, on a boundaryless `C¹` manifold, being a
weak differential is a local condition on `M`: it can be tested on the open sets of any cover
(`TauCeti.hasWeakMFDerivFun_of_forall_exists_opens`,
`TauCeti.hasWeakMFDerivFun_iff_of_iSup_eq_top`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → F} {Du : (x : M) → TangentSpace I x →L[ℝ] F}

variable [MeasureSpace E]

/-- A weak differential `Du` of `u` restricts to an open subset `U` of `M`: at `x : U` it is `Du x`
composed with the differential of the inclusion, which is the identity of the model space. -/
theorem HasWeakMFDerivFun.comp_subtypeVal [OpensMeasurableSpace E] (hu : HasWeakMFDerivFun I u Du)
    (U : Opens M) :
    HasWeakMFDerivFun I (u ∘ ((↑) : U → M))
      fun x : U ↦ (Du x).comp (mfderiv I I ((↑) : U → M) x) :=
  hasWeakMFDerivMap_modelWithCornersSelf_iff.1
    ((hasWeakMFDerivMap_modelWithCornersSelf_iff (Df := Du).2 hu).comp_subtypeVal U)

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless]

/-- **Locality.** On a boundaryless `C¹` manifold, `Du` is a weak differential of `u` when every
point has an open neighbourhood `U` on which the restriction of `Du` is a weak differential of the
restriction of `u`. The function `u` need not be continuous. -/
theorem hasWeakMFDerivFun_of_forall_exists_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ HasWeakMFDerivFun I (u ∘ ((↑) : U → M))
      fun x : U ↦ (Du x).comp (mfderiv I I ((↑) : U → M) x)) :
    HasWeakMFDerivFun I u Du := by
  refine hasWeakMFDerivFun_iff_of_boundaryless.2 fun x ↦ ?_
  have : CompleteSpace F := by
    obtain ⟨U, hxU, hU⟩ := h x
    exact (hasWeakMFDerivFun_iff.1 hU ⟨x, hxU⟩).completeSpace
  refine hasWeakFDerivOn_extend_of_forall_exists (IsManifold.chart_mem_maximalAtlas x)
    fun z _ ↦ ?_
  obtain ⟨U, hzU, hU⟩ := h z
  refine ⟨(chartAt H z).restr U,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas z) U.isOpen,
    by simp [U.isOpen.interior_eq, hzU], ?_⟩
  have hΩ : (⟨(((chartAt H z).restr U).extend I).target,
      ((chartAt H z).restr U).isOpen_extend_target⟩ : Opens E) =
      ⟨interior (extChartAt I (⟨z, hzU⟩ : U)).target, isOpen_interior⟩ :=
    Opens.ext ((U.extend_restr_chartAt_target hzU).trans
      (isOpen_extChartAt_target (I := I) (⟨z, hzU⟩ : U)).interior_eq.symm)
  rw [hΩ]
  refine ((hasWeakMFDerivFun_iff.1 hU ⟨z, hzU⟩).congr_ae
    (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun y hy ↦ ?_)).congr_ae_deriv
      (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun y hy ↦ ?_)
  · simp only [Function.comp_apply, U.extend_restr_chartAt_symm_apply hzU (interior_subset hy)]
  · -- The restricted chart has the inverse of the chart at `z`, so the two expressions agree.
    have hsymm : ⇑(((chartAt H z).restr U).extend I).symm = ((chartAt H z).extend I).symm := by
      ext w
      simp only [OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.restr_symm_apply,
        Function.comp_apply]
    refine (chartWeakMFDeriv_eq_chartTangentHom (u ∘ ((↑) : U → M)) _ y).trans <|
      (chartTangentHom_comp_of_extChartAt_symm_eq (θ := ((↑) : U → M)) continuous_subtypeVal
        U.extChartAt_target_subset (fun x _ hy ↦ U.coe_extChartAt_symm_apply x hy) _ ⟨z, hzU⟩
        (interior_subset hy)).trans <| (chartWeakMFDeriv_eq_chartTangentHom u _ y).symm.trans ?_
    rw [chartWeakMFDeriv_apply, chartWeakMFDeriv_apply, hsymm]

/-- **Sheaf property.** On a boundaryless `C¹` manifold covered by open sets `U i`, the family `Du`
is a weak differential of `u` exactly when its restriction to each `U i` is a weak differential of
the restriction of `u`. -/
theorem hasWeakMFDerivFun_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    HasWeakMFDerivFun I u Du ↔ ∀ i, HasWeakMFDerivFun I (u ∘ ((↑) : U i → M))
      fun x : U i ↦ (Du x).comp (mfderiv I I ((↑) : U i → M) x) := by
  refine ⟨fun h i ↦ h.comp_subtypeVal (U i),
    fun h ↦ hasWeakMFDerivFun_of_forall_exists_opens fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top x))
  exact ⟨U i, hi, h i⟩

end TauCeti
