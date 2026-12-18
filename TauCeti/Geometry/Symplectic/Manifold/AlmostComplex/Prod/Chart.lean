/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic

/-!
# Block almost complex structures read in product charts

A smooth block structure `TauCeti.SmoothAlmostComplexStructure.prodFamily J K hK` on `P × M` acts
by `(a, y) ↦ (J a, K y)`. Read in a product chart of `P × M`
(`TauCeti.SmoothAlmostComplexStructure.inChart`), it still sends horizontal vectors `(w, 0)` to
horizontal vectors (`TauCeti.SmoothAlmostComplexStructure.snd_inChart_prodFamily_apply_mk_zero`),
because the product chart is a product of charts and its differential respects the splitting. As
this holds on the whole chart target, every derivative of the chart reading at the chart centre
also keeps horizontal vectors horizontal
(`TauCeti.SmoothAlmostComplexStructure.snd_fderiv_inChart_prodFamily_apply_mk_zero`).

For the product `TauCeti.SmoothAlmostComplexStructure.prod J L` of two smooth structures the
reading in a product chart is the block of the readings of `J` and `L` in the charts of the
factors, on the whole chart target (`TauCeti.SmoothAlmostComplexStructure.inChart_prod_apply`,
`TauCeti.SmoothAlmostComplexStructure.eqOn_inChart_prod`).
-/

public section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H P F H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  (J : SmoothAlmostComplexStructure I P)
  (K : ∀ p : P × M, AlmostComplexStructure (TangentSpace I' p.2))
  (hK : ContMDiff (I.prod I') (I'.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun p ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))

/-- **A block structure keeps horizontal vectors horizontal in product charts.** Read in a product
chart of `P × M`, a block structure sends a horizontal vector `(w, 0)` to a horizontal vector. -/
theorem snd_inChart_prodFamily_apply_mk_zero (p : P × M) {q : E × F}
    (hq : q ∈ (extChartAt (I.prod I') p).target) (w : E) :
    ((prodFamily J K hK).inChart p q ((w, 0) : E × F)).2 = 0 := by
  set pt := (extChartAt (I.prod I') p).symm q
  have hpt : pt ∈ (extChartAt (I.prod I') p).source := (extChartAt (I.prod I') p).map_target hq
  have h₁ : mfderivWithin 𝓘(ℝ, E × F) (I.prod I') (extChartAt (I.prod I') p).symm
      (range (I.prod I')) q ((w, 0) : E × F) = (Manifold.tangentSpaceProdEquiv pt).symm
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p.1).symm (range I) q.1 w, 0) := by
    rw [Manifold.mfderivWithin_extChartAt_prod_symm_apply hq,
      Manifold.tangentSpaceProdEquiv_symm_apply]
    exact Prod.ext rfl (map_zero _)
  have h₂ (a : TangentSpace I pt.1) :
      prodFamily J K hK pt ((Manifold.tangentSpaceProdEquiv pt).symm (a, 0)) =
        (Manifold.tangentSpaceProdEquiv pt).symm (J pt.1 a, 0) := by
    rw [prodFamily_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  rw [inChart_apply_eq_mfderiv _ _ hq, h₁]
  -- The structure is applied at the point `(extChartAt _ p).symm q` that `pt` abbreviates, which
  -- `rw` does not identify with `pt` inside the coercion of the structure to a function.
  erw [h₂]
  rw [mfderiv_extChartAt_prod_apply hpt, Manifold.tangentSpaceProdEquiv_symm_apply]
  exact map_zero _

/-- At the centre of a product chart, every derivative of a block structure read in the chart keeps
horizontal vectors horizontal. -/
theorem snd_fderiv_inChart_prodFamily_apply_mk_zero [I.Boundaryless] [I'.Boundaryless]
    (p : P × M) (ξ : E × F) (w : E) :
    (fderiv ℝ ((prodFamily J K hK).inChart p) (extChartAt (I.prod I') p p) ξ
      ((w, 0) : E × F)).2 = 0 := by
  set J' := (prodFamily J K hK).inChart p
  have hmem : (extChartAt (I.prod I') p).target ∈ 𝓝 (extChartAt (I.prod I') p p) :=
    extChartAt_target_mem_nhds _
  have hJ' : DifferentiableAt ℝ J' (extChartAt (I.prod I') p p) :=
    ((prodFamily J K hK).contDiffAt_inChart _ (mem_of_mem_nhds hmem)).differentiableAt (by simp)
  -- `L T = (T (w, 0)).2` vanishes on `J'` near the centre, so its derivative vanishes there.
  set L : ((E × F) →L[ℝ] E × F) →L[ℝ] F := (ContinuousLinearMap.snd ℝ E F).comp
    (ContinuousLinearMap.apply ℝ (E × F) ((w, 0) : E × F) : ((E × F) →L[ℝ] E × F) →L[ℝ] E × F)
  have hg : (fun q ↦ L (J' q)) =ᶠ[𝓝 (extChartAt (I.prod I') p p)] fun _ ↦ (0 : F) := by
    filter_upwards [hmem] with q hq
    exact snd_inChart_prodFamily_apply_mk_zero J K hK p hq w
  have h := (L.hasFDerivAt.comp _ hJ'.hasFDerivAt).fderiv.symm.trans hg.fderiv_eq
  rw [fderiv_const_apply] at h
  exact congrArg (fun T : (E × F) →L[ℝ] F ↦ T ξ) h

section Prod

variable (L : SmoothAlmostComplexStructure I' M)

/-- **The product structure in a product chart.** Read in the product chart of `P × M` at `p`, the
product `J × L` acts on a vector `(v, w)` by `J` read in the chart of `P` at `p.1` on `v` and by
`L` read in the chart of `M` at `p.2` on `w`. -/
theorem inChart_prod_apply (p : P × M) {q : E × F} (hq : q ∈ (extChartAt (I.prod I') p).target)
    (v : E × F) :
    (prod J L).inChart p q v = (J.inChart p.1 q.1 v.1, L.inChart p.2 q.2 v.2) := by
  have hq' : q.1 ∈ (extChartAt I p.1).target ∧ q.2 ∈ (extChartAt I' p.2).target := by
    rwa [extChartAt_prod, PartialEquiv.prod_target, mem_prod] at hq
  have hpt : (extChartAt (I.prod I') p).symm q ∈ (extChartAt (I.prod I') p).source :=
    (extChartAt (I.prod I') p).map_target hq
  have hsymm : (extChartAt (I.prod I') p).symm q =
      ((extChartAt I p.1).symm q.1, (extChartAt I' p.2).symm q.2) := by
    simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe]
  rw [inChart_apply_eq_mfderiv _ _ hq, inChart_apply_eq_mfderiv _ _ hq'.1,
    inChart_apply_eq_mfderiv _ _ hq'.2, Manifold.mfderivWithin_extChartAt_prod_symm_apply hq,
    mfderiv_extChartAt_prod_apply hpt, hsymm]
  -- After `Manifold.mfderivWithin_extChartAt_prod_symm_apply` the structure is applied to a pair
  -- of model vectors rather than to a tangent vector of the product, so `rw` does not match the
  -- coercions in `prod_apply` and in the identifications of product tangent spaces.
  erw [prod_apply, Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- What remains are projections of explicit pairs.
  rfl

/-- On the target of the product chart of `P × M` at `p`, the product `J × L` read in that chart
is the block field of `J` and `L` read in the charts of the factors. -/
theorem eqOn_inChart_prod (p : P × M) :
    EqOn ((prod J L).inChart p) (fun q ↦ (J.inChart p.1 q.1).prodMap (L.inChart p.2 q.2))
      (extChartAt (I.prod I') p).target := fun _ hq ↦
  ContinuousLinearMap.ext fun v ↦ inChart_prod_apply J L p hq v

end Prod

end TauCeti.SmoothAlmostComplexStructure
