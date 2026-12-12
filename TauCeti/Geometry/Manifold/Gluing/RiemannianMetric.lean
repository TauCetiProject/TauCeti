/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.MFDeriv.Sum
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent

/-!
# Gluing Riemannian metrics

When a partial diffeomorphism identifies two smooth metrics on their overlap, the metrics
descend to the glued manifold. The chart formulas recover each input metric on its piece.
This applies to exact Riemannian collar attachments, including cylindrical cap gluing.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Function
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H Y]
  [IsManifold I ∞ X] [IsManifold I ∞ Y]
  (Φ : PartialDiffeomorph I I Y X ∞)

local notation "P" => Φ.toOpenPartialHomeomorph
local notation "Z" => Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued
local notation "charts" => Φ.toOpenPartialHomeomorph.glueData.chartedSpace H

private def glueSumMap : X ⊕ Y → Z :=
  Sum.elim (P).glueInl (P).glueInr

omit [IsManifold I ∞ X] [IsManifold I ∞ Y] in
private theorem glueSumMap_surjective : Surjective (glueSumMap Φ) := by
  intro z
  rcases (P).exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨Sum.inl x, hx⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem isLocalDiffeomorph_glueSumMap :
    letI : ChartedSpace H Z := charts
    IsLocalDiffeomorph I I (∞ + 1) (glueSumMap Φ) := by
  let : ChartedSpace H Z := charts
  intro z
  cases z with
  | inl x =>
    refine IsLocalDiffeomorphAt.of_comp_right (e := Sum.inl) ?_
      (TauCeti.isLocalDiffeomorph_sumInl x)
    simpa [glueSumMap, Function.comp_def] using Φ.isLocalDiffeomorph_glueInl x
  | inr y =>
    refine IsLocalDiffeomorphAt.of_comp_right (e := Sum.inr) ?_
      (TauCeti.isLocalDiffeomorph_sumInr y)
    simpa [glueSumMap, Function.comp_def] using Φ.isLocalDiffeomorph_glueInr y

private theorem mfderiv_glueSumMap_inl (x : X) (v : TangentSpace I x) :
    letI : ChartedSpace H Z := charts
    mfderiv I I (glueSumMap Φ) (Sum.inl x) v = mfderiv I I (P).glueInl x v := by
  let : ChartedSpace H Z := charts
  exact (TauCeti.mfderiv_comp_sumInl_apply
    ((Φ.isLocalDiffeomorph_glueSumMap (Sum.inl x)).mdifferentiableAt (by simp)) v).symm

private theorem mfderiv_glueSumMap_inr (y : Y) (v : TangentSpace I y) :
    letI : ChartedSpace H Z := charts
    mfderiv I I (glueSumMap Φ) (Sum.inr y) v = mfderiv I I (P).glueInr y v := by
  let : ChartedSpace H Z := charts
  exact (TauCeti.mfderiv_comp_sumInr_apply
    ((Φ.isLocalDiffeomorph_glueSumMap (Sum.inr y)).mdifferentiableAt (by simp)) v).symm

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _))
  (g' : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : Y → Type _))
  (hΦ : ∀ y ∈ Φ.source, ∀ v w : TangentSpace I y,
    g.inner (Φ y) (mfderiv I I Φ y v) (mfderiv I I Φ y w) = g'.inner y v w)

include hΦ in
private theorem inner_glueSumMap_inl_eq_inr {x : X} {y : Y}
    (v w : TangentSpace I x) (v' w' : TangentSpace I y) (h : (P).glueInl x = (P).glueInr y) :
    letI : ChartedSpace H Z := charts
    mfderiv I I (P).glueInl x v = mfderiv I I (P).glueInr y v' →
    mfderiv I I (P).glueInl x w = mfderiv I I (P).glueInr y w' →
    (g.sumTangentSpace g').inner (Sum.inl x) v w =
      (g.sumTangentSpace g').inner (Sum.inr y) v' w' := by
  let : ChartedSpace H Z := charts
  obtain ⟨hy, rfl⟩ := (P).glueInl_eq_glueInr_iff.mp h
  intro hv hw
  have hinj := (Φ.isLocalDiffeomorph_glueInl.isInvertible_mfderiv (by simp) (Φ y)).injective
  rw [g.sumTangentSpace_inner_inl, g.sumTangentSpace_inner_inr,
    hinj (hv.trans (Φ.mfderiv_glueInl_mfderiv_eq_mfderiv_glueInr (by simp) hy v').symm),
    hinj (hw.trans (Φ.mfderiv_glueInl_mfderiv_eq_mfderiv_glueInr (by simp) hy w').symm)]
  exact hΦ y hy v' w'

include hΦ in
private theorem glueSumMetric_inner_eq :
    letI : ChartedSpace H Z := charts
    ∀ (x y : X ⊕ Y) (v w : TangentSpace I x) (v' w' : TangentSpace I y),
      glueSumMap Φ x = glueSumMap Φ y →
      mfderiv I I (glueSumMap Φ) x v = mfderiv I I (glueSumMap Φ) y v' →
      mfderiv I I (glueSumMap Φ) x w = mfderiv I I (glueSumMap Φ) y w' →
      (g.sumTangentSpace g').inner x v w = (g.sumTangentSpace g').inner y v' w' := by
  let : ChartedSpace H Z := charts
  have hSame (x : X ⊕ Y) (v w v' w' : TangentSpace I x)
      (hv : mfderiv I I (glueSumMap Φ) x v = mfderiv I I (glueSumMap Φ) x v')
      (hw : mfderiv I I (glueSumMap Φ) x w = mfderiv I I (glueSumMap Φ) x w') :
      (g.sumTangentSpace g').inner x v w = (g.sumTangentSpace g').inner x v' w' := by
    have hinj := (Φ.isLocalDiffeomorph_glueSumMap.isInvertible_mfderiv (by simp) x).injective
    rw [hinj hv, hinj hw]
  intro x y v w v' w' h hv hw
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      obtain rfl : x = y := (P).isOpenEmbedding_glueInl.injective h
      exact hSame (Sum.inl x) v w v' w' hv hw
    | inr y =>
      refine Φ.inner_glueSumMap_inl_eq_inr g g' hΦ v w v' w' h ?_ ?_
      · exact (Φ.mfderiv_glueSumMap_inl x v).symm.trans
          (hv.trans (Φ.mfderiv_glueSumMap_inr y v'))
      · exact (Φ.mfderiv_glueSumMap_inl x w).symm.trans
          (hw.trans (Φ.mfderiv_glueSumMap_inr y w'))
  | inr x =>
    cases y with
    | inl y =>
      symm
      refine Φ.inner_glueSumMap_inl_eq_inr g g' hΦ v' w' v w h.symm ?_ ?_
      · exact (Φ.mfderiv_glueSumMap_inl y v').symm.trans
          (hv.symm.trans (Φ.mfderiv_glueSumMap_inr x v))
      · exact (Φ.mfderiv_glueSumMap_inl y w').symm.trans
          (hw.symm.trans (Φ.mfderiv_glueSumMap_inr x w))
    | inr y =>
      obtain rfl : x = y := (P).isOpenEmbedding_glueInr.injective h
      exact hSame (Sum.inr x) v w v' w' hv hw

include hΦ in
/-- The metric on the gluing of two manifolds with metrics that agree through the transition. -/
def gluedRiemannianMetric :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I ∞ Z := Φ.isManifold_glueData
    ContMDiffRiemannianMetric I ∞ E (fun z : Z ↦ TangentSpace I z) :=
  letI : ChartedSpace H Z := charts
  letI := Φ.isManifold_glueData
  (g.sumTangentSpace g').descend Φ.isLocalDiffeomorph_glueSumMap Φ.glueSumMap_surjective
    (Φ.glueSumMetric_inner_eq g g' hΦ)

/-- The left chart pulls the glued metric back to the left metric. -/
theorem gluedRiemannianMetric_inner_glueInl (x : X) (v w : TangentSpace I x) :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I ∞ Z := Φ.isManifold_glueData
    (Φ.gluedRiemannianMetric g g' hΦ).inner ((P).glueInl x)
      (mfderiv I I (P).glueInl x v) (mfderiv I I (P).glueInl x w) = g.inner x v w := by
  let : ChartedSpace H Z := charts
  let := Φ.isManifold_glueData
  have h := (g.sumTangentSpace g').descend_inner_mfderiv_of_eq Φ.isLocalDiffeomorph_glueSumMap
    Φ.glueSumMap_surjective (Φ.glueSumMetric_inner_eq g g' hΦ)
    (x := Sum.inl x) (y := (P).glueInl x) rfl v w
  simpa only [gluedRiemannianMetric, Φ.mfderiv_glueSumMap_inl, sumTangentSpace_inner_inl] using h

/-- The right chart pulls the glued metric back to the right metric. -/
theorem gluedRiemannianMetric_inner_glueInr (y : Y) (v w : TangentSpace I y) :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I ∞ Z := Φ.isManifold_glueData
    (Φ.gluedRiemannianMetric g g' hΦ).inner ((P).glueInr y)
      (mfderiv I I (P).glueInr y v) (mfderiv I I (P).glueInr y w) = g'.inner y v w := by
  let : ChartedSpace H Z := charts
  let := Φ.isManifold_glueData
  have h := (g.sumTangentSpace g').descend_inner_mfderiv_of_eq Φ.isLocalDiffeomorph_glueSumMap
    Φ.glueSumMap_surjective (Φ.glueSumMetric_inner_eq g g' hΦ)
    (x := Sum.inr y) (y := (P).glueInr y) rfl v w
  simpa only [gluedRiemannianMetric, Φ.mfderiv_glueSumMap_inr, sumTangentSpace_inner_inr] using h

end PartialDiffeomorph
