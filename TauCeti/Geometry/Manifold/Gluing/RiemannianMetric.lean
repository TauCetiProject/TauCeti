/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.MFDeriv.Sigma
import TauCeti.Geometry.Manifold.MFDeriv.Sum
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.Riemannian.Sigma

/-!
# Gluing Riemannian metrics

When a `C^(n+1)` partial diffeomorphism identifies two `C^n` metrics on their overlap, the
metrics descend to the glued manifold. The pullbacks along the two inclusions determine
the descended metric.
This uses descent from a disjoint union, as in `Bundle.ContMDiffRiemannianMetric.connectedSum`.
This applies to exact Riemannian collar attachments, including cylindrical cap gluing.
For a jointly surjective family of local diffeomorphisms with a common model, the same descent
construction produces a unique metric when the local metrics agree on tangent vectors with the
same image under the differentials.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Bundle.ContMDiffRiemannianMetric Function
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {n : ℕ∞ω}
  {I : ModelWithCorners ℝ E H} {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H Y]
  [IsManifold I (n + 1) X] [IsManifold I (n + 1) Y]
  (Φ : PartialDiffeomorph I I Y X (n + 1))

local notation "P" => Φ.toOpenPartialHomeomorph
local notation "Z" => Φ.toOpenPartialHomeomorph.glueData.toGlueData.glued
local notation "charts" => Φ.toOpenPartialHomeomorph.glueData.chartedSpace H
local notation "c1" Q => (IsManifold.of_le (I := I) (M := Q) (n := n + 1) (m := 1) le_add_self)

private def glueSumMap : X ⊕ Y → Z :=
  Sum.elim (P).glueInl (P).glueInr

omit [IsManifold I (n + 1) X] [IsManifold I (n + 1) Y] in
private theorem glueSumMap_surjective : Surjective (glueSumMap Φ) := by
  intro z
  rcases (P).exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨Sum.inl x, hx⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem isLocalDiffeomorph_glueSumMap :
    letI : ChartedSpace H Z := charts
    IsLocalDiffeomorph I I (n + 1) (glueSumMap Φ) := by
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

variable [IsManifold I 1 X] [IsManifold I 1 Y]
  (g : ContMDiffRiemannianMetric I n E (TangentSpace I : X → Type _))
  (g' : ContMDiffRiemannianMetric I n E (TangentSpace I : Y → Type _))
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
  have hn : n + 1 ≠ 0 := by simp
  have hinj := (Φ.isLocalDiffeomorph_glueInl.isInvertible_mfderiv hn (Φ y)).injective
  have hv' : v = mfderiv I I Φ y v' :=
    hinj (hv.trans (Φ.mfderiv_glueInl_mfderiv_eq_mfderiv_glueInr hn hy v').symm)
  have hw' : w = mfderiv I I Φ y w' :=
    hinj (hw.trans (Φ.mfderiv_glueInl_mfderiv_eq_mfderiv_glueInr hn hy w').symm)
  exact (g.sumTangentSpace_inner_inl g' (Φ y) v w).trans <|
    (congrArg₂ (fun a b ↦ g.inner (Φ y) a b) hv' hw').trans <|
    (hΦ y hy v' w').trans (g.sumTangentSpace_inner_inr g' y v' w').symm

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
    letI : IsManifold I (n + 1) Z := Φ.isManifold_glueData
    letI : IsManifold I 1 Z := c1 Z
    ContMDiffRiemannianMetric I n E (fun z : Z ↦ TangentSpace I z) :=
  letI : ChartedSpace H Z := charts
  letI := Φ.isManifold_glueData
  let _ : IsManifold I 1 Z := c1 Z
  (g.sumTangentSpace g').descend Φ.isLocalDiffeomorph_glueSumMap Φ.glueSumMap_surjective
    (Φ.glueSumMetric_inner_eq g g' hΦ)

/-- The pullback along the left inclusion recovers the left metric. -/
@[simp]
theorem gluedRiemannianMetric_inner_glueInl (x : X) (v w : TangentSpace I x) :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I (n + 1) Z := Φ.isManifold_glueData
    letI : IsManifold I 1 Z := c1 Z
    (Φ.gluedRiemannianMetric g g' hΦ).inner ((P).glueInl x)
      (mfderiv I I (P).glueInl x v) (mfderiv I I (P).glueInl x w) = g.inner x v w := by
  let : ChartedSpace H Z := charts
  let := Φ.isManifold_glueData
  let _ : IsManifold I 1 Z := c1 Z
  have h := (g.sumTangentSpace g').descend_inner_mfderiv_of_eq Φ.isLocalDiffeomorph_glueSumMap
    Φ.glueSumMap_surjective (Φ.glueSumMetric_inner_eq g g' hΦ)
    (x := Sum.inl x) (y := (P).glueInl x) rfl v w
  simpa only [gluedRiemannianMetric, Φ.mfderiv_glueSumMap_inl, sumTangentSpace_inner_inl] using h

/-- The pullback along the right inclusion recovers the right metric. -/
@[simp]
theorem gluedRiemannianMetric_inner_glueInr (y : Y) (v w : TangentSpace I y) :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I (n + 1) Z := Φ.isManifold_glueData
    letI : IsManifold I 1 Z := c1 Z
    (Φ.gluedRiemannianMetric g g' hΦ).inner ((P).glueInr y)
      (mfderiv I I (P).glueInr y v) (mfderiv I I (P).glueInr y w) = g'.inner y v w := by
  let : ChartedSpace H Z := charts
  let := Φ.isManifold_glueData
  let _ : IsManifold I 1 Z := c1 Z
  have h := (g.sumTangentSpace g').descend_inner_mfderiv_of_eq Φ.isLocalDiffeomorph_glueSumMap
    Φ.glueSumMap_surjective (Φ.glueSumMetric_inner_eq g g' hΦ)
    (x := Sum.inr y) (y := (P).glueInr y) rfl v w
  simpa only [gluedRiemannianMetric, Φ.mfderiv_glueSumMap_inr, sumTangentSpace_inner_inr] using h

/-- The pullbacks along the two inclusions uniquely determine the metric on the gluing. -/
theorem eq_gluedRiemannianMetric_of_inner_glueInl_glueInr :
    letI : ChartedSpace H Z := charts
    letI : IsManifold I (n + 1) Z := Φ.isManifold_glueData
    letI : IsManifold I 1 Z := c1 Z
    ∀ (k : ContMDiffRiemannianMetric I n E (fun z : Z ↦ TangentSpace I z)),
      (∀ x (v w : TangentSpace I x),
        k.inner ((P).glueInl x) (mfderiv I I (P).glueInl x v) (mfderiv I I (P).glueInl x w) =
          g.inner x v w) →
      (∀ y (v w : TangentSpace I y),
        k.inner ((P).glueInr y) (mfderiv I I (P).glueInr y v) (mfderiv I I (P).glueInr y w) =
          g'.inner y v w) →
      k = Φ.gluedRiemannianMetric g g' hΦ := by
  let : ChartedSpace H Z := charts
  let := Φ.isManifold_glueData
  let _ : IsManifold I 1 Z := c1 Z
  intro k hl hr
  ext z v w
  rcases (P).exists_glueInl_eq_or_exists_glueInr_eq z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hs := (Φ.isLocalDiffeomorph_glueInl.isInvertible_mfderiv (by simp) x).surjective
    obtain ⟨v, rfl⟩ := hs v
    obtain ⟨w, rfl⟩ := hs w
    rw [hl, Φ.gluedRiemannianMetric_inner_glueInl]
  · have hs := (Φ.isLocalDiffeomorph_glueInr.isInvertible_mfderiv (by simp) y).surjective
    obtain ⟨v, rfl⟩ := hs v
    obtain ⟨w, rfl⟩ := hs w
    rw [hr, Φ.gluedRiemannianMetric_inner_glueInr]

end PartialDiffeomorph

open Bundle Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] {n : ℕ∞ω}

/-- Given a jointly surjective family of `C^(n+1)` local diffeomorphisms, compatible `C^n`
metrics on their domains determine a unique metric whose pullbacks recover the given metrics. -/
theorem existsUnique_contMDiffRiemannianMetric_of_isLocalDiffeomorph {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace H Z]
    [IsManifold I 1 Z] [∀ i, IsManifold I 1 (M i)] {c : ∀ i, M i → Z}
    (hsmooth : ∀ i, IsLocalDiffeomorph I I (n + 1) (c i))
    (hcover : ∀ z, ∃ i x, c i x = z)
    (g : ∀ i, ContMDiffRiemannianMetric I n E (TangentSpace I : M i → Type _))
    (hglue : ∀ i j (x : M i) (y : M j), c i x = c j y → ∀ v w v' w' : E,
      mfderiv I I (c i) x v = mfderiv I I (c j) y v' →
      mfderiv I I (c i) x w = mfderiv I I (c j) y w' → (g i).inner x v w = (g j).inner y v' w') :
    ∃! G : ContMDiffRiemannianMetric I n E (TangentSpace I : Z → Type _),
      ∀ i (x : M i) (v w : E), G.inner (c i x) (mfderiv I I (c i) x v)
        (mfderiv I I (c i) x w) = (g i).inner x v w := by
  let f := fun x : Σ i, M i ↦ c x.1 x.2
  have hsurj : Surjective f := fun z ↦ let ⟨i, x, h⟩ := hcover z; ⟨⟨i, x⟩, h⟩
  have hf : IsLocalDiffeomorph I I (n + 1) f :=
    isLocalDiffeomorph_sigma_iff.mpr hsmooth
  have hdf (i) (x : M i) (v : E) :
      mfderiv I I f (⟨i, x⟩ : Σ i, M i) v =
        mfderiv I I (c i) x v :=
    (mfderiv_comp_sigmaMk_apply ((hf ⟨i, x⟩).mdifferentiableAt (by simp)) v).symm
  have hcompat (x y : Σ i, M i) (v w v' w' : E) (hxy : f x = f y)
      (hv : mfderiv I I f x v = mfderiv I I f y v')
      (hw : mfderiv I I f x w = mfderiv I I f y w') :
      (ContMDiffRiemannianMetric.sigmaTangentSpace g).inner x v w =
        (ContMDiffRiemannianMetric.sigmaTangentSpace g).inner y v' w' := by
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    rw [hdf, hdf] at hv hw
    rw [ContMDiffRiemannianMetric.sigmaTangentSpace_inner_mk,
      ContMDiffRiemannianMetric.sigmaTangentSpace_inner_mk]
    exact hglue i j x y hxy v w v' w' hv hw
  let G := (ContMDiffRiemannianMetric.sigmaTangentSpace g).descend hf hsurj hcompat
  have hG (i) (x : M i) (v w : E) : G.inner (c i x) (mfderiv I I (c i) x v)
      (mfderiv I I (c i) x w) = (g i).inner x v w := by
    have h := (ContMDiffRiemannianMetric.sigmaTangentSpace g).descend_inner_mfderiv
      hf hsurj hcompat ⟨i, x⟩ v w
    rwa [hdf, hdf, ContMDiffRiemannianMetric.sigmaTangentSpace_inner_mk] at h
  refine ⟨G, hG, fun k hk ↦ ?_⟩
  ext z v w
  obtain ⟨i, x, rfl⟩ := hcover z
  have hs := ((hsmooth i).isInvertible_mfderiv (by simp) x).surjective
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  exact (hk i x v w).trans (hG i x v w).symm

end TauCeti
