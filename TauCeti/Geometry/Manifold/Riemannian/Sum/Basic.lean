/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Disjoint unions of Riemannian manifolds

The disjoint union `M ⊕ M'` of two manifolds modelled on the same space carries the Riemannian
metric which is a given metric `g₁` on `M` and a given metric `g₂` on `M'`. This file constructs
that metric and shows that it is `C^n` when `g₁` and `g₂` are. Each summand is open in `M ⊕ M'`
and its charts are those of the summand, so near a point of `M` the tangent-bundle trivializations
of `M ⊕ M'` are those of `M`, and the metric there is read in the same coordinates as `g₁`.

Disjoint unions are how manifolds with several components, such as the boundary of a bordism,
are assembled from connected pieces; the curvature of the disjoint union metric is computed in
`TauCeti.Geometry.Manifold.Riemannian.Isometry.Sum`.

## Main definitions and results

* `Bundle.RiemannianMetric.sumTangentSpace`: the disjoint union of two Riemannian metrics.
* `Bundle.RiemannianMetric.sumTangentSpace_inner_inl` and
  `Bundle.RiemannianMetric.sumTangentSpace_inner_inr`: it restricts to the given metrics on the two
  summands.
* `Bundle.ContMDiffRiemannianMetric.sumTangentSpace`: the disjoint union of two `C^n` Riemannian
  metrics, as a `C^n` Riemannian metric.
* `Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inl` and
  `Bundle.ContMDiffRiemannianMetric.sumTangentSpace_inner_inr`: it restricts to the given metrics
  on the two summands.
* `Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_sumTangentSpace`: forgetting smoothness, it
  is the disjoint union of the underlying Riemannian metrics.
* `Bundle.instRiemannianBundleSum`, `Bundle.instIsContMDiffRiemannianBundleSum`: when `M` and `M'`
  are Riemannian manifolds, `M ⊕ M'` is one, with the metric of each summand on that summand; the
  metric is `C^n` when both metrics are.
* `Bundle.riemannianBundle_g_inner_sum_inl`, `Bundle.riemannianBundle_g_inner_sum_inr`: on each
  summand, the metric of `M ⊕ M'` is that of the summand.
-/

public section

open Bundle Filter Manifold
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Bundle.RiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

/-- The disjoint union of Riemannian metrics `g₁` on `M` and `g₂` on `M'`: the Riemannian metric
on `M ⊕ M'` which is `g₁` on `M` and `g₂` on `M'`. It is the metric of the Riemannian manifold
`M ⊕ M'` (`Bundle.instRiemannianBundleSum`). -/
def sumTangentSpace (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
    (g₂ : RiemannianMetric (fun x : M' ↦ TangentSpace I x)) :
    RiemannianMetric (fun p : M ⊕ M' ↦ TangentSpace I p) where
  inner
    | .inl x => g₁.inner x
    | .inr y => g₂.inner y
  symm
    | .inl x => g₁.symm x
    | .inr y => g₂.symm y
  pos
    | .inl x => g₁.pos x
    | .inr y => g₂.pos y
  continuousAt
    | .inl x => g₁.continuousAt x
    | .inr y => g₂.continuousAt y
  isVonNBounded
    | .inl x => g₁.isVonNBounded x
    | .inr y => g₂.isVonNBounded y

variable
  (g₁ : RiemannianMetric (fun x : M ↦ TangentSpace I x))
  (g₂ : RiemannianMetric (fun x : M' ↦ TangentSpace I x))

/-- On `M`, the disjoint union of the metrics `g₁` and `g₂` is `g₁`. -/
@[simp]
theorem sumTangentSpace_inner_inl (x : M) :
    (g₁.sumTangentSpace g₂).inner (Sum.inl x) = g₁.inner x :=
  (rfl)

/-- On `M'`, the disjoint union of the metrics `g₁` and `g₂` is `g₂`. -/
@[simp]
theorem sumTangentSpace_inner_inr (y : M') :
    (g₁.sumTangentSpace g₂).inner (Sum.inr y) = g₂.inner y :=
  (rfl)

end Bundle.RiemannianMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']

/-- The disjoint union of `C^n` Riemannian metrics `g₁` on `M` and `g₂` on `M'`: the `C^n`
Riemannian metric on `M ⊕ M'` which is `g₁` on `M` and `g₂` on `M'`. Its fibre data is
`Bundle.RiemannianMetric.sumTangentSpace`. -/
def sumTangentSpace (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₂ : ContMDiffRiemannianMetric I n E (fun x : M' ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I n E (fun p : M ⊕ M' ↦ TangentSpace I p) where
  __ := g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric
  contMDiff
    | .inl x => by
      have h := g₁.contMDiff x
      rw [contMDiffAt_section_iff] at h ⊢
      -- Near `inl x`, the section is read through the retraction of `M ⊕ M'` onto `M` which
      -- collapses `M'` to `x`.
      have hr : ContMDiff I I n (Sum.elim id fun _ : M' ↦ x) :=
        contMDiff_id.sumElim contMDiff_const
      refine (h.comp (Sum.inl x) (hr (Sum.inl x))).congr_of_eventuallyEq ?_
      rw [nhds_inl, EventuallyEq, eventually_map]
      filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with z hz
      have hzM : z ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet := by
        rwa [TangentBundle.trivializationAt_baseSet]
      have hz' : (Sum.inl z : M ⊕ M') ∈
          (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inl x)).baseSet := by
        have : Nonempty H := nonempty_of_chartedSpace x
        simpa [ChartedSpace.sum_chartAt_inl] using hz
      -- The tangent-bundle trivializations of `M ⊕ M'` at `inl x` restrict to those of `M`.
      have hsymm (u : E) :
          (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inl x)).symm (Sum.inl z) u =
            (trivializationAt E (TangentSpace I : M → Type _) x).symm z u := by
        rw [← Trivialization.symmL_apply (R := ℝ) _ hz',
          ← Trivialization.symmL_apply (R := ℝ) _ hzM]
        exact DFunLike.congr_fun (TauCeti.Manifold.symmL_trivializationAt_sumInl) u
      ext v w
      refine (inCoordinates_apply_eq₂ hz' hz' (by simp)).trans
        (Eq.trans ?_ (inCoordinates_apply_eq₂ hzM hzM (by simp)).symm)
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_apply]
      rw [hsymm v, hsymm w, Sum.elim_inl, id_eq]
      -- The two sides now differ only in the fibre types `TangentSpace I (Sum.inl z)` and
      -- `TangentSpace I z` of the evaluated vectors, which are both `E` by definition.
      rfl
    | .inr y => by
      have h := g₂.contMDiff y
      rw [contMDiffAt_section_iff] at h ⊢
      have hr : ContMDiff I I n (Sum.elim (fun _ : M ↦ y) id) :=
        contMDiff_const.sumElim contMDiff_id
      refine (h.comp (Sum.inr y) (hr (Sum.inr y))).congr_of_eventuallyEq ?_
      rw [nhds_inr, EventuallyEq, eventually_map]
      filter_upwards [(chartAt H y).open_source.mem_nhds (mem_chart_source H y)] with z hz
      have hzM : z ∈ (trivializationAt E (TangentSpace I : M' → Type _) y).baseSet := by
        rwa [TangentBundle.trivializationAt_baseSet]
      have hz' : (Sum.inr z : M ⊕ M') ∈
          (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inr y)).baseSet := by
        have : Nonempty H := nonempty_of_chartedSpace y
        simpa [ChartedSpace.sum_chartAt_inr] using hz
      -- The tangent-bundle trivializations of `M ⊕ M'` at `inr y` restrict to those of `M'`.
      have hsymm (u : E) :
          (trivializationAt E (TangentSpace I : M ⊕ M' → Type _) (Sum.inr y)).symm (Sum.inr z) u =
            (trivializationAt E (TangentSpace I : M' → Type _) y).symm z u := by
        rw [← Trivialization.symmL_apply (R := ℝ) _ hz',
          ← Trivialization.symmL_apply (R := ℝ) _ hzM]
        exact DFunLike.congr_fun TauCeti.Manifold.symmL_trivializationAt_sumInr u
      ext v w
      refine (inCoordinates_apply_eq₂ hz' hz' (by simp)).trans
        (Eq.trans ?_ (inCoordinates_apply_eq₂ hzM hzM (by simp)).symm)
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_apply]
      rw [hsymm v, hsymm w, Sum.elim_inr, id_eq]
      -- The two sides now differ only in the fibre types `TangentSpace I (Sum.inr z)` and
      -- `TangentSpace I z` of the evaluated vectors, which are both `E` by definition.
      rfl

variable
  (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I n E (fun x : M' ↦ TangentSpace I x))

/-- On `M`, the disjoint union of the metrics `g₁` and `g₂` is `g₁`. -/
@[simp]
theorem sumTangentSpace_inner_inl (x : M) (v w : TangentSpace I x) :
    (g₁.sumTangentSpace g₂).inner (Sum.inl x) v w = g₁.inner x v w :=
  (rfl)

/-- On `M'`, the disjoint union of the metrics `g₁` and `g₂` is `g₂`. -/
@[simp]
theorem sumTangentSpace_inner_inr (y : M') (v w : TangentSpace I y) :
    (g₁.sumTangentSpace g₂).inner (Sum.inr y) v w = g₂.inner y v w :=
  (rfl)

/-- Forgetting smoothness of the disjoint union of `g₁` and `g₂` gives the disjoint union of the
underlying Riemannian metrics. -/
@[simp]
theorem toRiemannianMetric_sumTangentSpace :
    (g₁.sumTangentSpace g₂).toRiemannianMetric =
      g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric :=
  (rfl)

end Bundle.ContMDiffRiemannianMetric

namespace Bundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]

/-- **The disjoint union of two Riemannian manifolds is a Riemannian manifold**, with the metric of
`M` on `M` and the metric of `M'` on `M'`. -/
instance instRiemannianBundleSum : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
  ⟨RiemannianBundle.g.sumTangentSpace RiemannianBundle.g⟩

/-- On `M`, the metric of `M ⊕ M'` is that of `M`. -/
@[simp]
theorem riemannianBundle_g_inner_sum_inl (x : M) :
    (RiemannianBundle.g : RiemannianMetric (fun p : M ⊕ M' ↦ TangentSpace I p)).inner (.inl x) =
      (RiemannianBundle.g : RiemannianMetric (fun x : M ↦ TangentSpace I x)).inner x :=
  (rfl)

/-- On `M'`, the metric of `M ⊕ M'` is that of `M'`. -/
@[simp]
theorem riemannianBundle_g_inner_sum_inr (y : M') :
    (RiemannianBundle.g : RiemannianMetric (fun p : M ⊕ M' ↦ TangentSpace I p)).inner (.inr y) =
      (RiemannianBundle.g : RiemannianMetric (fun y : M' ↦ TangentSpace I y)).inner y :=
  (rfl)

/-- The metric of the disjoint union of two `C^n` Riemannian manifolds is `C^n`: it is the
disjoint union `Bundle.ContMDiffRiemannianMetric.sumTangentSpace` of the two metrics. -/
instance instIsContMDiffRiemannianBundleSum [IsManifold I 1 M] [IsManifold I 1 M'] {n : ℕ∞ω}
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I n E (fun x : M' ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I n E (fun p : M ⊕ M' ↦ TangentSpace I p) :=
  ⟨⟨(ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle.sumTangentSpace
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle).inner,
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle.sumTangentSpace
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle).contMDiff,
    fun p v w ↦ by
      rcases p with x | y
      · rw [← ContMDiffRiemannianMetric.toRiemannianMetric_inner,
          ContMDiffRiemannianMetric.toRiemannianMetric_sumTangentSpace,
          RiemannianMetric.sumTangentSpace_inner_inl,
          ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle,
          RiemannianMetric.inner_riemannianBundle (Sum.inl x), riemannianBundle_g_inner_sum_inl]
      · rw [← ContMDiffRiemannianMetric.toRiemannianMetric_inner,
          ContMDiffRiemannianMetric.toRiemannianMetric_sumTangentSpace,
          RiemannianMetric.sumTangentSpace_inner_inr,
          ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle,
          RiemannianMetric.inner_riemannianBundle (Sum.inr y), riemannianBundle_g_inner_sum_inr]⟩⟩

end Bundle
