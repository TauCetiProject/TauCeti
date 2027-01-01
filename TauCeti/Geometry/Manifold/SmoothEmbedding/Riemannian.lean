/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Topology.Algebra.Module.BilinearForm.Pullback
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Representative
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Tangential and normal parts along a smooth embedding

Let `f : Q → M` be a smooth embedding and `g` a smooth Riemannian metric on `M`. This file
defines the metric `f.inducedMetric g` induced on `Q`, the **tangential part**
`P = f.tangentialPart g q : T_(f q) M → T_q Q` and the **normal part** `w ↦ w - df_q (P w)`. They
are `ContinuousLinearMap.rangeCoord` and `ContinuousLinearMap.orthogonalComplementProjection` for
the form `g` and the map `df_q`. If the form induced on `T_q Q` is invertible as a map into the
continuous dual, then `P w` is the tangent vector of `Q` whose image under `df_q` is the
`g`-orthogonal projection of `w` onto the tangent image; otherwise `P` is `0` by definition.

The model space of `Q` has finite dimension in the results of this file, which makes every induced
form invertible. Then the tangential part is a left inverse
of `df_q` (`TauCeti.SmoothEmbedding.tangentialPart_mfderiv`), the normal part is `g`-orthogonal to
the tangent image (`TauCeti.SmoothEmbedding.inner_normalPart_mfderiv`), and both parts are smooth
on the pulled-back ambient tangent bundle (`TauCeti.SmoothEmbedding.contMDiff_tangentialPart` and
`TauCeti.SmoothEmbedding.contMDiff_normalPart`). Restricting `f` to an open subset of `Q` changes
neither part (`TauCeti.SmoothEmbedding.tangentialPart_restrictOpens` and
`TauCeti.SmoothEmbedding.normalPart_restrictOpens`).
-/

public section

noncomputable section

open Bundle Manifold Function
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  (f : SmoothEmbedding I J ∞ Q M)
  (g : ContMDiffRiemannianMetric J ∞ V (fun x : M ↦ TangentSpace J x))

/-- The Riemannian metric induced on `Q` by a metric `g` on `M` along an embedding `f`. -/
abbrev inducedMetric : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q) :=
  g.pullback f (f.contMDiff.of_le (by simp)) fun q ↦ f.isImmersion.mfderiv_injective (by simp) q

theorem inducedMetric_inner_apply (q : Q) (u w : TangentSpace I q) :
    (f.inducedMetric g).inner q u w = g.inner (f q) (mfderiv I J f q u) (mfderiv I J f q w) :=
  ContMDiffRiemannianMetric.pullback_inner _ _ _ _ q u w

theorem isInvertible_inducedMetric_inner (q : Q) : ((f.inducedMetric g).inner q).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos ((f.inducedMetric g).pos q)

/-- The induced metric is the pullback of `g` along the differential, as a continuous form. -/
theorem inducedMetric_inner_eq (q : Q) :
    (f.inducedMetric g).inner q =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f q)).comp
        ((g.inner (f q)).comp (mfderiv I J f q)) :=
  ContMDiffRiemannianMetric.pullback_inner_eq _ _ _ _ q

/-- The pullback of the form `g` along the differential of `f` is invertible as a map into the
continuous dual. This is the hypothesis of the lemmas on `ContinuousLinearMap.rangeCoord` and
`ContinuousLinearMap.orthogonalComplementProjection` for the tangential and the normal part. -/
theorem isInvertible_pullback_inner (q : Q) :
    ((ContinuousLinearMap.precomp ℝ (mfderiv I J f q)).comp
      ((g.inner (f q)).comp (mfderiv I J f q))).IsInvertible :=
  f.inducedMetric_inner_eq g q ▸ f.isInvertible_inducedMetric_inner g q

/-- The tangential part `P w` of an ambient tangent vector `w` along `f`: the tangent vector of
`Q` whose image under `df_q` is the `g`-orthogonal projection of `w` onto the tangent image, if the
form induced on `T_q Q` is invertible as a map into the continuous dual, and `0` otherwise. The form
is invertible if the model space of `Q` has finite dimension. -/
def tangentialPart (q : Q) : TangentSpace J (f q) →L[ℝ] TangentSpace I q :=
  (g.inner (f q)).rangeCoord (mfderiv I J f q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
/-- The tangential part along `f` is `ContinuousLinearMap.rangeCoord` for the form `g` and the
differential of `f`. -/
theorem tangentialPart_def (q : Q) :
    f.tangentialPart g q = (g.inner (f q)).rangeCoord (mfderiv I J f q) :=
  (rfl)

theorem tangentialPart_apply (q : Q) (w : TangentSpace J (f q)) :
    f.tangentialPart g q w =
      ((f.inducedMetric g).inner q).inverse ((g.inner (f q) w).comp (mfderiv I J f q)) := by
  rw [tangentialPart_def, ContinuousLinearMap.rangeCoord_apply, inducedMetric_inner_eq]

/-- The induced metric pairs the tangential part of `w` with `u` as `g` pairs `w` with `df_q u`. -/
theorem inducedMetric_inner_tangentialPart_left (q : Q) (w : TangentSpace J (f q))
    (u : TangentSpace I q) :
    (f.inducedMetric g).inner q (f.tangentialPart g q w) u =
      g.inner (f q) w (mfderiv I J f q u) :=
  (f.inducedMetric_inner_apply g q _ u).trans
    (ContinuousLinearMap.apply_rangeCoord_left (f.isInvertible_pullback_inner g q) w u)

/-- The induced metric pairs `e` with the tangential part of `w` as `g` pairs `df_q e` with `w`. -/
theorem inducedMetric_inner_tangentialPart_right (q : Q) (e : TangentSpace I q)
    (w : TangentSpace J (f q)) :
    (f.inducedMetric g).inner q e (f.tangentialPart g q w) =
      g.inner (f q) (mfderiv I J f q e) w := by
  rw [ContMDiffRiemannianMetric.symm, inducedMetric_inner_tangentialPart_left, g.symm]

/-- The tangential part is a left inverse of the differential of `f`. -/
@[simp]
theorem tangentialPart_mfderiv (q : Q) (u : TangentSpace I q) :
    f.tangentialPart g q (mfderiv I J f q u) = u :=
  ContinuousLinearMap.rangeCoord_apply_self (f.isInvertible_pullback_inner g q) u

/-- The normal part `w - df_q (P w)` of an ambient tangent vector `w` along `f`, with `P w` its
tangential part. It is `w` itself if the form induced on `T_q Q` is not invertible. -/
def normalPart (q : Q) : TangentSpace J (f q) →L[ℝ] TangentSpace J (f q) :=
  (g.inner (f q)).orthogonalComplementProjection (mfderiv I J f q)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
/-- The normal part along `f` is `ContinuousLinearMap.orthogonalComplementProjection` for the form
`g` and the differential of `f`. -/
theorem normalPart_def (q : Q) :
    f.normalPart g q = (g.inner (f q)).orthogonalComplementProjection (mfderiv I J f q) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem normalPart_apply (q : Q) (w : TangentSpace J (f q)) :
    f.normalPart g q w = w - mfderiv I J f q (f.tangentialPart g q w) :=
  ContinuousLinearMap.orthogonalComplementProjection_apply w

/-- The normal part vanishes on the tangent image. -/
@[simp]
theorem normalPart_mfderiv (q : Q) (u : TangentSpace I q) :
    f.normalPart g q (mfderiv I J f q u) = 0 :=
  ContinuousLinearMap.orthogonalComplementProjection_apply_self
    (f.isInvertible_pullback_inner g q) u

/-- The tangential part vanishes on normal parts. -/
@[simp]
theorem tangentialPart_normalPart (q : Q) (w : TangentSpace J (f q)) :
    f.tangentialPart g q (f.normalPart g q w) = 0 := by
  rw [normalPart_apply, map_sub, tangentialPart_mfderiv, sub_self]

/-- The normal part is `g`-orthogonal to the tangent image. -/
theorem inner_normalPart_mfderiv (q : Q) (w : TangentSpace J (f q)) (u : TangentSpace I q) :
    g.inner (f q) (f.normalPart g q w) (mfderiv I J f q u) = 0 :=
  ContinuousLinearMap.apply_orthogonalComplementProjection_left_eq_zero
    (f.isInvertible_pullback_inner g q) w u

/-- The tangential part along `f` is smooth on the pulled-back ambient tangent bundle. -/
theorem contMDiff_tangentialPart :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace V ((f : Q → M) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, f.tangentialPart g p.proj p.snd⟩ : TangentBundle I Q)) :=
  have : IsManifold I (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) M := .of_le (n := ∞) (by simp)
  (f.contMDiff_inverse_comp_mfderiv (m := ∞) (by simp) (f.inducedMetric g).contMDiff
    (f.isInvertible_inducedMetric_inner g) g.contMDiff).congr fun p ↦
      congrArg (TotalSpace.mk p.proj) (f.tangentialPart_apply g p.proj p.snd)

/-- The normal part along `f` is smooth on the pulled-back ambient tangent bundle. -/
theorem contMDiff_normalPart :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, V)) ∞
      (fun p : TotalSpace V ((f : Q → M) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, f.normalPart g p.proj p.snd⟩ :
          TotalSpace V ((f : Q → M) *ᵖ (TangentSpace J)))) :=
  have : IsManifold I (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) M := .of_le (n := ∞) (by simp)
  (Bundle.Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _,
    f.contMDiff_of_eq_sub_mfderiv_inverse (m := ∞) (by simp) (f.inducedMetric g).contMDiff
      (f.isInvertible_inducedMetric_inner g) g.contMDiff (fun q v ↦ f.normalPart g q v) fun q v ↦ by
        rw [normalPart_apply, tangentialPart_apply]⟩

/-! ### Restriction to an open subset of the source -/

section RestrictOpens

variable (U : TopologicalSpace.Opens Q) (q : U)

/-- Restricting `f` to an open subset of its source does not change the induced metric. -/
theorem inducedMetric_restrictOpens_inner_apply (u w : TangentSpace I q) :
    ((f.restrictOpens U).inducedMetric g).inner q u w = (f.inducedMetric g).inner q u w := by
  rw [inducedMetric_inner_apply, mfderiv_restrictOpens_apply, mfderiv_restrictOpens_apply,
    restrictOpens_apply]
  exact (f.inducedMetric_inner_apply g q u w).symm

/-- Restricting `f` to an open subset of its source does not change the tangential part. -/
@[simp]
theorem tangentialPart_restrictOpens (w : TangentSpace J (f.restrictOpens U q)) :
    (f.restrictOpens U).tangentialPart g q w = f.tangentialPart g q w := by
  have h : ((f.restrictOpens U).inducedMetric g).inner q = (f.inducedMetric g).inner q :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦
      f.inducedMetric_restrictOpens_inner_apply g U q u w
  have h' : (g.inner (f.restrictOpens U q) w).comp (mfderiv I J (f.restrictOpens U) q) =
      (g.inner (f q) w).comp (mfderiv I J f q) :=
    f.apply_restrictOpens_mfderiv U q fun y L ↦ (g.inner y w).comp L
  refine ((f.restrictOpens U).tangentialPart_apply g q w).trans ?_
  rw [h, h']
  exact (f.tangentialPart_apply g q w).symm

/-- Restricting `f` to an open subset of its source does not change the normal part. -/
@[simp]
theorem normalPart_restrictOpens (w : TangentSpace J (f.restrictOpens U q)) :
    (f.restrictOpens U).normalPart g q w = f.normalPart g q w := by
  refine ((f.restrictOpens U).normalPart_apply g q w).trans ?_
  rw [tangentialPart_restrictOpens]
  exact (congrArg (w - ·) (f.mfderiv_restrictOpens_apply U q _)).trans
    (f.normalPart_apply g q w).symm

end RestrictOpens

end TauCeti.SmoothEmbedding
