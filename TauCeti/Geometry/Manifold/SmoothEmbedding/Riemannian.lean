/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Representative
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Tangential and normal parts along a smooth embedding

Let `f : Q → M` be a smooth embedding and `g` a smooth Riemannian metric on `M`. This file
defines the metric `f.inducedMetric g` induced on `Q`, the **tangential part**
`f.tangentialPart g q : T_(f q) M → T_q Q`, which sends an ambient tangent vector `w` to the
tangent vector of `Q` whose image under `df_q` is the `g`-orthogonal projection of `w` onto the
tangent image, and the **normal part** `w ↦ w - df_q (P w)`. The tangential part is a left inverse
of `df_q` (`TauCeti.SmoothEmbedding.tangentialPart_mfderiv`), the normal part is `g`-orthogonal to
the tangent image (`TauCeti.SmoothEmbedding.inner_normalPart_mfderiv`), and both parts are smooth
on the pulled-back ambient tangent bundle (`TauCeti.SmoothEmbedding.contMDiff_tangentialPart` and
`TauCeti.SmoothEmbedding.contMDiff_normalPart`).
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

/-- The tangential part `P w` of an ambient tangent vector `w` along `f`: the tangent vector of
`Q` whose image under `df_q` is the `g`-orthogonal projection of `w` onto the tangent image. -/
def tangentialPart (q : Q) : TangentSpace J (f q) →L[ℝ] TangentSpace I q :=
  ((f.inducedMetric g).inner q).inverse.comp
    (((ContinuousLinearMap.compL ℝ E V ℝ).flip (mfderiv I J f q)).comp (g.inner (f q)))

theorem tangentialPart_apply (q : Q) (w : TangentSpace J (f q)) :
    f.tangentialPart g q w =
      ((f.inducedMetric g).inner q).inverse ((g.inner (f q) w).comp (mfderiv I J f q)) :=
  -- `comp_apply`, `flip_apply` and `compL_apply` hold by `rfl` but cannot be applied here: the
  -- tangent-space instances do not unify with the model-space instances they expect.
  (rfl)

/-- The induced metric pairs the tangential part of `w` with `u` as `g` pairs `w` with `df_q u`. -/
theorem inducedMetric_inner_tangentialPart_left (q : Q) (w : TangentSpace J (f q))
    (u : TangentSpace I q) :
    (f.inducedMetric g).inner q (f.tangentialPart g q w) u =
      g.inner (f q) w (mfderiv I J f q u) := by
  rw [tangentialPart_apply, (f.isInvertible_inducedMetric_inner g q).self_apply_inverse]
  -- The remaining goal is `comp_apply`, which holds by `rfl` but cannot be rewritten with here: the
  -- tangent-space instances do not unify with the model-space instances it expects.
  rfl

/-- The induced metric pairs `e` with the tangential part of `w` as `g` pairs `df_q e` with `w`. -/
theorem inducedMetric_inner_tangentialPart_right (q : Q) (e : TangentSpace I q)
    (w : TangentSpace J (f q)) :
    (f.inducedMetric g).inner q e (f.tangentialPart g q w) =
      g.inner (f q) (mfderiv I J f q e) w := by
  rw [ContMDiffRiemannianMetric.symm, inducedMetric_inner_tangentialPart_left, g.symm]

/-- The tangential part is a left inverse of the differential of `f`. -/
@[simp]
theorem tangentialPart_mfderiv (q : Q) (u : TangentSpace I q) :
    f.tangentialPart g q (mfderiv I J f q u) = u := by
  rw [tangentialPart_apply]
  -- The `g`-pairings of `df_q u` with the tangent image are the induced pairings of `u`.
  have h : (g.inner (f q) (mfderiv I J f q u)).comp (mfderiv I J f q) =
      (f.inducedMetric g).inner q u :=
    ContinuousLinearMap.ext fun w ↦ (f.inducedMetric_inner_apply g q u w).symm
  rw [h, (f.isInvertible_inducedMetric_inner g q).inverse_apply_self]

/-- The normal part `w - df_q (P w)` of an ambient tangent vector `w` along `f`. -/
def normalPart (q : Q) : TangentSpace J (f q) →L[ℝ] TangentSpace J (f q) :=
  ContinuousLinearMap.id ℝ (TangentSpace J (f q)) - (mfderiv I J f q).comp (f.tangentialPart g q)

theorem normalPart_apply (q : Q) (w : TangentSpace J (f q)) :
    f.normalPart g q w = w - mfderiv I J f q (f.tangentialPart g q w) :=
  (rfl)

/-- The normal part vanishes on the tangent image. -/
@[simp]
theorem normalPart_mfderiv (q : Q) (u : TangentSpace I q) :
    f.normalPart g q (mfderiv I J f q u) = 0 := by
  rw [normalPart_apply, tangentialPart_mfderiv, sub_self]

/-- The tangential part vanishes on normal parts. -/
@[simp]
theorem tangentialPart_normalPart (q : Q) (w : TangentSpace J (f q)) :
    f.tangentialPart g q (f.normalPart g q w) = 0 := by
  rw [normalPart_apply, map_sub, tangentialPart_mfderiv, sub_self]

/-- The normal part is `g`-orthogonal to the tangent image. -/
theorem inner_normalPart_mfderiv (q : Q) (w : TangentSpace J (f q)) (u : TangentSpace I q) :
    g.inner (f q) (f.normalPart g q w) (mfderiv I J f q u) = 0 := by
  rw [← inducedMetric_inner_tangentialPart_left, tangentialPart_normalPart, map_zero, zero_apply]

/-- The tangential part along `f` is smooth on the pulled-back ambient tangent bundle. -/
theorem contMDiff_tangentialPart :
    ContMDiff (I.prod 𝓘(ℝ, V)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : TotalSpace V ((f : Q → M) *ᵖ (TangentSpace J)) ↦
        (⟨p.proj, f.tangentialPart g p.proj p.snd⟩ : TangentBundle I Q)) :=
  have : IsManifold I (∞ + 1) Q := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) M := .of_le (n := ∞) (by simp)
  f.contMDiff_inverse_comp_mfderiv (m := ∞) (by simp) (f.inducedMetric g).contMDiff
    (f.isInvertible_inducedMetric_inner g) g.contMDiff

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
      (f.isInvertible_inducedMetric_inner g) g.contMDiff _ fun _ _ ↦ rfl⟩

end TauCeti.SmoothEmbedding
