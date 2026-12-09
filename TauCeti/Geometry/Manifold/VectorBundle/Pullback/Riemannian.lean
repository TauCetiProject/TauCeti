/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The pullback of a Riemannian bundle

Let `V → B` be a smooth real vector bundle of finite rank whose fibres carry inner products
depending smoothly on the base point (`IsContMDiffRiemannianBundle`), and let `f : X → B` be a
smooth map from a finite-dimensional Hausdorff manifold. The fibre of the pullback bundle `f*V`
over `x` is the fibre `V (f x)`, with its inner product, and these inner products again depend
smoothly on `x`: `f*V` is a smooth Riemannian bundle
(`Bundle.Pullback.isContMDiffRiemannianBundle`). The bundle is taken along the continuous map
`ContinuousMap.ofClass f` underlying `f`, for which the pullback is a smooth vector bundle
(`ContMDiffVectorBundle.pullbackContinuousMap`).

The metric of `f*V` is tested on smooth sections
(`TauCeti.Manifold.contMDiff_hom_iff`, once for each argument): for smooth sections `s`, `t` of
`f*V`, read as smooth maps into the total space of `V` along `f`, the function `x ↦ ⟪s x, t x⟫`
is smooth by the smoothness of the metric of `V` (`ContMDiff.inner_bundle`).

## Main results

* `Bundle.Pullback.isContMDiffRiemannianBundle`: the pullback of a smooth Riemannian bundle along a
  smooth map is a smooth Riemannian bundle.
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.Pullback

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [T2Space X] [IsManifold IX ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V IB]
  [IsContMDiffRiemannianBundle IB ∞ F V]

/-- **The pullback of a smooth Riemannian bundle along a smooth map is a smooth Riemannian
bundle**: the inner products of the fibres `V (f x)` of `f*V` depend smoothly on `x`. -/
instance isContMDiffRiemannianBundle (f : C^∞⟮IX, X; IB, B⟯) :
    IsContMDiffRiemannianBundle IX ∞ F (ContinuousMap.ofClass f *ᵖ V) := by
  refine ⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun t ht ↦ ?_
  refine Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  -- Read in `V`, the sections `s` and `t` are smooth maps along `f`.
  have hs' := ((contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 hs).2
  have ht' := ((contMDiff_iff (ContinuousMap.ofClass f) f.contMDiff).1 ht).2
  exact ContMDiff.inner_bundle (b := f) hs' ht'

end Bundle.Pullback
