/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature of the pullback connection

Let `∇` be a smooth connection on a vector bundle `B` over `M` and `f : N → M` a smooth map. The
pullback connection `f^*∇` on `f *ᵖ B` (`CovariantDerivative.pullback`) differentiates sections
along `f`. Its curvature is the pullback of the curvature of `∇`:

`R^{f^*∇}_y (u, v) = R^∇_{f y} (df_y u, df_y v)`

(`CovariantDerivative.curvatureTensor_pullback`). Evaluated on smooth vector fields `X`, `Y` and on
the pullback `s ∘ f` of a smooth section `s` of `B`, the curvature of `f^*∇` is the commutator
`∇_X ∇_Y (s ∘ f) - ∇_Y ∇_X (s ∘ f) - ∇_[X, Y] (s ∘ f)` of covariant derivatives along `f`, which
is `R^∇(df X, df Y) s` by `CovariantDerivative.alongMap_alongMap_sub_alongMap_alongMap`. Every
fibre vector of `f *ᵖ B` is the value of such a pulled-back section.

In particular the pullback of a flat connection is flat.

## Main results

* `CovariantDerivative.curvatureTensor_pullback`: the curvature tensor of the pullback connection
  is the pulled-back curvature tensor.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §11 (pullbacks of connections and their curvature).
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 and Chapter III, §1.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] [ContMDiffVectorBundle ∞ F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  (cov : CovariantDerivative I F₀ B) [ContMDiffCovariantDerivative cov ∞]

/-- **The curvature of the pullback connection is the pulled-back curvature.** For a smooth map
`f : N → M`, the curvature tensor of the pullback connection `f^*∇` on `f *ᵖ B` at `y` is the
curvature tensor of `∇` at `f y` evaluated on the images of the tangent vectors under `df_y`. -/
theorem curvatureTensor_pullback (f : C^∞⟮J, N; I, M⟯) (y : N) (u v : TangentSpace J y)
    (w : B (f y)) :
    (cov.pullback (J := J) (ContinuousMap.ofClass f)).curvatureTensor y u v w =
      cov.curvatureTensor (f y) (mfderiv J I f y u) (mfderiv J I f y v) w := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq J F ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq J F ∞ v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F₀ ∞ w
  -- The pullback `σ ∘ g` along the continuous map `g` underlying `f` is a smooth section of
  -- `g *ᵖ B` through `σ (f y)`. It is written with `g` rather than `f`, so that its values lie in
  -- the fibres `B (g z)` of the pullback bundle without unfolding the coercion of `g`.
  set g : C(N, M) := ContinuousMap.ofClass f
  have hσg : ContMDiff J (I.prod 𝓘(ℝ, F₀)) ∞ (fun z ↦ TotalSpace.mk' F₀ (g z) (σ (g z))) :=
    hσ.comp f.contMDiff
  have hs : ContMDiff J (J.prod 𝓘(ℝ, F₀)) ∞
      (fun z ↦ TotalSpace.mk' F₀ (E := (g : N → M) *ᵖ B) z (σ (g z))) :=
    (Bundle.Pullback.contMDiff_iff g f.contMDiff).2 ⟨contMDiff_id, hσg⟩
  -- The curvature operator of `g^*∇` is the commutator of covariant derivatives along `g`
  -- (`pullback_apply`). The fibres of `g *ᵖ B` and of `B ∘ g` agree only up to unfolding, which
  -- `simp` and `rw` do not perform, so `pullback_apply` is applied by `congrArg`.
  refine ((curvatureTensor_apply _ y hX hY hs).trans (curvatureOperator_apply _ X Y _ y)).trans ?_
  let s : Π z, ((g : N → M) *ᵖ B) z := fun z ↦ σ (g z)
  have hin (Z : Π z, TangentSpace J z) :
      (fun z ↦ cov.pullback (J := J) g s z (Z z)) = fun z ↦ cov.alongMap J g s z (Z z) :=
    funext fun z ↦ congrArg (fun L ↦ L (Z z)) (pullback_apply cov g s z)
  rw [hin X, hin Y]
  refine (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg (fun L ↦ L (X y)) (pullback_apply cov g _ y))
    (congrArg (fun L ↦ L (Y y)) (pullback_apply cov g _ y)))
    (congrArg (fun L ↦ L (VectorField.mlieBracket J X Y y)) (pullback_apply cov g s y))).trans ?_
  exact cov.alongMap_alongMap_sub_alongMap_alongMap ((hσg y).of_le (by simp))
    ((hX y).mdifferentiableAt (by simp)) ((hY y).mdifferentiableAt (by simp))

end CovariantDerivative
