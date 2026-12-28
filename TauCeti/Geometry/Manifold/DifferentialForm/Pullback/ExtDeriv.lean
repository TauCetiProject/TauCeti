/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# The exterior derivative of a one-form on partial derivatives of a map

Let `f` be a smooth map from a normed space `V` into a manifold `M` and `φ` a smooth one-form on
`M`, with values in a normed space. For two directions `v` and `w` of `V`, the exterior derivative
of `φ` on the partial derivatives `∂_v f` and `∂_w f` is the difference of the crossed derivatives
of the values of `φ`:

`dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))`.

This is the naturality of the exterior derivative under pullback, read on constant vector fields
of `V`, which commute. No chart of `M` is needed. The file `Plane/Pullback.lean` has a pointwise
version for real-valued forms and maps from `ℂ`, with weaker differentiability hypotheses.

## Main results

* `TauCeti.SmoothForm.mextDeriv_apply_mfderiv_pair`: the formula above.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The exterior derivative of a one-form on two partial derivatives of a map.** Let `f` be a
smooth map from a normed space `V` into a manifold and `φ` a smooth one-form. For directions `v`
and `w` of `V`, with partial derivatives `∂_v f` and `∂_w f`,
`dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))`. No chart of the manifold is needed, and there
is no bracket term, since constant vector fields commute. -/
theorem mextDeriv_apply_mfderiv_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → M} (hf : ContMDiff 𝓘(ℝ, V) I ∞ f) (φ : SmoothForm I M F 1) (x v w : V) :
    mextDeriv φ.val (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] =
      fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y w]) x v -
        fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y v]) x w := by
  set η : RoughForm 𝓘(ℝ, V) V F 1 := (mpullback f hf φ).val
  have hη : Differentiable ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] F) η :=
    (isSmoothForm_modelSpace_iff.1 (mpullback f hf φ).isSmoothForm).differentiable (by simp)
  -- The coefficient of the pullback `f^* φ` in the direction `u` is `φ(∂_u f)`.
  have hval (u : V) : (fun y : V ↦ (η : V → V [⋀^Fin 1]→L[ℝ] F) y fun _ ↦ u) =
      fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y u] := funext fun y ↦
    (congrArg (η y) (Matrix.vec_single_eq_const u).symm).trans (mpullback_apply_one f hf φ y u)
  have hflat := (extDeriv_apply_pair_of_differentiableAt (hη x) v w).trans
    (congrArg₂ (· - ·) (congrArg (fun g : V → F ↦ fderiv ℝ g x v) (hval w))
      (congrArg (fun g : V → F ↦ fderiv ℝ g x w) (hval v)))
  exact ((mextDeriv_mpullback_apply_two f hf φ x v w).symm.trans
    (congrArg (· ![v, w]) (mextDeriv_eq_extDeriv η x))).trans hflat

end TauCeti.SmoothForm
