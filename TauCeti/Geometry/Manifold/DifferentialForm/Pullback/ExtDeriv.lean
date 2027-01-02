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

Let `f` be a map from a normed space `V` into a manifold `M` which is `C²` at `x`, and `φ` a
one-form on `M`, with values in a normed space, which is `C¹` at `f x`. For two directions `v` and
`w` of `V`, the exterior derivative of `φ` on the partial derivatives `∂_v f` and `∂_w f` at `x` is
the difference of the crossed derivatives of the values of `φ`:

`dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))`.

This is the naturality of the exterior derivative under pullback, read on constant vector fields
of `V`, which commute. No chart of `M` is needed.

For a map `u` of the plane `V = ℂ`, with `s + i t` the coordinate, and the directions `1` and `i`,
the functions `A = φ(∂ₜu)` and `B = φ(∂ₛu)` are the coefficients of the pullback
`u^*φ = B ds + A dt`, and the formula is that of its curl, `dφ(∂ₛu, ∂ₜu) = ∂ₛA - ∂ₜB`. This is how
the Laplacian of a function along a map of the plane, whose first derivatives are expressed through
`φ`, is computed in terms of `dφ`, as for the radial coordinate along Floer cylinders in a Liouville
completion.

## Main results

* `ContMDiffAt.mextDeriv_apply_mfderiv_pair`: the formula above, at a point.
* `ContMDiff.mextDeriv_apply_mfderiv_pair`: the formula for a smooth map and a smooth form.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → M}

/-- **The exterior derivative of a one-form on two partial derivatives of a map.** Let `f` be a map
from a normed space `V` into a manifold which is `C²` at `x`, and `φ` a one-form which is `C¹` at
`f x`. For directions `v` and `w` of `V`, with partial derivatives `∂_v f` and `∂_w f`,
`dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))` at `x`. No chart of the manifold is needed, and
there is no bracket term, since constant vector fields commute. -/
theorem _root_.ContMDiffAt.mextDeriv_apply_mfderiv_pair {φ : RoughForm I M F 1} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, V) I 2 f x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) (f x)) (v w : V) :
    mextDeriv φ (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] =
      fderiv ℝ (fun y ↦ φ (f y) ![mfderiv 𝓘(ℝ, V) I f y w]) x v -
        fderiv ℝ (fun y ↦ φ (f y) ![mfderiv 𝓘(ℝ, V) I f y v]) x w := by
  -- The fibre of the pullback `f^* φ` at `y` consists of alternating maps on
  -- `TangentSpace 𝓘(ℝ, V) y`, which is by definition `V`. So `f^* φ` is also a function `η` from
  -- `V` to the fixed normed space `V [⋀^Fin 1]→L[ℝ] F`, and only in this form does the calculus on
  -- `V` apply to it.
  let η : V → V [⋀^Fin 1]→L[ℝ] F := mpullback 𝓘(ℝ, V) I f φ
  have hη : DifferentiableAt ℝ η x :=
    (hφ.contDiffAt_mpullback hf one_add_one_eq_two.le).differentiableAt one_ne_zero
  -- The coefficient of the pullback in the direction `u` is `φ(∂_u f)`.
  have hval (u y : V) : η y (fun _ ↦ u) = φ (f y) ![mfderiv 𝓘(ℝ, V) I f y u] := by
    rw [← Matrix.vec_single_eq_const]
    exact mpullback_apply_one f φ y u
  -- Evaluate the pullback of `dφ` on the pair, and use naturality of the exterior derivative.
  have h₁ : mextDeriv φ (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] =
      mextDeriv (mpullback 𝓘(ℝ, V) I f φ) x ![v, w] := by
    rw [← mpullback_mextDeriv_at hf hφ]
    exact (mpullback_apply_pair f (mextDeriv φ) x v w).symm
  -- On `V` the exterior derivative of `f^* φ` is that of `η`. The two sides are alternating maps on
  -- `TangentSpace 𝓘(ℝ, V) x` and on `V`, so they are compared after evaluation.
  have h₂ : mextDeriv (mpullback 𝓘(ℝ, V) I f φ) x ![v, w] = extDeriv η x ![v, w] :=
    congrArg (· ![v, w]) (mextDeriv_eq_extDeriv (mpullback 𝓘(ℝ, V) I f φ) x)
  -- The formula on `V`, with the coefficients of `η`.
  have h₃ : extDeriv η x ![v, w] =
      fderiv ℝ (fun y ↦ φ (f y) ![mfderiv 𝓘(ℝ, V) I f y w]) x v -
        fderiv ℝ (fun y ↦ φ (f y) ![mfderiv 𝓘(ℝ, V) I f y v]) x w := by
    simp only [extDeriv_apply_pair_of_differentiableAt hη, hval]
  exact h₁.trans (h₂.trans h₃)

/-- The exterior derivative of a smooth one-form on two partial derivatives of a smooth map from a
normed space: `dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))`. -/
theorem _root_.ContMDiff.mextDeriv_apply_mfderiv_pair (hf : ContMDiff 𝓘(ℝ, V) I ∞ f)
    (φ : SmoothForm I M F 1) (x v w : V) :
    mextDeriv φ.val (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] =
      fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y w]) x v -
        fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y v]) x w :=
  ((hf x).of_le (by simp)).mextDeriv_apply_mfderiv_pair ((φ.contMDiff (f x)).of_le (by simp)) v w

end TauCeti
