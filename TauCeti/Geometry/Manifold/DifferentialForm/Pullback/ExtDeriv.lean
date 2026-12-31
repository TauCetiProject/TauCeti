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
  set η : RoughForm 𝓘(ℝ, V) V F 1 := mpullback 𝓘(ℝ, V) I f φ
  have hη : DifferentiableAt ℝ (E := V) (F := V [⋀^Fin 1]→L[ℝ] F) η x :=
    (hφ.contDiffAt_mpullback hf one_add_one_eq_two.le).differentiableAt one_ne_zero
  -- The coefficient of the pullback `f^* φ` in the direction `u` is `φ(∂_u f)`.
  have hval (u : V) : (fun y : V ↦ (η : V → V [⋀^Fin 1]→L[ℝ] F) y fun _ ↦ u) =
      fun y ↦ φ (f y) ![mfderiv 𝓘(ℝ, V) I f y u] := funext fun y ↦
    (congrArg (η y) (Matrix.vec_single_eq_const u).symm).trans (mpullback_apply_one f φ y u)
  have hflat := (extDeriv_apply_pair_of_differentiableAt hη v w).trans
    (congrArg₂ (· - ·) (congrArg (fun g : V → F ↦ fderiv ℝ g x v) (hval w))
      (congrArg (fun g : V → F ↦ fderiv ℝ g x w) (hval v)))
  exact (mpullback_apply_pair f (mextDeriv φ) x v w).symm.trans ((congrArg (· ![v, w])
    ((mpullback_mextDeriv_at hf hφ).trans (mextDeriv_eq_extDeriv η x))).trans hflat)

/-- The exterior derivative of a smooth one-form on two partial derivatives of a smooth map from a
normed space: `dφ(∂_v f, ∂_w f) = ∂_v (φ(∂_w f)) - ∂_w (φ(∂_v f))`. -/
theorem _root_.ContMDiff.mextDeriv_apply_mfderiv_pair (hf : ContMDiff 𝓘(ℝ, V) I ∞ f)
    (φ : SmoothForm I M F 1) (x v w : V) :
    mextDeriv φ.val (f x) ![mfderiv 𝓘(ℝ, V) I f x v, mfderiv 𝓘(ℝ, V) I f x w] =
      fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y w]) x v -
        fderiv ℝ (fun y ↦ φ.val (f y) ![mfderiv 𝓘(ℝ, V) I f y v]) x w :=
  ((hf x).of_le (by simp)).mextDeriv_apply_mfderiv_pair ((φ.contMDiff (f x)).of_le (by simp)) v w

end TauCeti
