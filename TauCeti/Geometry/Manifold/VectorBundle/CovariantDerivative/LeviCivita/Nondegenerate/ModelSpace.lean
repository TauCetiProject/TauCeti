/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Levi-Civita connection of a constant metric on a normed space

A nondegenerate metric on a normed space whose value at every point is one bilinear form, of any
signature, is flat: a torsion-free connection compatible with it is the Fréchet derivative on
differentiable vector fields. The space may be infinite dimensional and the metric weak. This
applies to the Minkowski metric. For the positive-definite standard metric the statement is
`TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.eq_fderiv_of_forall_apply_eq`: a torsion-free connection compatible with a
  constant metric is the Fréchet derivative on differentiable vector fields.
* `IsMetricCompatible.apply_gradient_eq_fderiv_fderiv_of_forall_apply_eq`: in finite dimensions the
  Hessian of a function for a constant metric is its second Fréchet derivative.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 3: the natural connection of
  semi-Euclidean space.
-/

public section

open Bundle VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) k}
  {cov : CovariantDerivative 𝓘(ℝ, F) F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)}

/-- **Constant metrics are flat.** If the metric `g` on the normed space `F` has the value `B` at
every point, then a torsion-free connection compatible with `g` is the Fréchet derivative on vector
fields differentiable at the point. -/
theorem IsMetricCompatible.eq_fderiv_of_forall_apply_eq (h : g.IsMetricCompatible cov)
    (ht : cov.IsTorsionFree)
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ (y : F) (v w : TangentSpace 𝓘(ℝ, F) y), g y v w = B v w)
    {V : Π y : F, TangentSpace 𝓘(ℝ, F) y} {x : F} (hV : DifferentiableAt ℝ V x)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    cov V x v = fderiv ℝ V x v := by
  -- The constant field with value `a`, as a section of the tangent bundle.
  let C (a : F) : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ a
  have hC (a : F) : MDiffAt (T% (C a)) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hV' : MDiffAt (T% V) x := mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV
  have hsymm (a b : F) : B a b = B b a := by
    have := g.apply_comm x (C a x) (C b x)
    rwa [hB, hB] at this
  -- Read in the model space, `V` is the map `W`, and `d a` is its derivative in the direction `a`.
  let W : F → F := V
  let d (a : F) : F := fderiv ℝ W x a
  have hd (a b : F) : mvfderiv 𝓘(ℝ, F) (fun y ↦ B (W y) a) x b = B (d b) a :=
    (mvfderiv_eq_fderiv_apply _ x b).trans
      (congrArg (· b) ((B.flip a).hasFDerivAt.comp x (f := W) hV.hasFDerivAt).fderiv)
  -- Pair with a constant field `w`, and compute the six terms of the Koszul formula.
  let D : TangentSpace 𝓘(ℝ, F) x := d v
  refine sub_eq_zero.mp ((g.nondegenerate x).1 (cov V x v - D) fun w ↦ ?_)
  have h1 : mvfderiv 𝓘(ℝ, F) (fun y ↦ g y (V y) (C w y)) x (C v x) = B (d v) w := by
    rw [show (fun y ↦ g y (V y) (C w y)) = fun y ↦ B (W y) w from funext fun y ↦ hB y _ _]
    exact hd w v
  have h2 : mvfderiv 𝓘(ℝ, F) (fun y ↦ g y (C w y) (C v y)) x (V x) = 0 := by
    rw [show (fun y ↦ g y (C w y) (C v y)) = fun _ ↦ B w v from funext fun y ↦ hB y _ _,
      mvfderiv_const, zero_apply]
  have h3 : mvfderiv 𝓘(ℝ, F) (fun y ↦ g y (C v y) (V y)) x (C w x) = B (d w) v := by
    rw [show (fun y ↦ g y (C v y) (V y)) = fun y ↦ B (W y) v from
      funext fun y ↦ (hB y _ _).trans (hsymm _ _)]
    exact hd v w
  have h4 : g x (mlieBracket 𝓘(ℝ, F) (C v) V x) (C w x) = B (d v) w :=
    (hB x _ _).trans (congrArg (B · w) (mlieBracket_const_left_model_space (F := F) v V x))
  have h5 : g x (mlieBracket 𝓘(ℝ, F) (C v) (C w) x) (V x) = 0 := by
    rw [show mlieBracket 𝓘(ℝ, F) (C v) (C w) x = 0 from
        mlieBracket_const_model_space (F := F) v w x,
      map_zero, zero_apply]
  have h6 : g x (mlieBracket 𝓘(ℝ, F) V (C w) x) (C v x) = -B (d w) v :=
    (hB x _ _).trans ((congrArg (B · v) (mlieBracket_const_right_model_space (F := F) V w x)).trans
      (B.map_neg₂ (d w) v))
  have hk := h.two_apply_eq_koszul ht (hC v) hV' (hC w)
  rw [koszul_apply, h1, h2, h3, h4, h5, h6] at hk
  have hw : g x (cov V x v) w = B (d v) w := by linarith
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, hw]
  exact sub_eq_zero.mpr (hB x (d v) w).symm

/-- **The Hessian for a constant metric.** If the metric `g` on the finite-dimensional normed space
`F` has the value `B` at every point, then for a torsion-free connection compatible with `g` and a
function `u` which is `C²` at `x`, `g(∇_v (grad u), w) = D²u(x)(v, w)`. -/
theorem IsMetricCompatible.apply_gradient_eq_fderiv_fderiv_of_forall_apply_eq
    [FiniteDimensional ℝ F] (h : g.IsMetricCompatible cov) (ht : cov.IsTorsionFree) (hk : 1 ≤ k)
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ (y : F) (v w : TangentSpace 𝓘(ℝ, F) y), g y v w = B v w)
    {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x) (v w : TangentSpace 𝓘(ℝ, F) x) :
    g x (cov (g.gradient u) x v) w = fderiv ℝ (fderiv ℝ u) x v w := by
  -- The constant field with value `w`, as a section of the tangent bundle.
  let W : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ w
  have hW : cov W x v = 0 := by
    rw [h.eq_fderiv_of_forall_apply_eq ht hB (V := W) (differentiableAt_const w)]
    exact DFunLike.congr_fun (fderiv_const_apply (𝕜 := ℝ) (E := F) w) v
  have hH := h.apply_gradient_eq_mvfderiv_sub hk hu.contMDiffAt (W := W)
    (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const w)) v
  rw [hW, map_zero, sub_zero, mvfderiv_eq_fderiv_apply] at hH
  have hdW : (fun y ↦ mvfderiv 𝓘(ℝ, F) u y (W y)) = fun y ↦ fderiv ℝ u y w :=
    funext fun y ↦ mvfderiv_eq_fderiv_apply u y w
  rw [hdW, (hu.hasFDerivAt_fderiv_apply le_rfl w).fderiv] at hH
  -- `hH` has the arguments in the order `(D²u(x)).flip w v`. The tangent vectors `v` and `w` are
  -- elements of `F` by definition, which blocks rewriting with `flip_apply`.
  exact hH.trans (ContinuousLinearMap.flip_apply (fderiv ℝ (fderiv ℝ u) x) v w)

end TauCeti.Manifold.ContMDiffNondegenerateMetric
