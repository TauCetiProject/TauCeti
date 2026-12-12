/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.BilinearForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Christoffel symbols under a coordinate transition

The second derivative of a metric-preserving coordinate map is the difference
of the source Christoffel term transported by its first derivative and the
target Christoffel term evaluated on the transported vectors.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 5.6.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter
open scoped ContDiff Topology

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a metric pullback identity includes the two terms involving the
second derivative of the coordinate map. -/
theorem fderiv_apply_of_metric_pullback
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C : F → F →L[ℝ] F →L[ℝ] ℝ}
    {f : E → F} {x : E}
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C (f x))
    (hf : ContDiffAt ℝ 2 f x)
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v))
    (a u v : E) :
    fderiv ℝ B x a u v =
      fderiv ℝ C (f x) (fderiv ℝ f x a) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ (fderiv ℝ f) x a u) (fderiv ℝ f x v) +
        C (f x) (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x a v) := by
  have hD := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hf' := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hc := hC.hasFDerivAt.comp x hf'
  have hd := (hc.clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const u x))).clm_apply
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have heq : (fun y ↦ B y u v) =ᶠ[𝓝 x]
      fun y ↦ C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) :=
    hmetric.mono fun y hy ↦ hy u v
  rw [← fderiv_clm_apply_const_apply₂ hB u v a, heq.fderiv_eq]
  have hderiv := congrArg (fun L ↦ L a) hd.fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, Function.comp_apply] at hderiv
  linear_combination hderiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Under a metric-preserving coordinate map with surjective derivative, the Christoffel
symbols transform by the Hessian of that map. -/
theorem fderiv_fderiv_eq_christoffelSecondKind_sub
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C : F → F →L[ℝ] F →L[ℝ] ℝ}
    {f : E → F} {x : E}
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C (f x))
    (hBnd : (B x).toBilinForm.Nondegenerate) (hCnd : (C (f x)).toBilinForm.Nondegenerate)
    (hCsymm : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : ContDiffAt ℝ 2 f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v =
      fderiv ℝ f x (christoffelSecondKind B x u v) -
        christoffelSecondKind C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  apply eq_sub_iff_add_eq.mpr
  symm
  apply (ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective _).mp hCnd
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  rw [← hmetric.self_of_nhds, apply_christoffelSecondKind hBnd,
    christoffelFirstKind_apply]
  simp only [map_add, add_apply]
  rw [apply_christoffelSecondKind hCnd, christoffelFirstKind_apply]
  have hu := fderiv_apply_of_metric_pullback hB hC hf hmetric u v w
  have hv := fderiv_apply_of_metric_pullback hB hC hf hmetric v u w
  have hw := fderiv_apply_of_metric_pullback hB hC hf hmetric w u v
  have hs (a b : E) :
      fderiv ℝ (fderiv ℝ f) x a b = fderiv ℝ (fderiv ℝ f) x b a :=
    (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq a b
  -- The Hessian terms with a w direction cancel against the subtracted derivative.
  -- The two terms with directions u and v agree by symmetry of the Hessian.
  rw [hCsymm (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w)] at hu
  rw [hs v u] at hv
  rw [hs w u, hs w v] at hw
  linear_combination (hu + hv - hw) / 2

end TauCeti.Manifold
