/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
import TauCeti.Analysis.Calculus.Bilinear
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

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Under a metric-preserving coordinate map with surjective derivative, the Christoffel
symbols transform by the Hessian of that map. -/
theorem _root_.DifferentiableAt.fderiv_fderiv_eq_christoffelSecondKind_sub
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {C : F → F →L[ℝ] F →L[ℝ] ℝ}
    {f : E → F} {x : E}
    (hC : DifferentiableAt ℝ C (f x)) (hBnd : (B x).toBilinForm.Nondegenerate)
    (hCsymm : ∀ u v, C (f x) u v = C (f x) v u)
    (hf : ContDiffAt ℝ 2 f x) (hsurj : Function.Surjective (fderiv ℝ f x))
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ u v,
      B y u v = C (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v =
      fderiv ℝ f x (christoffelSecondKind B x u v) -
        christoffelSecondKind C (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have hCnd : (C (f x)).toBilinForm.Nondegenerate := by
    apply (ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective _).2
    intro a b hab
    obtain ⟨u, rfl⟩ := hsurj a
    obtain ⟨v, rfl⟩ := hsurj b
    have huv : B x u = B x v := by
      ext w
      rw [hmetric.self_of_nhds, hmetric.self_of_nhds, hab]
    rw [(ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective _).1 hBnd huv]
  apply eq_sub_iff_add_eq.mpr
  symm
  apply (ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective _).mp hCnd
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  rw [← hmetric.self_of_nhds, apply_christoffelSecondKind hBnd,
    christoffelFirstKind_apply]
  simp only [map_add, add_apply]
  rw [apply_christoffelSecondKind hCnd, christoffelFirstKind_apply]
  have hf' := hf.differentiableAt (by norm_num)
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := hC.fderiv_apply_of_bilinear_pullback hf' hD hmetric
  have hu := h u v w
  have hv := h v u w
  have hw := h w u v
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
