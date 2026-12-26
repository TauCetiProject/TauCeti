/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# The Gauss lemma for a constant nondegenerate metric

Let `B` be a symmetric nondegenerate bilinear form, of any signature, on a finite-dimensional real
vector space `E`, regarded as a constant metric on `E`. Its Levi-Civita connection is the Fréchet
derivative, so its exponential map is `exp_p v = p + v`, and all of `T_p E` is a normal domain at
`p` (`CovariantDerivative.isNormalDomain_univ_of_eq_fderiv`). Hence the normal quadratic function of
`B` at `p` is `x ↦ B (x - p) (x - p)`, and the Gauss lemma computes its differential.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for a Levi-Civita connection of
the constant metric `B`:

* `IsLeviCivitaConnection.normalQuadratic_const`: the normal quadratic function.
* `IsLeviCivitaConnection.mvfderiv_normalQuadratic_const`: the Gauss lemma, read on `E`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {hsymm : B.toBilinForm.IsSymm} {hnd : B.toBilinForm.Nondegenerate}
  {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- The Levi-Civita connection of a constant metric is the Fréchet derivative on differentiable
vector fields. -/
private theorem IsLeviCivitaConnection.eq_fderiv_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x)
    (hV : DifferentiableAt ℝ V x) : cov V x v = fderiv ℝ V x v :=
  h.isMetricCompatible.eq_fderiv_of_forall_apply_eq h.isTorsionFree
    (fun x ↦ const_apply B hsymm hnd x) hV v

/-- The normal quadratic function of the constant metric `B` at `p` is `x ↦ B (x - p) (x - p)`. -/
theorem IsLeviCivitaConnection.normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x : E) :
    (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).normalQuadratic cov p univ x =
      B (x - p) (x - p) := by
  have : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  rw [normalQuadratic_apply, const_apply]
  exact congrArg (fun v : E ↦ B v v) (log_of_eq_fderiv h.eq_fderiv_const p x)

/-- **The Gauss lemma for a constant metric**: the differential of `x ↦ B (x - p) (x - p)` at `x`
is `2 B (x - p)`. -/
theorem IsLeviCivitaConnection.mvfderiv_normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x a : E) :
    mvfderiv 𝓘(ℝ, E)
      ((const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).normalQuadratic cov p univ)
        x a = 2 * B (x - p) a := by
  have : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  have hflat := h.eq_fderiv_const
  have hx : cov.exp p (x - p : E) = x := (exp_of_eq_fderiv hflat p _).trans (add_sub_cancel p x)
  have hgauss := h.mvfderiv_normalQuadratic (isNormalDomain_univ_of_eq_fderiv hflat p)
    (mem_univ (x - p : E)) (isInvertible_mfderivExp_of_eq_fderiv hflat p (x - p))
  rw [hx] at hgauss
  refine (hgauss a).trans (congrArg (2 * ·) ?_)
  exact (const_apply B hsymm hnd x _ a).trans
    (congrArg (fun v : E ↦ B v a) (positionField_of_eq_fderiv hflat p x))

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
