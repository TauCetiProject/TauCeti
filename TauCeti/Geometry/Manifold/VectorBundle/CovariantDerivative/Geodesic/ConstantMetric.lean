/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Exponential
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.ModelSpace

/-!
# The Gauss lemma for a constant nondegenerate metric

Let `B` be a symmetric nondegenerate bilinear form, of any signature, on a finite-dimensional real
vector space `E`, regarded as a constant metric on `E`. Its Levi-Civita connection is the Fréchet
derivative, so its exponential map is `exp_p v = p + v`, and all of `T_p E` is a normal domain at
`p` (`CovariantDerivative.isNormalDomain_univ_of_eq_fderiv`). Hence the normal quadratic function of
`B` at `p` is `x ↦ B (x - p) (x - p)`, and its differential is the one given by the Gauss lemma, `2
B (x - p)`. As the connection does not depend on the regularity `C^k` in which the metric is
considered, `k` is arbitrary here.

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
  {k : ℕ∞ω} {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- The Levi-Civita connection of a constant metric is the Fréchet derivative on differentiable
vector fields. -/
private theorem IsLeviCivitaConnection.eq_fderiv_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) k).IsLeviCivitaConnection cov)
    (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x)
    (hV : DifferentiableAt ℝ V x) : cov V x v = fderiv ℝ V x v :=
  h.isMetricCompatible.eq_fderiv_of_forall_apply_eq h.isTorsionFree
    (fun x ↦ const_apply B hsymm hnd x) hV v

/-- The normal quadratic function of the constant metric `B` at `p` is `x ↦ B (x - p) (x - p)`. -/
theorem IsLeviCivitaConnection.normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) k).IsLeviCivitaConnection cov)
    (p x : E) :
    (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) k).normalQuadratic cov p univ x =
      B (x - p) (x - p) := by
  rw [normalQuadratic_apply, const_apply]
  -- All tangent spaces of `E` are `E`.
  exact congrArg (fun v : E ↦ B v v) (log_of_eq_fderiv h.eq_fderiv_const p x)

/-- **The Gauss lemma for a constant metric**: the differential of `x ↦ B (x - p) (x - p)` at `x`
is `2 B (x - p)`. -/
theorem IsLeviCivitaConnection.mvfderiv_normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) k).IsLeviCivitaConnection cov)
    (p x a : E) :
    mvfderiv 𝓘(ℝ, E)
      ((const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) k).normalQuadratic cov p univ)
        x a = 2 * B (x - p) a := by
  have hquad : HasFDerivAt (fun y : E ↦ B (y - p) (y - p)) (B.flip (x - p) + B (x - p)) x :=
    (hasFDerivAt_comp_sub p).2 (B.hasFDerivAt_apply_self (x - p))
  have hcomm : B a (x - p) = B (x - p) a := (hsymm.eq (x - p) a).symm
  rw [funext (h.normalQuadratic_const p), mvfderiv_eq_fderiv, hquad.fderiv, two_mul]
  -- All tangent spaces of `E` are `E`, so by definition of `ContinuousLinearMap.flip` the
  -- derivative in the direction `a` is `B a (x - p) + B (x - p) a`.
  exact congrArg (· + B (x - p) a) hcomm

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
