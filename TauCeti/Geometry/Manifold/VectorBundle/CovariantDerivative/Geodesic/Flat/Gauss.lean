/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Flat.Exponential

/-!
# The normal quadratic function of the flat connection on a normed space

For the flat connection on a finite-dimensional real normed space `E`, the exponential map is
`exp_p v = p + v`, and all of `T_p E` is a normal domain at `p`
(`CovariantDerivative.isNormalDomain_univ_of_eq_fderiv`). Hence the normal quadratic function at `p`
of a nondegenerate metric `g`, of any signature and any regularity, is
`x ↦ g_p(x - p, x - p)`, and its differential at `x` is `2 g_p(x - p, ·)`. Only the value of `g` at
`p` enters, so `g` need not be compatible with the connection.

If `g` is constant, then its Levi-Civita connection is flat
(`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.eq_fderiv_of_forall_apply_eq`),
and the second formula is the Gauss lemma `dq = 2 g(P, ·)`, for the position vector field
`P x = x - p`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for a connection `cov` with
`cov V x v = fderiv ℝ V x v` whenever `V` is differentiable at `x`:

* `normalQuadratic_eq_apply_sub_of_eq_fderiv`: the normal quadratic function.
* `mvfderiv_normalQuadratic_of_eq_fderiv`: its differential.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open CovariantDerivative Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}
  (hcov : ∀ (V : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
    DifferentiableAt ℝ V x → cov V x v = fderiv ℝ V x v)
  (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E) k)

include hcov

/-- For the flat connection, the normal quadratic function of `g` at `p` is
`x ↦ g_p(x - p, x - p)`. -/
theorem normalQuadratic_eq_apply_sub_of_eq_fderiv (p x : E) :
    g.normalQuadratic cov p univ x = g p (x - p : E) (x - p : E) := by
  rw [normalQuadratic_apply]
  -- All tangent spaces of `E` are `E`.
  exact congrArg (fun v : E ↦ g p v v) (log_eq_sub_of_eq_fderiv hcov p x)

/-- For the flat connection, the differential at `x` of the normal quadratic function of `g` at `p`
is `2 g_p(x - p, ·)`. For a constant metric `g` this is the Gauss lemma. -/
theorem mvfderiv_normalQuadratic_of_eq_fderiv (p x a : E) :
    mvfderiv 𝓘(ℝ, E) (g.normalQuadratic cov p univ) x a = 2 * g p (x - p : E) a := by
  -- All tangent spaces of `E` are `E`, so `g p` is a bilinear form on `E`.
  let B : E →L[ℝ] E →L[ℝ] ℝ := g p
  have hq : g.normalQuadratic cov p univ = fun y : E ↦ B (y - p) (y - p) :=
    funext (g.normalQuadratic_eq_apply_sub_of_eq_fderiv hcov p)
  have hquad : HasFDerivAt (fun y : E ↦ B (y - p) (y - p)) (B.flip (x - p) + B (x - p)) x :=
    (hasFDerivAt_comp_sub p).2 (B.hasFDerivAt_apply_self (x - p))
  have hcomm : B a (x - p) = B (x - p) a := g.apply_comm p _ _
  rw [hq, mvfderiv_eq_fderiv, hquad.fderiv, two_mul]
  -- By definition of `ContinuousLinearMap.flip`, the derivative in the direction `a` is
  -- `B a (x - p) + B (x - p) a`.
  exact congrArg (· + B (x - p) a) hcomm

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
