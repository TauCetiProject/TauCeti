/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Comparison

/-!
# Nonsingularity of the exponential map in nonpositive curvature

If sectional curvature is nonpositive along the radial geodesic from `p` to `exp_p v`, then `exp_p`
has a smooth local inverse at `v`. This is the case `κ = 0` of the comparison result for sectional
curvature at most `κ`
(`TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le`), which is used
directly: its curvature bound is required only along the radial segment, at the times strictly
between `0` and `1`, and its length bound `‖v‖ < π / √κ` is imposed only for `κ > 0`. Likewise the
differential of `exp_p` at `v` is injective by the case `κ = 0` of
`TauCeti.Manifold.injective_mfderiv_riemannianExp_of_sectionalCurvature_le`.

The result here is the global consequence: for a manifold with nonpositive sectional curvature,
the exponential map is a local diffeomorphism on its whole natural domain
(`TauCeti.Manifold.isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos`), with neither
completeness nor a dimension bound. This is the nonsingularity step in the
Cartan–Hadamard theorem; no global injectivity or covering conclusion is asserted here.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 10 and 12.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {v : TangentSpace I p}

/-- On a manifold of nonpositive sectional curvature, the exponential map is a smooth local
diffeomorphism on its natural domain. -/
theorem isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (expDomain I M p) :=
  fun v ↦ isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le (κ := 0) v.property
    (fun t _ _ hu ↦ hK (riemannianExp I M p (t • v.val)) _ _ hu) fun h ↦ (lt_irrefl 0 h).elim

end TauCeti.Manifold
