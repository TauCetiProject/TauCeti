/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Comparison

/-!
# Nonsingularity of the exponential map in nonpositive curvature

If sectional curvature is nonpositive along the radial geodesic from `p` to `exp_p v`,
then the differential of `exp_p` at `v` is injective, and `exp_p` has a smooth local inverse at
`v`. These are the case `κ = 0` of the comparison results for sectional curvature at most `κ`
(`TauCeti.Manifold.injective_mfderiv_riemannianExp_of_sectionalCurvature_le` and
`TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le`), whose length
bound `‖v‖ < π / √κ` is imposed only for `κ > 0`.

The pointwise results require curvature bounds only along this one segment and membership
in the natural exponential domain. They need neither completeness nor a dimension bound.
For a manifold with nonpositive sectional curvature, the exponential map is therefore a
local diffeomorphism on its whole natural domain. This is the nonsingularity step in the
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

/-- Nonpositive sectional curvature along a radial segment makes the differential of the
exponential map at its final initial-velocity vector injective. The segment need not minimize. -/
theorem injective_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u w ≤ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) :=
  injective_mfderiv_riemannianExp_of_sectionalCurvature_le (κ := 0) hv
    (fun t ht _ hu ↦ hK t (Ioo_subset_Icc_self ht) _ _ hu) (fun h ↦ (lt_irrefl 0 h).elim)

/-- In nonpositive sectional curvature along a radial segment, the exponential map has a
smooth local inverse at its final initial-velocity vector, without any completeness hypothesis. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_nonpos
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u w ≤ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le (κ := 0) hv
    (fun t ht _ hu ↦ hK t (Ioo_subset_Icc_self ht) _ _ hu) (fun h ↦ (lt_irrefl 0 h).elim)

/-- On a manifold of nonpositive sectional curvature, the exponential map is a smooth local
diffeomorphism on its natural domain. -/
theorem isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (expDomain I M p) :=
  fun v ↦ isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_nonpos v.property
    (fun t _ ↦ hK (riemannianExp I M p (t • v.val)))

end TauCeti.Manifold
