/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Orientation
public import TauCeti.Topology.VectorBundle.Orientation.OfThomClass
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Orientability and the integral Thom class of the cotangent bundle

Let `M` be a σ-compact Hausdorff smooth manifold modelled on a finite-dimensional real space. Its
cotangent bundle `T*M` is orientable exactly when `M` is
(`TauCeti.CotangentBundle.orientable_iff_nonempty_vectorBundleOrientation`). Indeed `M` carries a
Riemannian metric (`TauCeti.nonempty_contMDiffRiemannianMetric`), whose Riesz isomorphisms
`T*ₓM ≃ TₓM` form an isomorphism of vector bundles, along which orientations transport in both
directions (`TauCeti.CotangentBundle.nonempty_vectorBundleOrientation_iff`).

Over a locally path-connected base a vector bundle is orientable exactly when it has an integral
Thom class (`TauCeti.nonempty_vectorBundleOrientation_iff_exists_isThomClass`). So for `M` of
positive dimension `n + 1`, the cotangent bundle has a class `U ∈ Hⁿ⁺¹(T*M, T*M ∖ 0; ℤ)` restricting
to a generator of the local cohomology of every cotangent space exactly when `M` is orientable
(`TauCeti.CotangentBundle.orientable_iff_exists_isThomClass`). This is the cotangent counterpart of
`TauCeti.orientable_iff_exists_isThomClass` for the tangent bundle.

On a nonorientable manifold, such as an even-dimensional real projective space, no integral Thom
class of `T*M` is available to build the Thom isomorphism of `T*M`, nor the shriek map `π_!` of the
projection of the unit codisc bundle `D*M → M`, with untwisted integral coefficients. With integral
coefficients these are built with coefficients twisted by the orientation local system
(`TauCeti.CotangentBundle.nonempty_singularHomology_codiscPair_iso_twistedHomology`), while with
coefficients in `ℤ/2` every vector bundle has a Thom class
(`TauCeti.exists_isThomClass_of_two_eq_zero`).

## Main results

* `TauCeti.CotangentBundle.orientable_iff_nonempty_vectorBundleOrientation`: a manifold is
  orientable exactly when its cotangent bundle is.
* `TauCeti.CotangentBundle.orientable_iff_exists_isThomClass`: a manifold is orientable exactly
  when its cotangent bundle has an integral Thom class.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 13.3 (existence of Riemannian metrics).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and Theorem 10.4.
-/

public section

open Module
open scoped ContDiff Manifold

universe w

namespace TauCeti.CotangentBundle

variable {E H M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A manifold is orientable exactly when its cotangent bundle is.** A σ-compact Hausdorff smooth
manifold carries a Riemannian metric, whose Riesz isomorphisms `T*ₓM ≃ TₓM` identify the cotangent
bundle with the tangent bundle. -/
theorem orientable_iff_nonempty_vectorBundleOrientation :
    Orientable I M ↔ Nonempty (VectorBundleOrientation (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (Fin (finrank ℝ E))) := by
  -- Any continuous metric gives the Riesz isomorphisms between the two bundles.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := 0) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [_root_.TauCeti.orientable_iff_nonempty_vectorBundleOrientation,
    nonempty_vectorBundleOrientation_iff (Fintype.card_fin _)]

/-- **A manifold is orientable exactly when its cotangent bundle has an integral Thom class.** For
a σ-compact Hausdorff smooth manifold of positive dimension `n + 1`, an orientation exists exactly
when some class of `Hⁿ⁺¹(T*M, T*M ∖ 0; ℤ)` restricts to a generator of the local cohomology of every
cotangent space. -/
theorem orientable_iff_exists_isThomClass {n : ℕ} (hE : finrank ℝ E = n + 1) :
    Orientable I M ↔ ∃ u : (thomPair (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (finrank ℝ (E →L[ℝ] ℝ)),
      IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  rw [orientable_iff_nonempty_vectorBundleOrientation,
    ← nonempty_vectorBundleOrientation_iff_exists_isThomClass
      (ContinuousLinearMap.dual_finrank_eq.trans hE)]
  exact (VectorBundleOrientation.reindex (finCongr hE)).nonempty_congr

end TauCeti.CotangentBundle
