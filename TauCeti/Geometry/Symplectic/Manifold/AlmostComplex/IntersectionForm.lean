/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The intersection form under pseudoholomorphic diffeomorphisms

Let `v : X ≃ X'` be a pseudoholomorphic diffeomorphism of closed almost complex four-manifolds
`(X, J)` and `(X', K)`, each oriented by its almost complex structure. Then `v` preserves the
orientations, hence carries the fundamental class of `X` to that of `X'`, and so preserves
intersection numbers: `v_* x · v_* y = x · y`
(`TauCeti.IsPseudoholomorphic.intersectionForm_map`).

## References

* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics 20, AMS, 1999, Section 1.2 (the intersection form of a four-manifold).
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open AlgebraicTopology Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X X' : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [T2Space X'] [ChartedSpace E X'] [IsManifold I ∞ X']
  {J : SmoothAlmostComplexStructure I X} {K : SmoothAlmostComplexStructure I X'}
  {v : X ≃ₘ⟮I, I⟯ X'}

/-- **Pseudoholomorphic diffeomorphisms preserve intersection numbers**: if `v : X ≃ X'` is a
pseudoholomorphic diffeomorphism of closed almost complex four-manifolds, oriented by their almost
complex structures, then `v_* x · v_* y = x · y`. -/
theorem IsPseudoholomorphic.intersectionForm_map [CompactSpace X] [CompactSpace X']
    (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4) (x y : secondHomology X) :
    HomologicalOrientation.intersectionForm
        (Manifold.Orientation.toHomologicalOrientation hE (K.orientation hE)) hE rfl
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) x)
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) y) =
      HomologicalOrientation.intersectionForm
        (Manifold.Orientation.toHomologicalOrientation hE (J.orientation hE)) hE rfl x y :=
  HomologicalOrientation.intersectionForm_map_of_homeomorph _ hE rfl _ hE v.toHomeomorph
    (v.mapFundamentalClass_toHomologicalOrientation hE hE _ _ fun z ↦
      J.isOrientationPreservingAt_orientation hE hE
        (hv.isPseudoholomorphicAt z).mfderiv_apply_commute
        (v.isInvertible_mfderiv (by simp)).injective) x y

end TauCeti
