/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# Local indices of pseudoholomorphic maps between manifolds of equal dimension

An almost complex manifold carries its complex orientation
(`TauCeti.SmoothAlmostComplexStructure.orientation`), and hence a homological orientation. A map
between almost complex manifolds of the same dimension whose differential at a point is an
isomorphism intertwining the two structures preserves these orientations, so its local index at the
point is `1`. This file records this statement and the compatibility of the complex orientation
with restriction to open subsets; with
`TauCeti.Manifold.Orientation.comap_subtypeVal_toHomologicalOrientation`, the homological complex
orientation therefore restricts to the homological complex orientation of each open subset.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.localIndex_toHomologicalOrientation_orientation_eq_one`:
  the local index of a pseudoholomorphic map at an immersed point is `1`.
* `TauCeti.SmoothAlmostComplexStructure.restrict_orientation`: the complex orientation restricts
  to open subsets.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford University
  Press, 2017, Section 4.1.
-/

public section

noncomputable section

open Module Set TopologicalSpace Topology
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E E' M M' : Type} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [ChartedSpace E M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [T2Space M']
  [ChartedSpace H' M'] [ChartedSpace E' M'] [IsManifold I' ∞ M']
  {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' M'} {n : ℕ}

/-- **The local index of a pseudoholomorphic map at an immersed point is one.** Let `f : M → M'` be
a continuous map between almost complex manifolds of the same dimension whose differential at `x` is
injective and intertwines the almost complex structures. For the complex orientations, the local
index of `f` at `x` is `1`. -/
theorem localIndex_toHomologicalOrientation_orientation_eq_one (hE : finrank ℝ E = n + 1)
    (hE' : finrank ℝ E' = n + 1) (f : C(M, M')) {x : M}
    (hf : ∀ v, mfderiv I I' f x (J x v) = J' (f x) (mfderiv I I' f x v))
    (hinj : Function.Injective (mfderiv I I' f x)) :
    ((J.orientation hE).toHomologicalOrientation hE).localIndex
      ((J'.orientation hE').toHomologicalOrientation hE') f x = 1 :=
  Manifold.Orientation.localIndex_toHomologicalOrientation_of_isOrientationPreservingAt hE hE' _ _
    f (J.isOrientationPreservingAt_orientation hE hE' hf hinj)

omit [I.Boundaryless] [T2Space M] [ChartedSpace E M] in
/-- The complex orientation of an almost complex manifold restricts to the complex orientation of
each open subset. -/
@[simp]
theorem restrict_orientation {k : ℕ} (hk : finrank ℝ E = k) (U : Opens M) :
    (J.orientation hk).restrict U = (J.restrictOpen U).orientation hk :=
  (Manifold.Orientation.eq_restrict_iff.2 fun x ↦
    (J.restrictOpen U).isOrientationPreservingAt_orientation hk hk
      (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val U) x).mfderiv_apply_commute
      (Manifold.mfderiv_subtype_val_injective x)).symm

end SmoothAlmostComplexStructure

end TauCeti
