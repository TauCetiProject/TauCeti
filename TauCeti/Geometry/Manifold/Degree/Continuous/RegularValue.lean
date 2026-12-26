/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous
import Mathlib.Topology.Separation.Connected
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless

/-!
# The mapping degree of a continuous map at a regular value

Let `f : M → N` be a continuous map between boundaryless oriented manifolds of the same dimension,
with `M` compact and `N` connected, and let `y` be a regular value of `f`: at every
point of the fibre over `y`, the map `f` is differentiable with surjective derivative. Then the
mapping degree `TauCeti.continuousDegree o o' f`, defined through a smooth map homotopic to `f`, is
the signed count `TauCeti.degreeAtRegularValue o o' f y` of the fibre over `y`
(`TauCeti.continuousDegree_eq_degreeAtRegularValue_of_isRegularValue`). No smoothness of `f` away
from the fibre is needed; for smooth maps this is
`TauCeti.continuousDegree_eq_degreeAtRegularValue`.

In positive dimension both sides are the homological degree of `f`: it is invariant under
homotopies, and it is the signed count of the fibre over every regular value
(`TauCeti.Manifold.Orientation.degree_toHomologicalOrientation`). In dimension zero every map is
smooth, and the connected target is a point.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 2.30 (the
  homological degree as a sum of local degrees).
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' M N : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [ConnectedSpace N]
  {k : ℕ}

/-- **The mapping degree is the signed count of the preimages of a regular value.** For a
continuous map `f : M → N` from a compact manifold to a connected manifold, both
boundaryless and oriented of dimension `k`, and a regular value `y` of `f`, the mapping degree
`continuousDegree o o' f` is the signed count `degreeAtRegularValue o o' f y` of the fibre over
`y`. The map need not be smooth, or even differentiable, away from the fibre. -/
theorem continuousDegree_eq_degreeAtRegularValue_of_isRegularValue
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {f : C(M, N)}
    {y : N} (hy : IsRegularValue I J f y) :
    continuousDegree o o' f = degreeAtRegularValue o o' f y := by
  have hE : finrank ℝ E = k := by rw [← o.card_eq, Fintype.card_fin]
  have hE' : finrank ℝ E' = k := by rw [← o'.card_eq, Fintype.card_fin]
  rcases k with _ | n
  · -- In dimension zero the source is discrete, so `f` is smooth, and the target is a point.
    have := finrank_zero_iff.1 hE
    have := I.injective.subsingleton
    have := ChartedSpace.discreteTopology H M
    have := finrank_zero_iff.1 hE'
    have := J.injective.subsingleton
    have := ChartedSpace.discreteTopology H' N
    have := PreconnectedSpace.trivial_of_discrete (X := N)
    exact continuousDegree_eq_degreeAtRegularValue o o' contMDiff_of_discreteTopology hy
  · -- In positive dimension both sides are the homological degree of `f`.
    obtain ⟨g, hg, ⟨F⟩, hdeg⟩ := exists_contMDiff_homotopic_and_continuousDegree_eq_degree o o' f
    -- The homological degree is defined on manifolds charted in the model vector spaces.
    let _ : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
    let _ : ChartedSpace E' N := inferInstanceAs (ChartedSpace E' (BoundarylessModel J N))
    have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    have hz : ∃ z, IsRegularValue I J g z :=
      (dense_isRegularValue (hE.trans hE'.symm) (hg.mdifferentiable (by simp))).nonempty
    rw [hdeg, degree_eq_degreeAtRegularValue_choose hz,
      ← o.degree_toHomologicalOrientation hE hE' o' g.continuous.isProperMap hz.choose_spec,
      ← o.degree_toHomologicalOrientation hE hE' o' f.continuous.isProperMap hy]
    exact (HomologicalOrientation.degree_eq_of_homotopy _ _ hE hE' F F.continuous.isProperMap).symm

end TauCeti
