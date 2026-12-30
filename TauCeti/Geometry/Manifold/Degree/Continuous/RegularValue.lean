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
import TauCeti.Geometry.Manifold.Topology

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

This follows from the invariance of the signed count: for a target which need not be connected, the
counts of the fibres of two homotopic maps over regular values joined by a path agree
(`TauCeti.degreeAtRegularValue_eq_of_homotopic_of_joined`). In positive dimension the signed count
is the homological local degree
(`TauCeti.Manifold.Orientation.localDegree_toHomologicalOrientation`), which is invariant under
homotopies and locally constant on the target. In dimension zero the target is discrete, so
homotopies and paths are constant.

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
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {k : ℕ}

/-- **The signed count of preimages is invariant under homotopies and along paths of the target.**
Let `f` and `g` be homotopic continuous maps from a compact manifold `M` to a manifold `N`, both
boundaryless and oriented of dimension `k`, and let `y` and `z` be regular values of `f` and of `g`
which are joined by a path in `N`. Then the signed counts of the fibre of `f` over `y` and of the
fibre of `g` over `z` agree. The target need not be connected. -/
theorem degreeAtRegularValue_eq_of_homotopic_of_joined
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {f g : C(M, N)}
    (hfg : f.Homotopic g) {y z : N} (hyz : Joined y z) (hy : IsRegularValue I J f y)
    (hz : IsRegularValue I J g z) :
    degreeAtRegularValue o o' f y = degreeAtRegularValue o o' g z := by
  have hE : finrank ℝ E = k := by rw [← o.card_eq, Fintype.card_fin]
  have hE' : finrank ℝ E' = k := by rw [← o'.card_eq, Fintype.card_fin]
  obtain ⟨F⟩ := hfg
  rcases k with _ | n
  · -- In dimension zero the target is discrete, so paths and homotopies are constant.
    have := finrank_zero_iff.1 hE'
    have := J.injective.subsingleton
    have := ChartedSpace.discreteTopology H' N
    obtain rfl : y = z := by
      simpa using hyz.somePath.continuous.isConst_of_preconnectedSpace 0 1
    obtain rfl : f = g := ContinuousMap.ext fun x ↦ by
      simpa using (F.evalAt x).continuous.isConst_of_preconnectedSpace 0 1
    rfl
  · -- In positive dimension both sides are local degrees, for the homological orientations.
    -- These are defined on manifolds charted in the model vector spaces.
    let _ : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
    let _ : ChartedSpace E' N := inferInstanceAs (ChartedSpace E' (BoundarylessModel J N))
    have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
    rw [← o.localDegree_toHomologicalOrientation hE hE' o' f.continuous.isProperMap hy,
      ← o.localDegree_toHomologicalOrientation hE hE' o' g.continuous.isProperMap hz,
      HomologicalOrientation.localDegree_eq_of_homotopy _ _ hE hE' F F.continuous.isProperMap]
    simpa using ((HomologicalOrientation.isLocallyConstant_localDegree _ _ hE hE'
      g.continuous.isProperMap).comp_continuous
        hyz.somePath.continuous).continuous.isConst_of_preconnectedSpace 0 1

variable [ConnectedSpace N]

/-- **The mapping degree is the signed count of the preimages of a regular value.** For a
continuous map `f : M → N` from a compact manifold to a connected manifold, both
boundaryless and oriented of dimension `k`, and a regular value `y` of `f`, the mapping degree
`continuousDegree o o' f` is the signed count `degreeAtRegularValue o o' f y` of the fibre over
`y`. The map need not be smooth, or even differentiable, away from the fibre. -/
theorem continuousDegree_eq_degreeAtRegularValue_of_isRegularValue
    (o : Manifold.Orientation I M (Fin k)) (o' : Manifold.Orientation J N (Fin k)) {f : C(M, N)}
    {y : N} (hy : IsRegularValue I J f y) :
    continuousDegree o o' f = degreeAtRegularValue o o' f y := by
  obtain ⟨g, hg, hfg, hdeg⟩ := exists_contMDiff_homotopic_and_continuousDegree_eq_degree o o' f
  have hz : ∃ z, IsRegularValue I J g z :=
    (dense_isRegularValue (o.card_eq.symm.trans o'.card_eq)
      (hg.mdifferentiable (by simp))).nonempty
  have := J.pathConnectedSpace N
  rw [hdeg, degree_eq_degreeAtRegularValue_choose hz]
  exact degreeAtRegularValue_eq_of_homotopic_of_joined o o' hfg.symm
    (PathConnectedSpace.joined _ _) hz.choose_spec hy

end TauCeti
