/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Localization
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Riemannian.Isometry.FixedPoints.DeformationRetract

/-!
# The localization theorem for smooth actions, in Borel equivariant cohomology

Let a compact Lie group `K` act smoothly on a compact boundaryless manifold `N`, and let a compact
abelian group `G` act continuously on `N` through `K`: every `g ∈ G` acts as some element
`φ g ∈ K`, and the points fixed by `G` are fixed by `K`. For instance `G = K` is a torus acting
smoothly and `φ` is the identity, or `G → K` is a surjective homomorphism. Then the restriction to
the fixed locus

`H_G^*(N; k) → H_G^*(N^G; k)`

of the equivariant cohomology, formed with the universal bundle `EG → BG`
(`TauCeti.EquivariantCohomology`), becomes an isomorphism after inverting the classes of the nonzero
weights in the even cohomology ring of `BG`
(`TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints_of_contMDiffSMul`). Since
`G` acts trivially on `N^G`, the target is the cohomology ring of `BG × N^G`
(`TauCeti.EquivariantCohomology.equivProdOfTrivial`). The fixed locus may have components of
different dimensions, and the coefficient ring `k` is arbitrary, for instance `ℚ`.

This is the topological localization theorem
(`TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints`), whose hypothesis, an
equivariant deformation retraction of an invariant neighbourhood onto the fixed locus, is supplied
by the normal exponential map of an invariant metric
(`TauCeti.exists_subMulAction_homotopy_fixedPoints_of_compactSpace`).

For a torus acting on the finite Borel constructions over `(CPⁿ)^ι`, the integral statement that a
product of nonzero weights kills the kernel and the cokernel of the restriction is proved in
`TauCeti.Geometry.Manifold.GroupAction.Localization`.

## Main results

* `TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints_of_contMDiffSMul`: the
  localization theorem for a smooth action on a compact boundaryless manifold.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.EquivariantCohomology

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [ChartedSpace HK K] [IsManifold IK ∞ K]
  [MulAction K N] [ContMDiffSMul IK I ∞ K N]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MulAction G N] [ContinuousSMul G N] (k : Type) [CommRing k]

include I IK in
/-- **The localization theorem for smooth actions on compact boundaryless manifolds.** Let a
compact Lie group `K` act smoothly on a compact boundaryless manifold `N`, and let a compact abelian
group `G` act continuously on `N` through `K`: each `g` acts as an element `φ g` of `K`, and the
points fixed by `G` are fixed by `K`, as when `G = K` and `φ` is the identity. Then the restriction
`H_G^*(N; k) → H_G^*(N^G; k)` to the fixed locus becomes bijective after localization at the nonzero
weights. -/
theorem bijective_localizedModule_map_fixedPoints_of_contMDiffSMul (φ : G → K)
    (hφ : ∀ (g : G) (x : N), g • x = φ g • x)
    (hfix : MulAction.fixedPoints G N ⊆ MulAction.fixedPoints K N) :
    Function.Bijective (LocalizedModule.map (nonzeroWeightSubmonoid G k)
      (map k (SubMulAction.fixedPoints G N).subtype continuous_subtypeVal).toLinearMap) := by
  -- A compact manifold is second countable.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨V, hFV, r, hr, hV, hri, D, hD⟩ :=
    exists_subMulAction_homotopy_fixedPoints_of_compactSpace I IK (N := N) φ hφ hfix
  exact bijective_localizedModule_map_fixedPoints k hV hFV r hr hri D hD

end TauCeti.EquivariantCohomology
