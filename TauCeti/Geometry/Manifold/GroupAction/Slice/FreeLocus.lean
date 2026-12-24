/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.Geometry.Manifold.Measure.Submersion

/-!
# The free locus of a proper smooth action, and null sets in slices

Let a Lie group `G` act smoothly and properly on a manifold `M`. The free locus of the action is the
set `TauCeti.freeLocus G M` of points with trivial stabilizer. This file proves two facts used to
compare its quotient with the orbifold `M / G` of a locally free action.

* The free locus is open (`ProperSMul.isOpen_freeLocus`). Near a point `x` with trivial stabilizer,
  every orbit contains a point whose stabilizer is contained in that of `x`
  (`ProperSMul.eventually_exists_stabilizer_smul_le`), so it is trivial.
* If `σ : X → M` is a family of slices, whose slice map `(g, x) ↦ g • σ x` is a local diffeomorphism
  `G × X → M`, then a `G`-invariant null set of `M` is null in `X`
  (`TauCeti.IsNullSet.preimage_of_isLocalDiffeomorph_smul`). Its preimage in `G × X` is null, and is
  the product of `G` with its preimage in `X`.

## Main results

* `ProperSMul.isOpen_freeLocus`: the free locus of a proper smooth action is open.
* `TauCeti.IsNullSet.preimage_of_isLocalDiffeomorph_smul`: an invariant null set is null in slices.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter IV,
  § 3 (principal orbits).
* R. S. Palais, *On the existence of slices for actions of non-compact Lie groups*, Ann. of Math.
  (2) 73 (1961), 295–323.
-/

public section

open MulAction Set
open scoped ContDiff Manifold

namespace TauCeti

section NullSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I 1 G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' 1 M] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace K X] [IsManifold J 1 X]

/-- **Invariant null sets are null in slices.** Let `σ : X → M` be a family of slices of an action
of `G` on `M`: its slice map `(g, x) ↦ g • σ x` is a local diffeomorphism `G × X → M`. If `s ⊆ M`
is null and invariant under `G`, then `σ ⁻¹' s` is null in `X`, although the image of `σ` may
itself be null in `M`. -/
theorem IsNullSet.preimage_of_isLocalDiffeomorph_smul {s : Set M} (hs : IsNullSet I' s)
    (hsG : ∀ (g : G) (y : M), g • y ∈ s ↔ y ∈ s) {σ : X → M} {n : ℕ∞ω} (hn : 1 ≤ n)
    (hσ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    IsNullSet J (σ ⁻¹' s) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  -- The preimage of `s` under the slice map is `G × σ ⁻¹' s`.
  refine (isNullSet_preimage_snd_iff (I := I) (M := G)).1 ?_
  convert hσ.isNullSet_preimage hn hs using 1
  ext p
  exact (hsG p.1 (σ p.2)).symm

end NullSet

end TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

include I I' in
/-- **The free locus of a proper action is open.** For a proper smooth action of a Lie group, the
points with trivial stabilizer form an open set. -/
theorem ProperSMul.isOpen_freeLocus :
    IsOpen (TauCeti.freeLocus G M : Set M) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  -- Nearby stabilizers are conjugate to subgroups of the trivial stabilizer of `x`.
  filter_upwards [ProperSMul.eventually_exists_stabilizer_smul_le I I' (G := G) x] with y ⟨g, hg⟩
  exact ((TauCeti.freeLocus G M).smul_mem_iff' g).1 ((TauCeti.mem_freeLocus G M).2
    (le_bot_iff.1 (hg.trans_eq ((TauCeti.mem_freeLocus G M).1 hx))))
