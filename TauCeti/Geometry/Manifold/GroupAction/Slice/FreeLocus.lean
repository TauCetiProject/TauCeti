/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.FiniteIsotropy
public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Measure.Submersion

/-!
# The free locus of a proper smooth action, and null sets in slices

Let a Lie group `G` act smoothly and properly on a manifold `M`. The free locus of the action is the
set `TauCeti.freeLocus G M` of points with trivial stabilizer. This file proves two facts used to
compare its quotient with the orbifold `M / G` of a locally free action.

* The free locus is open (`ProperSMul.isOpen_freeLocus`). At a point `x` with trivial stabilizer, a
  slice through `x` meets each orbit at most once and freely, and its translates sweep out a
  neighbourhood of `x`.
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
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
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
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : T2Space M := t2Space_of_properSMul_of_t1Group (G := G)
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  replace hx := (TauCeti.mem_freeLocus G M).1 hx
  obtain ⟨V, ρ, σ, U, -, -, hU, h0, hσ0, -, -, hloc, -, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot (I := I) (I' := I')
      (TauCeti.Lie.isotropy_eq_bot_of_stabilizer_eq_bot (I := I) (I' := I') (x := x) hx)
  -- The slice map sweeps out a neighbourhood of `x`, consisting of points with trivial stabilizer.
  have himage : (fun p : G × V ↦ p.1 • σ p.2) '' (univ ×ˢ U) ∈ nhds x := by
    have h1 : ((1 : G), (0 : V)) ∈ (univ ×ˢ U : Set (G × V)) := ⟨mem_univ _, h0⟩
    have := (hloc.isLocalHomeomorphOn.map_nhds_eq h1).symm ▸
      Filter.image_mem_map ((isOpen_univ.prod hU).mem_nhds h1)
    simpa only [hσ0, one_smul] using this
  filter_upwards [himage]
  rintro _ ⟨⟨g, v⟩, ⟨-, hv⟩, rfl⟩
  have hv1 : stabilizer G (σ v) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun k hk ↦ ?_
    obtain ⟨hkx, -⟩ := (hiff k v hv v hv).1 hk
    rwa [hx, Subgroup.mem_bot] at hkx
  exact (TauCeti.freeLocus G M).smul_mem g ((TauCeti.mem_freeLocus G M).2 hv1)
