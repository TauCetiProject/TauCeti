/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Cubical
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Slice

/-!
# The integral fundamental classes of the spaces of rigid trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and `𝔬 : TauCeti.MorseOrientation f X` orientations
of the unstable manifolds. For critical points `x` and `y` with `ind x = ind y + 1`, record the
broken trajectories on levels `c` dense between `f y` and `f x`. The space `L(x, y)` of broken
trajectories (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is the finite discrete
set of rigid trajectories, none of them broken, and each carries a sign `ε(u) = ±1` for `𝔬`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign`, read on the middle-level slice through
`IsMorseSmale.morseBrokenTrajectorySpaceEquivSlice`). These signs are the orientation of the
zero-dimensional manifold of unbroken trajectories that Barraud, Damian, Humilière and Oancea
use in index difference one (§5.2): the homological orientation whose local orientation at `u`
is `ε(u)` times the class of the point
(`IsMorseSmale.rigidTrajectoryOrientation`, `IsMorseSmale.coe_rigidTrajectoryOrientation_apply`).

Its relative fundamental class is the integral fundamental class of `L(x, y)`, the class that an
integral representing chain system of the trajectory spaces represents in index difference one.
A `0`-chain represents it, in normalized cubical homology, exactly when it is the signed sum of
the rigid trajectories, with coefficient `ε(u)` at every trajectory `u`
(`IsMorseSmale.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff`).
So the `0`-chains in index difference one of a twisting chain system representing these classes
are the signed counts of rigid trajectories, which is the hypothesis under which the
Barraud–Cornea cocycle acts in degree zero as the integral Morse boundary
(`IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap`, in
`TauCeti.Geometry.Manifold.Morse.DG.Classical`). The analogue modulo two, where every sign is
`1`, is `IsMorseSmale.zeroEquiv_chain_apply_eq_one_of_isRepresenting`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `rigidTrajectoryOrientation`: the orientation of the unbroken trajectories in index difference
  one by the signs of the trajectories.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `coe_rigidTrajectoryOrientation_apply`: its local orientation at a trajectory `u` is `ε(u)`
  times the class of `u`.
* `isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff`: a `0`-chain
  represents its relative fundamental class exactly when it gives every rigid trajectory its sign.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2 (the orientations of the
  trajectory spaces, relation (5.11), and Proposition 5.2.6).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} {x y : criticalPoints 𝓘(ℝ, E) f} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X)
  (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ] (hF : finrank ℝ F = 0)

/-- **The orientation of the rigid trajectories by their signs.** For critical points `x` and `y`
with `ind x = ind y + 1`, the unbroken trajectories from `x` to `y`, a space modelled on the
zero-dimensional space `F`, are oriented by giving the trajectory `u` the local orientation
`ε(u)` times the class of `u`, where `ε(u) = ±1` is the sign of `u` for the orientations `𝔬` of
the unstable manifolds. -/
def rigidTrajectoryOrientation :
    HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F 0 :=
  HomologicalOrientation.ofUnits hF fun u ↦ (Int.isUnit_iff.2 <|
    trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y) h hf
      (op := 𝔬.orientation x) (oq := 𝔬.orientation y) (hpq := hxy)
      (hX.morseTrajectorySlice_subset x y
        (h.morseBrokenTrajectorySpaceEquivSlice hf hdense hxy u.val).property)).unit

/-- The local orientation of the rigid trajectory space at a trajectory `u` is the sign of `u`
times the class of `u`. -/
@[simp]
theorem coe_rigidTrajectoryOrientation_apply (u : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) :
    (h.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF u).val =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf hdense hxy u.val) •
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {u} u 1 := by
  rw [rigidTrajectoryOrientation, HomologicalOrientation.coe_ofUnits_apply, IsUnit.unit_spec]

/-- **The fundamental chain of the rigid trajectories is their signed sum.** Under the
Morse–Smale condition, let `x` and `y` be critical points with `ind x = ind y + 1`, so that the
trajectory space `L(x, y)` is the finite discrete set of rigid trajectories, none of them broken.
A `0`-chain of `L(x, y)` represents the fundamental class of `L(x, y)` relative to its boundary
for the orientation by the signs of the trajectories, in normalized cubical homology, exactly when
it gives every trajectory `u` its sign `ε(u)` for the orientations `𝔬` of the unstable manifolds.
This is the integral form of the fundamental chains of the spaces of index difference one in
Barraud, Damian, Humilière and Oancea's representing chain systems. -/
theorem isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff
    (a : NormalizedCubicalChain (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ 0) :
    -- The rigid trajectory space is finite, hence compact.
    haveI := h.finite_morseBrokenTrajectorySpace_of_eq_add_one (c := c) hf hxy
    (TopPair.ofSubset ((range (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ)).IsCubicalRepresentative ℤ a
      ((h.rigidTrajectoryOrientation hf hdense 𝔬 hxy hF).cubicalFundamentalClassRel hF
        (h.isOpenEmbedding_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary_of_le_add_one
          hf hxy.le)
        (by simp only [Subtype.range_coe])
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le)) ↔
    ∀ u : hX.morseBrokenTrajectorySpace c x y, NormalizedCubicalChain.zeroEquiv _ ℤ a u =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf hdense hxy u) := by
  have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one (c := c) hf hxy
  -- No trajectory of index difference one is broken, so the trajectory space is the space of
  -- unbroken trajectories, which is discrete as a manifold modelled on the zero space `F`.
  have hB := h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one (c := c) hf hxy.le
  have : Subsingleton F := finrank_zero_iff.1 hF
  have := ChartedSpace.discreteTopology (H := F)
    (M := ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ)
  have : DiscreteTopology (hX.morseBrokenTrajectorySpace c x y) :=
    ((Homeomorph.setCongr (s := (hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ) (t := univ)
      (by rw [hB, compl_empty])).trans (Homeomorph.Set.univ _)).discreteTopology
  refine (HomologicalOrientation.isCubicalRepresentative_cubicalFundamentalClassRel_ofUnits_iff
    hF _ _ _ _ a).trans
    ⟨fun ha u ↦ ?_, fun ha u ↦ (ha u.val).trans (IsUnit.unit_spec _).symm⟩
  have hu : u ∈ (hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ := by
    rw [hB, compl_empty]
    exact mem_univ u
  exact (ha ⟨u, hu⟩).trans (IsUnit.unit_spec _)

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmale
