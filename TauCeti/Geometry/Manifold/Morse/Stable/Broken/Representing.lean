/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.OrientedChainSystem
public import TauCeti.Data.Set.Image
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.RigidOrientation
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Coefficients
import TauCeti.Data.Set.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner

/-!
# Representing chain systems of the Morse trajectory spaces

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record the broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `x`
and `y`, the space `L(x, y)` of broken trajectories
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is compact, and its boundary
`∂L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is made of the
trajectories that break.

This file assembles the facts about these spaces into the hypotheses of the existence theorems for
representing chain systems of fundamental classes
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`, and with integral
coefficients `TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`): in every
index difference given the charts and the collar of the boundary, and with no further hypothesis in
the range where the boundary is understood, index differences at most two. Writing `ind` for the
Morse index:

* the interior `L(x, y) ∖ ∂L(x, y)`, the unbroken trajectories, is a topological manifold of
  dimension `ind x - ind y - 1` in every index difference
  (`IsMorseSmale.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Basic`): it is a copy of the space of
  unparametrized trajectories;
* the boundary is empty when `ind x ≤ ind y + 1`
  (`IsMorseSmale.morseBrokenTrajectorySpaceBoundary_eq_empty`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace`), since then every broken
  trajectory is unbroken, and it is discrete when `ind x ≤ ind y + 2`
  (`IsMorseSmale.discreteTopology_morseBrokenTrajectorySpaceBoundary`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic`): then every broken
  trajectory breaks once, at a critical point `z` with `ind x = ind z + 1 = ind y + 2`, and the
  face of `z` is an open copy of the product of two discrete spaces of rigid trajectories. Both
  are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

The remaining hypotheses of the existence theorem concern the boundary `∂L(x, y)` in index
difference at least two, where some trajectory breaks: it must be a manifold of dimension
`ind x - ind y - 2`, and it must be collared in `L(x, y)`. Everything else holds in every index
difference: the boundary is closed, the faces of pairs of unbroken trajectories
`L(x, z) × L(z, y)` are open embeddings into it whose images are dense in it, and the interior of
each face misses every other face. So, with coefficients in a commutative ring `k` whose only unit
is `1`, such as `ZMod 2`, if every boundary `∂L(x, y)` with `ind y + 1 < ind x` is a collared
manifold of dimension `ind x - ind y - 2`, then the trajectory spaces carry fundamental classes
relative to their boundaries, which generate the local homology at every unbroken trajectory, and
some twisting chain system on the trajectory spaces represents them
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_isCollared`), in every
index difference.

Both hypotheses hold in index difference two: the boundary is discrete, and it is collared
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`).
This gives the main theorem
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_subsingleton_units`): if no
two critical points have Morse indices differing by more than two, as for every Morse function on
a surface, then representing chain systems of the fundamental classes exist. This is the
chain-level input of the Barraud–Cornea cocycle
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`). The existence theorem works in a single
universe, that of the coefficients and of the model spaces `ℝⁿ` of the trajectory spaces, so the
main theorem takes `M`, the index type of the levels and `k` in `Type`. In higher index differences
the boundary has corners. In index difference three its charts come from the collars of the
index-two spaces (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner`), but its collar, and its charts beyond
index difference three, need the gluing of trajectories broken several times, which is not treated
here; they are the hypotheses of `exists_isRepresenting_of_isCollared`.

The representing chain systems are **unique up to homotopy** in every index difference once the
boundaries are collared (Proposition 5.2.8 of Barraud, Damian, Humilière and Oancea, given the
collars), and so with no hypothesis in index differences at most two. With a collared boundary the
fundamental class relative to the boundary is the only class generating the local homology at
every unbroken trajectory (`IsMorseSmale.existsUnique_isFundamentalClassRel_of_isCollared`, and
`IsMorseSmale.existsUnique_isFundamentalClassRel` in index differences one and two), so any two
twisting chain systems representing the fundamental classes represent the same classes, and are
therefore joined by a homotopy and give isomorphic DG Morse complexes
(`IsMorseSmale.nonempty_homotopy_of_isCollared` and
`IsMorseSmale.nonempty_dgMorseComplex_iso_of_isCollared`, in
`TauCeti.Geometry.Manifold.Morse.DG.Representing`). In particular a trajectory space with no broken
trajectory has a unique fundamental class
(`IsMorseSmale.existsUnique_isFundamentalClassRel_of_eq_empty`), the mod `2` fundamental class of a
closed manifold when `k = ZMod 2`.

**With integral coefficients** the trajectory spaces must be oriented, and the orientations must
satisfy relation (5.11) of Barraud, Damian, Humilière and Oancea on every face
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`). The faces satisfy
every other hypothesis of that theorem in every index difference, as with coefficients in `k`. So,
if every boundary `∂L(x, y)` with `ind y + 1 < ind x` is a collared manifold of dimension
`ind x - ind y - 2`, and the unbroken trajectories carry orientations satisfying relation (5.11),
then over every commutative ring some twisting chain system represents the fundamental classes
of the trajectory spaces relative to their boundaries given by the orientations
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_boundaryOrientation`), in
every index difference. In index differences at most two such orientations are built from
orientations of the unstable manifolds, and the boundaries are understood, so the theorem applies
with no hypothesis on the boundaries. Given orientations `𝔬` of the unstable manifolds, the rigid
trajectories of index difference one are oriented by their signs
(`IsMorseSmale.rigidTrajectoryOrientation`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.RigidOrientation`). In index difference two the
unbroken trajectories carry an orientation whose boundary orientation at a broken trajectory
`u · v` is its sign `ε(u) ε(v)` times the class of the point
(`IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Orientation`). The cross product of the
classes of two points is the class of the pair
(`TauCeti.localHomologyCross_localHomologyPointClass_tmul`), so along the face `u · v` the
product orientation of the rigid orientations is also `ε(u) ε(v)` times the class of the point.
Reversing the orientation in index difference two therefore gives the sign `(-1) ^ (ind x - ind z)
= -1` of relation (5.11). Hence, when no two critical points have Morse indices differing by more
than two, some twisting chain system with integral coefficients represents fundamental classes of
the trajectory spaces relative to their boundaries, and its `0`-chains are the signed counts of the
rigid trajectories (`IsMorseSmale.exists_isRepresenting_of_morseOrientation` over `ℤ`), the
hypothesis under which the Barraud–Cornea cocycle acts in degree zero as the integral Morse boundary
(`IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap`, in
`TauCeti.Geometry.Manifold.Morse.DG.Classical`). Changing its coefficients along `ℤ →+* R`
(`TauCeti.TwistingChainSystem.mapRingHom`) gives, over every commutative ring `R`, a twisting chain
system whose `0`-chains are the same signed counts
(`IsMorseSmale.exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign`). It represents the
images of the integral fundamental classes, which are fundamental classes over `R`
(`TauCeti.IsFundamentalClassRel.cubicalHomologyMapRingHom`), so representing chain systems of
fundamental classes exist over every commutative ring
(`IsMorseSmale.exists_isRepresenting_of_morseOrientation`).

In index difference one the trajectory space is the finite discrete set of rigid trajectories
(`IsMorseSmale.discreteTopology_morseBrokenTrajectorySpace`), and a `0`-chain whose class generates
the local homology at a trajectory has a unit coefficient there
(`TopPair.span_singularHomologyMap_eq_top_iff_isUnit_zeroEquiv_apply`). So a chain representing
the fundamental class gives every rigid trajectory a unit coefficient
(`IsMorseSmale.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`), the coefficient `1` when `1` is
the only unit (`IsMorseSmale.zeroEquiv_chain_apply_eq_one_of_isRepresenting`): the `0`-chains of a
representing chain system are the mod-two counts of the rigid trajectories, as the classical
comparison of the Barraud–Cornea cocycle with the Morse boundary asks.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isRepresenting_of_isCollared`: in every index difference, if the boundaries are collared
  manifolds of one dimension less than the trajectory spaces, fundamental classes relative to the
  boundaries exist and are represented by a twisting chain system.
* `exists_isRepresenting_of_subsingleton_units`: in index differences at most two, fundamental
  classes relative to the boundaries exist and are represented by a twisting chain system.
* `existsUnique_isFundamentalClassRel_of_isCollared`: in every index difference, a trajectory space
  with collared boundary has a unique fundamental class relative to the boundary.
* `existsUnique_isFundamentalClassRel`: in index differences one and two, the fundamental class
  relative to the boundary is unique.
* `existsUnique_isFundamentalClassRel_of_eq_empty`: in every index difference, a trajectory space
  with empty boundary has a unique fundamental class.
* `isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: in index difference one, a chain representing
  a fundamental class gives every rigid trajectory a unit coefficient.
* `zeroEquiv_chain_apply_eq_one_of_isRepresenting`: with coefficients in a ring whose only unit is
  `1`, a chain system representing the fundamental classes gives every rigid trajectory the
  coefficient `1`.
* `exists_isRepresenting_of_boundaryOrientation`: in every index difference, if the boundaries are
  collared manifolds of one dimension less than the trajectory spaces and the unbroken trajectories
  carry orientations satisfying relation (5.11), then over every commutative ring the fundamental
  classes relative to the boundaries given by the orientations are represented by a twisting chain
  system.
* `exists_isRepresenting_mapRingHom_of_boundaryOrientation`: a twisting chain system with integral
  coefficients representing these classes represents their images over every commutative ring
  after change of coefficients.
* `exists_isRepresenting_of_morseOrientation`: in index differences at most two and over every
  commutative ring, fundamental classes relative to the boundaries are represented by a twisting
  chain system whose `0`-chains are the signed counts of the rigid trajectories.
* `exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign`: in index differences at most
  two, over every commutative ring some twisting chain system has the signed counts of the rigid
  trajectories as its `0`-chains.
* `exists_isRepresenting_rigidTrajectoryOrientation`: in index differences at most one, an integral
  twisting chain system whose `0`-chains are the signed counts of the rigid trajectories represents
  the fundamental classes of the orientations of the rigid trajectories by their signs.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8 and the
  orientation relation (5.11).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
include h hf hc

omit hc in
/-- The boundary, written as the complement of the unbroken trajectories, is a manifold modelled on
`ℝᵈ` as soon as the boundary is one whenever some trajectory breaks; in index difference at most
one it is empty. -/
private theorem nonempty_chartedSpace_compl_range {x y : criticalPoints 𝓘(ℝ, E) f} {d : ℕ}
    (hchart : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
        (hX.morseBrokenTrajectorySpaceBoundary c x y))) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d))
      ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) := by
  rw [compl_range_subtypeVal_compl]
  by_cases hxy : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x
  · exact hchart hxy
  · have : IsEmpty (hX.morseBrokenTrajectorySpaceBoundary c x y) := by
      rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf (by omega)]
      infer_instance
    exact ⟨ChartedSpace.empty _ _⟩

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include hdense

/-- The faces of pairs of unbroken trajectories are dense in the boundary, written as the
complement of the unbroken trajectories, in every index difference: this is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.dense_morseBrokenTrajectorySpaceFaceInterior`, in the
form of the existence theorems for representing chain systems. -/
private theorem dense_setOf_mem_range_morseBrokenTrajectorySpaceComp
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    Dense {a : ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ | ∃ z : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      (a : hX.morseBrokenTrajectorySpace c x y) ∈ range fun r :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
        hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2)} := by
  have hb := compl_range_subtypeVal_compl
    (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (s := hX.morseBrokenTrajectorySpaceBoundary c x y)
  let e := Homeomorph.setCongr hb
  refine ((h.dense_morseBrokenTrajectorySpaceFaceInterior hc hf hdense x y).preimage
    e.isOpenMap).mono fun a ha ↦ ?_
  obtain ⟨z, a₁, b₁, ha₁, hb₁, hab⟩ := (hX.mem_morseBrokenTrajectorySpaceFaceInterior hc).1 ha
  -- The break `z` lies strictly between the ends in Morse index.
  have hxz := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a₁.property
  have hzy := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b₁.property
  -- `e` does not change the underlying trajectory.
  have he : ((e a : hX.morseBrokenTrajectorySpace c x y) : _) = a :=
    congrArg Subtype.val (Set.equivOfEq_apply hb a)
  exact ⟨z, by exact_mod_cast hzy, by exact_mod_cast hxz, (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), hab.trans he⟩

/-- On pairs of unbroken trajectories, the composition map is an open embedding into the boundary,
written as the complement of the unbroken trajectories. -/
private theorem isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp [Countable ι]
    (x z y : criticalPoints 𝓘(ℝ, E) f)
    (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ) :
    IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
      (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA (r.1.val, r.2.val) := by
  convert (Homeomorph.setCongr
    compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
      (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y)
        using 1
  funext r
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

omit h hf hdense in
open MonoidalCategory in
/-- The composition map carries the boundary of a product of two trajectory spaces off the pairs of
unbroken trajectories. -/
private theorem mapsTo_codRestrict_morseBrokenTrajectorySpaceComp
    (x z y : criticalPoints 𝓘(ℝ, E) f)
    (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ → hX.morseBrokenTrajectorySpace c x z))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c x z)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ → hX.morseBrokenTrajectorySpace c z y))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c z y)))).fst))
        ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ → hX.morseBrokenTrajectorySpace c x z))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c x z)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ → hX.morseBrokenTrajectorySpace c z y))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c z y)))))
      (Subtype.val ⁻¹' range fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
        hX.morseBrokenTrajectorySpaceComp hc x z y (r.1.val, r.2.val))ᶜ := by
  rintro p hp ⟨r, hr⟩
  -- A point of the boundary of the product is not a pair of unbroken trajectories.
  obtain rfl : p = (r.1.val, r.2.val) :=
    (hX.isEmbedding_morseBrokenTrajectorySpaceComp hc x z y).injective
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
  rcases hp with hp | hp
  · exact (TopPair.range_ofSubset_map (B := ((range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ → hX.morseBrokenTrajectorySpace c x z))ᶜ :
        Set (TopCat.of (hX.morseBrokenTrajectorySpace c x z)))) ▸ hp) (mem_range_self r.1)
  · exact (TopPair.range_ofSubset_map (B := ((range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ → hX.morseBrokenTrajectorySpace c z y))ᶜ :
        Set (TopCat.of (hX.morseBrokenTrajectorySpace c z y)))) ▸ hp) (mem_range_self r.2)

end Boundary

end IsMorseSmale

namespace IsMorseSmale

/-! ### Representing chain systems -/

section Representing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hc hdense

/-- **Fundamental classes relative to a collared boundary**, relative to any subset `A` equal to the
boundary written as the complement of the unbroken trajectories: the form of the boundary in
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`, and the boundary
itself. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq (k : Type) [CommRing k]
    [Subsingleton kˣ] {x y : criticalPoints 𝓘(ℝ, E) f}
    {A : Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A)
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hcol : IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
      hX.morseBrokenTrajectorySpace c x y)) :
    ∃! μ : ((TopPair.ofSubset A).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      IsFundamentalClassRel μ := by
  subst hA
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc x y
  obtain ⟨C⟩ := h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
    (x := x) (y := y) (d := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
      manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat) fun _ ↦ by omega
  exact TauCeti.existsUnique_isFundamentalClassRel k finrank_euclideanSpace_fin
    (IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (compl_compl _).symm
    (by rwa [compl_range_subtypeVal_compl])

/-- **Fundamental classes relative to a collared boundary**, with the boundary written as the
complement of the unbroken trajectories and a junk value when `ind x ≤ ind y`. The collar is asked
for only when some trajectory breaks: in index difference one the boundary is empty. -/
private theorem exists_isFundamentalClassRel_compl_range (k : Type) [CommRing k]
    [Subsingleton kˣ] (x y : criticalPoints 𝓘(ℝ, E) f)
    (hcol : manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
        hX.morseBrokenTrajectorySpace c x y)) :
    ∃ μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel μ := by
  by_cases hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x
  · obtain ⟨μ, hμ, -⟩ :=
      h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k rfl hyx
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf hcol)
    exact ⟨μ, fun _ ↦ hμ⟩
  · exact ⟨0, fun h ↦ absurd h hyx⟩

/-- The existence of representing chain systems, for any family of subsets `A` equal to the
boundaries written as the complements of the ranges of the inclusions of the unbroken trajectories,
the form in which `TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`
produces them. -/
private theorem exists_isRepresenting_compl_range [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    (hchart : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        Nonempty (ChartedSpace (EuclideanSpace ℝ
          (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f y - 2)))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)))
    (hcol : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
          hX.morseBrokenTrajectorySpace c x y))
    {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ := by
  obtain rfl := funext₂ hA
  -- The inclusion of the unbroken trajectories, whose range is the complement of the boundary.
  let j (x y : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y) := Subtype.val
  have hjB (x y : criticalPoints 𝓘(ℝ, E) f) := compl_range_subtypeVal_compl
    (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (s := hX.morseBrokenTrajectorySpaceBoundary c x y)
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f) :=
    (h.nonempty_chartedSpace_compl_range hf (hchart x y)).some
  -- The fundamental classes relative to the boundary.
  choose μ hμ using fun x y ↦ h.exists_isFundamentalClassRel_compl_range hf hc hdense k x y
    (hcol x y)
  exact ⟨μ, hμ, TwistingChainSystem.exists_isRepresenting_of_subsingleton_units
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc) (j := j)
    (F := fun x y ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
    (E := fun x y ↦ EuclideanSpace ℝ
      (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f y - 2)))
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ by rw [finrank_euclideanSpace_fin]; omega)
    (fun x y hxy ↦ (hjB x y).symm ▸ hcol x y (by omega))
    (fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y (Nat.cast_lt.1 hyx)))
    (fun x w z y a b d ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y a b d)
    (fun x z y _ _ p ↦ (hjB x y).symm ▸
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y p)
    (fun x z y _ _ ↦
      h.isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp hf hc hdense x z y _)
    (fun x y _ ↦ h.dense_setOf_mem_range_morseBrokenTrajectorySpaceComp hf hc hdense x y)
    (fun x z z' y _ _ hz ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz)
    (fun x z y _ _ ↦ mapsTo_codRestrict_morseBrokenTrajectorySpaceComp hc x z y _)⟩

/-- **Representing chain systems of the Morse trajectory spaces with collared boundaries**, in
every index difference (Barraud–Damian–Humilière–Oancea, Proposition 5.2.6, given the structure of
the boundaries). Let `X` satisfy the Morse–Smale condition, record the broken trajectories on
countably many levels that avoid the critical values and are dense between them, and let `k` be a
commutative ring whose only unit is `1`, such as `ZMod 2`. Suppose that whenever
`ind y + 1 < ind x`, the boundary `∂L(x, y)` of the trajectory space is a topological manifold of
dimension `ind x - ind y - 2` and is collared in `L(x, y)`. Then every trajectory space `L(x, y)`
with `ind y < ind x` has a class `μ x y` of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` whose
image in the local homology `H(L(x, y), L(x, y) ∖ {r}; k)` at every unbroken trajectory `r`
generates it, the fundamental class relative to the boundary with coefficients in `k`, and some
twisting chain system on the trajectory spaces represents these classes. -/
theorem exists_isRepresenting_of_isCollared [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    (hchart : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        Nonempty (ChartedSpace (EuclideanSpace ℝ
          (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f y - 2)))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)))
    (hcol : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
          hX.morseBrokenTrajectorySpace c x y)) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  h.exists_isRepresenting_compl_range hf hc hdense k hchart hcol
    fun _ _ ↦ compl_range_subtypeVal_compl

/-- **Representing chain systems of the Morse trajectory spaces in index difference at most
two.** Let `X` satisfy the Morse–Smale condition, record the broken trajectories on countably many
levels that avoid the critical values and are dense between them, and suppose that no two
critical points have Morse indices differing by more than two, as for every Morse function on a
surface. Let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`. Then every
trajectory space `L(x, y)` with `ind y < ind x` has a class `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` whose image in the local homology
`H(L(x, y), L(x, y) ∖ {r}; k)` at every unbroken trajectory `r` generates it, the fundamental
class relative to the boundary with coefficients in `k` (the mod `2` class when `k = ZMod 2`), and
some twisting chain system on the trajectory spaces represents these classes. This is
`exists_isRepresenting_of_isCollared`: in index difference two the boundary is discrete and
collared. -/
theorem exists_isRepresenting_of_subsingleton_units [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) k,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ :=
  h.exists_isRepresenting_of_isCollared hf hc hdense k
    (fun x y _ ↦ h.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary hf hc hdense
      (by have := hind x y; omega) fun _ ↦ by have := hind x y; omega)
    fun x y _ ↦ h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_two hf hc (hdense x y)
      (hind x y)

/-- **Fundamental classes relative to a collared boundary**, in every index difference. If the
boundary `∂L(x, y)` of a trajectory space with `ind y < ind x` is collared, then with coefficients
in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, exactly one class of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` generates the local homology
`H(L(x, y), L(x, y) ∖ {r}; k)` at every unbroken trajectory `r`. -/
theorem existsUnique_isFundamentalClassRel_of_isCollared (k : Type) [CommRing k]
    [Subsingleton kˣ] {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hcol : IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
      hX.morseBrokenTrajectorySpace c x y)) :
    ∃! μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      IsFundamentalClassRel μ :=
  h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k
    compl_range_subtypeVal_compl hyx hcol

/-- **Fundamental classes relative to the boundary in index differences one and two.** With
coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, exactly one class
of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` generates the local homology
`H(L(x, y), L(x, y) ∖ {r}; k)` at every unbroken trajectory `r`. Some twisting chain system
represents these classes by `exists_isRepresenting_of_subsingleton_units`. -/
theorem existsUnique_isFundamentalClassRel (k : Type) [CommRing k] [Subsingleton kˣ]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    ∃! μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      IsFundamentalClassRel μ :=
  h.existsUnique_isFundamentalClassRel_of_isCollared hf hc hdense k hyx
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_two hf hc (hdense x y) hxy)

/-- **The fundamental class of a trajectory space without broken trajectories.** If the trajectory
space `L(x, y)`, with `ind y < ind x`, has empty boundary, then with coefficients in a commutative
ring `k` whose only unit is `1`, such as `ZMod 2`, exactly one class of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` generates the local homology
`H(L(x, y), L(x, y) ∖ {r}; k)` at every trajectory `r`: the mod `2` fundamental class of the
closed manifold `L(x, y)`, in every index difference. -/
theorem existsUnique_isFundamentalClassRel_of_eq_empty (k : Type) [CommRing k] [Subsingleton kˣ]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hb : hX.morseBrokenTrajectorySpaceBoundary c x y = ∅) :
    ∃! μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      IsFundamentalClassRel μ := by
  -- The boundary is empty, so it is collared.
  have : IsEmpty ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) := by
    rw [hb]
    infer_instance
  exact h.existsUnique_isFundamentalClassRel_of_isCollared hf hc hdense k hyx
    (isCollared_of_isEmpty _)

end Representing

/-! ### Rigid trajectories -/

section Rigid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include h hf hc hdense

/-- **A fundamental class gives every rigid trajectory a unit coefficient.** For critical points
`x` and `y` with `ind x ≤ ind y + 1`, the trajectory space `L(x, y)` is discrete with empty
boundary: for `ind x = ind y + 1` it is the finite set of rigid trajectories. If a chain `a`
represents a fundamental class of `L(x, y)` relative to its boundary with coefficients in `k`, its
`0`-dimensional part gives every trajectory a unit coefficient. -/
theorem isUnit_zeroEquiv_apply_of_isFundamentalClassRel (k : Type) [CommRing k]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : IsFundamentalClassRel μ)
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) k}
    (ha : IsRepresentingChain a μ) (w : hX.morseBrokenTrajectorySpace c x y) :
    IsUnit (NormalizedCubicalChain.zeroEquiv _ k (a 0) w) := by
  -- The trajectory space is discrete with empty boundary.
  have := h.discreteTopology_morseBrokenTrajectorySpace hf hc hdense hxy
  have hw : w ∉ hX.morseBrokenTrajectorySpaceBoundary c x y := by
    rw [h.morseBrokenTrajectorySpaceBoundary_eq_empty_of_le_add_one hf hxy]
    exact notMem_empty w
  -- The class has degree `(ind x - ind y - 1).toNat = 0`.
  generalize hn : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
    manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = n at μ ha hμ
  obtain rfl : n = 0 := by omega
  exact ha.isFundamentalClassRel_iff.1 hμ w hw

/-- **Representing chain systems count rigid trajectories with coefficient `1`.** With
coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, a twisting chain
system on the trajectory spaces representing their fundamental classes relative to the boundary
gives every trajectory between critical points of consecutive index the coefficient `1`: its
`0`-chains are the mod-two counts of the rigid trajectories. Such systems exist when the indices
differ by at most two (`IsMorseSmale.exists_isRepresenting_of_subsingleton_units`). -/
theorem zeroEquiv_chain_apply_eq_one_of_isRepresenting [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y))
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : S.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) μ)
    (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (w : hX.morseBrokenTrajectorySpace c x y) :
    NormalizedCubicalChain.zeroEquiv _ k (S.chain x y 0) w = 1 :=
  isUnit_iff_eq_one.1 <| h.isUnit_zeroEquiv_apply_of_isFundamentalClassRel hf hc hdense k hxy.le
    (hμ x y (by omega))
    ((TwistingChainSystem.isRepresenting_iff _ _).1 hS x y (by omega)) w

end Rigid

/-! ### Integral representing chain systems -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X)
include h hf hc hdense

/-- **The face relation (5.11) in index difference two.** Let `ind x = ind z + 1 = ind y + 2`, and
let `o` orient the unbroken trajectories from `x` to `y` so that its boundary orientation at each
broken trajectory `u · v` is the sign `ε(u) ε(v)` of `u · v` times the class of the point. Along
the face of `z`, the product of the orientations of the rigid trajectories by their signs is then
`(-1) ^ (ind x - ind z)` times the boundary orientation of `-o`. The orientations are given in
degrees `a`, `b` and `d` equal to `0`, `0` and `1`, and identified with the rigid orientations and
`-o` up to these equalities, the form of the face condition of
`exists_isRepresenting_of_boundaryOrientation_compl_range`. -/
private theorem face_eq_negOnePow_smul_boundary_aux {x z y : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F₁ F₂ F₃ F : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F₁ ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ]
    [ChartedSpace F₂ ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ]
    [ChartedSpace F₃ ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    [ChartedSpace F ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y))ᶜ)]
    (hF₁ : finrank ℝ F₁ = 0) (hF₂ : finrank ℝ F₂ = 0) (hF₃ : finrank ℝ F₃ = 1)
    [CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    (hj : IsOpenEmbedding (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y))
    (o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F₃ 1)
    (ho : ∀ (q : criticalPoints 𝓘(ℝ, E) f)
        (hxq : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
        (hqy : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
        (u : hX.morseBrokenTrajectorySpace c x q) (v : hX.morseBrokenTrajectorySpace c q y)
        (w : ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          hX.morseBrokenTrajectorySpace c x y))ᶜ)),
        (w : hX.morseBrokenTrajectorySpace c x y) =
          hX.morseBrokenTrajectorySpaceComp hc x q y (u, v) →
        (o.boundary (F := F) hF₃ hj (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x y) (by omega))
            rfl w).val =
          hX.brokenTrajectorySign 𝔬 x y
              (q, (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x q) hxq u : M),
                (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q y) hqy v : M)) •
            (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) w).hom
              (ULift.up 1))
    {a b d : ℕ} (ha : a = 0) (hb : b = 0) (hd : d = 1)
    (o₁ : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ F₁ a)
    (o₂ : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ F₂ b)
    (o₃ : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F₃ d)
    (e₁ : HEq o₁ (h.rigidTrajectoryOrientation hf (hdense x z) 𝔬 hxz hF₁))
    (e₂ : HEq o₂ (h.rigidTrajectoryOrientation hf (hdense z y) 𝔬 hzy hF₂))
    (e₃ : HEq o₃ (-o)) (hF₃' : finrank ℝ F₃ = d) (hab : a + b + 1 = d)
    (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ)
    (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
      (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA (r.1.val, r.2.val))
    (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (a + b)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o₁ r.1).val ⊗ₜ (o₂ r.2).val))) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow •
        (o₃.boundary hF₃' hj (by rw [Subtype.range_coe, Subtype.range_coe])
          (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x y) (by omega))
          (m := a + b) hab (F := F)
          ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA
            (r.1.val, r.2.val))).val := by
  subst ha hb hd
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := eq_of_heq e₃
  -- The product of the signed point classes is the signed class of the pair, carried to the
  -- class of the broken trajectory.
  rw [coe_rigidTrajectoryOrientation_apply, coe_rigidTrajectoryOrientation_apply,
    localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_zsmul_localHomologyPointClass]
  -- The boundary orientation of `-o` is minus the signed class, and `ind x - ind z = 1`.
  rw [HomologicalOrientation.boundary_neg, HomologicalOrientation.neg_apply,
    LocalOrientation.coe_neg,
    ho z hxz hzy r.1.val r.2.val _ (ContinuousMap.coe_codRestrict_apply _ _ _ _),
    brokenTrajectorySign_of_morseIndex_eq_add_one hxz hzy,
    show ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z) = 1 by omega]
  -- The sign algebra: `(-1) • -(ε • c) = ε • c`.
  simp only [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
    neg_neg]
  -- The weight of the point class: `ULift.up 1 = 1`.
  rw [← ULift.one_down (α := ℤ), ULift.up_down]

omit [Countable ι] hc in
/-- **A chain representing the fundamental class of the rigid trajectories is their signed count.**
For `ind x = ind y + 1`, a chain representing the cubical relative fundamental class of an
orientation identified with the orientation of the rigid trajectories by their signs, given in a
degree `d` equal to `0`, gives every trajectory `w` its sign `ε(w)`. -/
private theorem zeroEquiv_eq_trajectorySign_aux {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ] (hF : finrank ℝ F = 0)
    [CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    (hj : IsOpenEmbedding (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y))
    (hjr : range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y) =
        (range (Subtype.val : ↥(range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ →
        hX.morseBrokenTrajectorySpace c x y))
    {d : ℕ} (hd : d = 0) (hFd : finrank ℝ F = d)
    (o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F d)
    (e : HEq o (h.rigidTrajectoryOrientation hf (hdense x y) 𝔬 hxy hF))
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ}
    (ha : IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol))
    (w : hX.morseBrokenTrajectorySpace c x y) :
    NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) w =
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  subst hd
  obtain rfl := eq_of_heq e
  -- Present the boundary by its own inclusion, as the rigid trajectories do.
  rw [← (h.rigidTrajectoryOrientation hf (hdense x y) 𝔬 hxy hF).cubicalFundamentalClassRel_congr
    hFd hj hjr hcol (by simp only [Subtype.range_coe])
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le),
    isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  rw [DirectSum.lof_apply]
  exact (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf
    (hdense x y) 𝔬 hxy hF a).1 ha w

omit [Countable ι] hc in
/-- **A chain whose `0`-chain is the signed count of the rigid trajectories represents their
fundamental class.** For `ind x = ind y + 1`, a chain of the trajectory space `L(x, y)` of
cohomological degree `0` giving every trajectory `w` its sign `ε(w)` for `𝔬` represents the cubical
relative fundamental class of an orientation identified with the orientation of the rigid
trajectories by their signs, given in a degree `d` equal to `0`: the converse of
`zeroEquiv_eq_trajectorySign_aux`. -/
private theorem isRepresentingChain_of_zeroEquiv_eq_trajectorySign
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ] (hF : finrank ℝ F = 0)
    [CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    (hj : IsOpenEmbedding (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y))
    (hjr : range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      hX.morseBrokenTrajectorySpace c x y) =
        (range (Subtype.val : ↥(range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ)
    (hcol : IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ →
        hX.morseBrokenTrajectorySpace c x y))
    {d : ℕ} (hd : d = 0) (hFd : finrank ℝ F = d)
    (o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F d)
    (e : HEq o (h.rigidTrajectoryOrientation hf (hdense x y) 𝔬 hxy hF))
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ}
    (ha₀ : a ∈ cubicalChainGrading _ ℤ
      ((manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f x + 1))
    (ha : ∀ w : hX.morseBrokenTrajectorySpace c x y,
      NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) :
    IsRepresentingChain a (o.cubicalFundamentalClassRel hFd hj hjr hcol) := by
  subst hd
  obtain rfl := eq_of_heq e
  obtain ⟨a, rfl⟩ := exists_cubicalChainLof_eq ha₀ 0 (by push_cast; omega)
  -- Present the boundary by its own inclusion, as the rigid trajectories do.
  rw [← (h.rigidTrajectoryOrientation hf (hdense x y) 𝔬 hxy hF).cubicalFundamentalClassRel_congr
    hFd hj hjr hcol (by simp only [Subtype.range_coe])
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le)]
  refine (isRepresentingChain_iff _ _).2 ⟨a, rfl,
    (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf
      (hdense x y) 𝔬 hxy hF a).2 fun w ↦ ?_⟩
  have hw := ha w
  rwa [DirectSum.lof_apply] at hw

omit [Countable ι] hc in
/-- In index differences one and two, an orientation of the unbroken trajectories in degree
`ind x - ind y - 1`: the orientation of the rigid trajectories by their signs in index difference
one, and `-O` for a given orientation `O` in index difference two, up to the equality of degrees. -/
private theorem exists_heq_rigidTrajectoryOrientation_aux {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    (hF : finrank ℝ F =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    (O : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2 →
      HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F 1) :
    ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ F
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ h₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1,
        HEq o (h.rigidTrajectoryOrientation (F := F) hf (hdense x y) 𝔬 h₁
          (by rw [hF]; omega))) ∧
      (∀ h₂ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2,
        HEq o (-O h₂)) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2) with h₁ | h₂
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = 0 := by omega
    exact ⟨cast (congrArg _ e.symm) (h.rigidTrajectoryOrientation (F := F) hf (hdense x y) 𝔬 h₁
      (by rw [hF]; omega)), fun _ ↦ cast_heq _ _, fun h₂ ↦ by omega⟩
  · have e : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = 1 := by omega
    exact ⟨cast (congrArg _ e.symm) (-O h₂), fun h₁ ↦ by omega, fun _ ↦ cast_heq _ _⟩

section BoundaryOrientation

variable {F G : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
  [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
  [∀ x y, FiniteDimensional ℝ (F x y)]
  [∀ x y : criticalPoints 𝓘(ℝ, E) f,
    ChartedSpace (F x y) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
  (hF : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
    finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  [∀ x y, NormedAddCommGroup (G x y)] [∀ x y, NormedSpace ℝ (G x y)]
  [∀ x y, FiniteDimensional ℝ (G x y)]
  [∀ x y : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (G x y) ↥(range (Subtype.val :
    ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ]
  (hG : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
    finrank ℝ (G x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 2).toNat)
  (hcol : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f y + 1 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
        hX.morseBrokenTrajectorySpace c x y))
  (o : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
    HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)

include hG in
/-- **Integral representing chain systems for oriented trajectory spaces**, with the boundary
written as the complement of the unbroken trajectories. Given orientations `o` of the unbroken
trajectories whose faces satisfy relation (5.11), with collared boundaries that are manifolds of
dimension `ind x - ind y - 2`, some twisting chain system with integral coefficients represents the
relative fundamental classes of the orientations, read in normalized cubical homology. -/
theorem exists_isRepresenting_of_boundaryOrientation_compl_range
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hor : haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
      ∀ (x z y : criticalPoints 𝓘(ℝ, E) f)
        (hyz : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z)
        (hzx : (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
          (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
            ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
          (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
              ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow •
          ((o x y (hyz.trans hzx)).boundary (F := G x y) (hF x y (hyz.trans hzx))
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
              ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
            (by omega)
            ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA
              (r.1.val, r.2.val))).val) :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
    ∃ S : TwistingChainSystem
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) ℤ,
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) S
        (fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) <
            manifoldMorseIndex 𝓘(ℝ, E) f x then
          (o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
            ((compl_range_subtypeVal_compl (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
              (s := hX.morseBrokenTrajectorySpaceBoundary c x y)).symm ▸
              h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))
        else 0) := by
  -- This is `TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`: the faces of the
  -- trajectory spaces satisfy its hypotheses in every index difference, and the face condition is
  -- `hor` with the boundary presented by its own inclusion.
  have hjB (x y : criticalPoints 𝓘(ℝ, E) f) :=
    compl_range_subtypeVal_compl (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (s := hX.morseBrokenTrajectorySpaceBoundary c x y)
  have hj (x y : criticalPoints 𝓘(ℝ, E) f) : IsOpenEmbedding (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y) :=
    IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  have hιA (x z y : criticalPoints 𝓘(ℝ, E) f) (p) :
      hX.morseBrokenTrajectorySpaceComp hc x z y p ∈ (range (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ :=
    (hjB x y).symm ▸
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y p
  exact TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseBrokenTrajectorySpace c x y)
    (ind := fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (ι := hX.morseBrokenTrajectorySpaceComp hc) (j := fun _ _ ↦ Subtype.val) (F := F) (E := G)
    hj hF hG (fun x y _ ↦ (hjB x y).symm ▸
      h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y)) o
    (fun x y hyx ↦ dite_eq_left hyx)
    (fun x w z y a b d ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y a b d)
    (fun x z y _ _ p ↦ hιA x z y p)
    (fun x z y _ _ ↦
      h.isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp hf hc hdense x z y _)
    (fun x y _ ↦ h.dense_setOf_mem_range_morseBrokenTrajectorySpaceComp hf hc hdense x y)
    (fun x z z' y _ _ hz ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz)
    (fun x z y _ _ ↦ mapsTo_codRestrict_morseBrokenTrajectorySpaceComp hc x z y _)
    (fun x z y hyz hzx r ↦ by
      rw [HomologicalOrientation.boundary_congr _ _ _
        (by rw [Subtype.range_coe, Subtype.range_coe])
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))]
      exact hor x z y hyz hzx (hιA x z y) _ r)

/-- **Integral representing twisting chain systems over every commutative ring.** Let `S` be a
twisting chain system with integral coefficients representing the relative fundamental classes of
orientations `o` of the unbroken trajectories, read with the boundaries written as the complements
of the unbroken trajectories, as the chain systems of
`exists_isRepresenting_of_boundaryOrientation_compl_range` do. Then for every commutative ring `R`,
the images `μ x y` of these classes under `ℤ →+* R` are fundamental classes relative to the
boundaries `∂L(x, y)`, and the change of coefficients of `S` along `ℤ →+* R` represents them. -/
theorem exists_isRepresenting_mapRingHom_of_boundaryOrientation
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    (hS : haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) S
        (fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) <
            manifoldMorseIndex 𝓘(ℝ, E) f x then
          (o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
            (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
            ((compl_range_subtypeVal_compl (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
              (s := hX.morseBrokenTrajectorySpaceBoundary c x y)).symm ▸
              h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))
        else 0))
    (R : Type) [CommRing R] :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x),
        haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
        μ x y = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
              (by rw [Subtype.range_coe, compl_compl]; exact fun _ ↦ id))) _).hom
            ((o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
              (IsOpen.isOpenEmbedding_subtypeVal
                (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))))) ∧
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) (S.mapRingHom (Int.castRingHom R))
        μ := by
  -- Read the boundary as the complement of the unbroken trajectories, where `S` represents the
  -- classes, substitute, and change the coefficients along `ℤ →+* R`.
  suffices key : ∀ {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
      (hA : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y),
      ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
          ((TopPair.ofSubset (A x y)).cubicalChainComplex R).homology
            ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
        (∀ (x y : criticalPoints 𝓘(ℝ, E) f)
          (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x),
          haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
          μ x y = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
            ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
              (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
                fun _ hp ↦ (hA x y).subset hp)) _).hom
              ((o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
                (IsOpen.isOpenEmbedding_subtypeVal
                  (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
                (by rw [Subtype.range_coe, Subtype.range_coe])
                (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf
                  (hcol x y))))) ∧
        (∀ x y : criticalPoints 𝓘(ℝ, E) f,
          manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
            IsFundamentalClassRel (μ x y)) ∧
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc) A (S.mapRingHom (Int.castRingHom R)) μ from
    key fun _ _ ↦ compl_range_subtypeVal_compl
  intro A hA
  obtain rfl := funext₂ hA
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  refine ⟨_, fun x y hyx ↦ ?_, fun x y hyx ↦ ?_, hS.mapRingHom _⟩
  · rw [dite_eq_left hyx]
    exact congrArg _ (HomologicalOrientation.homologyMap_ofSubsetMap_id_cubicalFundamentalClassRel
      _ _ _ _ _ _ _ _).symm
  · rw [dite_eq_left (Nat.cast_lt.2 hyx)]
    have hj := (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
    exact IsFundamentalClassRel.cubicalHomologyMapRingHom (hF x y (Nat.cast_lt.2 hyx))
      hj.isOpenEmbedding_subtypeVal (fun _ ↦ not_not.1) _
      (HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _)

include hG in
/-- **Representing chain systems of oriented Morse trajectory spaces with collared boundaries**,
in every index difference and over every commutative ring (Barraud–Damian–Humilière–Oancea,
Proposition 5.2.6, given the structure of the boundaries and the orientations). Let `X` satisfy the
Morse–Smale condition and record the broken trajectories on countably many levels that avoid the
critical values and are dense between them. Suppose that:

* whenever `ind y + 1 < ind x`, the boundary `∂L(x, y)` is a topological manifold of dimension
  `ind x - ind y - 2`, charted on `G x y` when written as the complement of the unbroken
  trajectories (the form on which boundary orientations are defined), and is collared in
  `L(x, y)`;
* whenever `ind y < ind x`, the unbroken trajectories `L(x, y) ∖ ∂L(x, y)`, a manifold of dimension
  `ind x - ind y - 1` charted on `F x y`, carry an orientation `o x y`;
* the orientations satisfy relation (5.11) on every face: at each pair `r` of unbroken
  trajectories from `x` to `z` and from `z` to `y`, the product of the orientations `o x z` and
  `o z y`, carried into `∂L(x, y)` by concatenation, is `(-1) ^ (ind x - ind z)` times the boundary
  orientation of `o x y` (`TauCeti.HomologicalOrientation.boundary`).

Then, for every commutative ring `R`, every trajectory space `L(x, y)` with `ind y < ind x` has a
class `μ x y` of `H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); R)`, the image of the integral relative
fundamental class of `o x y` (`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`) under
`ℤ →+* R`. Its image in the local homology at every unbroken trajectory generates it, a
fundamental class relative to the boundary, and some twisting chain system with coefficients in
`R` represents these classes. -/
theorem exists_isRepresenting_of_boundaryOrientation [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hor : haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
      ∀ (x z y : criticalPoints 𝓘(ℝ, E) f)
        (hyz : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z)
        (hzx : (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
          (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
            ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
          (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
              ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow •
          ((o x y (hyz.trans hzx)).boundary (F := G x y) (hF x y (hyz.trans hzx))
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
              ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
            (by omega)
            ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA
              (r.1.val, r.2.val))).val)
    (R : Type) [CommRing R] :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x),
        haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
        μ x y = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
              (by rw [Subtype.range_coe, compl_compl]; exact fun _ ↦ id))) _).hom
            ((o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
              (IsOpen.isOpenEmbedding_subtypeVal
                (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_add_one_lt_imp hf (hcol x y))))) ∧
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) R,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  obtain ⟨S, hS⟩ := h.exists_isRepresenting_of_boundaryOrientation_compl_range hf hc hdense hF hG
    hcol o hor
  obtain ⟨μ, hμ, hμf, hSμ⟩ :=
    h.exists_isRepresenting_mapRingHom_of_boundaryOrientation hf hc hdense hF hcol o hS R
  exact ⟨μ, hμ, hμf, _, hSμ⟩

end BoundaryOrientation

/-- Integral representing chain systems in index differences one and two, for any family of
subsets `A` equal to the boundaries written as the complements of the ranges of the inclusions of
the unbroken trajectories, the form in which
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation` produces them. -/
private theorem exists_isRepresenting_of_morseOrientation_compl_range
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (A x y)).cubicalChainComplex ℤ).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) ℤ,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ ∧
        ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
          (w : hX.morseBrokenTrajectorySpace c x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
            hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
              (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  -- The proof applies `exists_isRepresenting_of_boundaryOrientation_compl_range`: it sets up the
  -- manifold structures and collars, chooses the orientations, and discharges relation (5.11) on
  -- the faces by `face_eq_negOnePow_smul_boundary_aux`; the signed counts then come from
  -- `zeroEquiv_eq_trajectorySign_aux`.
  obtain rfl := funext₂ hA
  have hjB (x y : criticalPoints 𝓘(ℝ, E) f) := compl_range_subtypeVal_compl
    (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (s := hX.morseBrokenTrajectorySpaceBoundary c x y)
  have hj (x y : criticalPoints 𝓘(ℝ, E) f) : IsOpenEmbedding (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y) :=
    IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  -- The unbroken trajectories are a manifold of dimension `ind x - ind y - 1`, the boundary one of
  -- dimension `0`.
  let F (x y : criticalPoints 𝓘(ℝ, E) f) := EuclideanSpace ℝ
    (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  have hF (x y : criticalPoints 𝓘(ℝ, E) f) : finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat :=
    finrank_euclideanSpace_fin
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (F x y)
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ (Fin 0))
      ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ :=
    (h.nonempty_chartedSpace_compl_range hf fun _ ↦
      h.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary hf hc hdense
        (by have := hind x y; omega) fun _ ↦ by have := hind x y; omega).some
  have hcol (x y : criticalPoints 𝓘(ℝ, E) f)
      (_ : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) :
      IsCollared (Subtype.val : ↥(range (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ →
          hX.morseBrokenTrajectorySpace c x y) :=
    (hjB x y).symm ▸
      h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_two hf hc (hdense x y) (hind x y)
  -- In index difference two, an orientation whose boundary orientation is given by the signs of
  -- the broken trajectories.
  choose O hO using fun (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2) ↦
      h.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul hf hc
        hdense 𝔬 hxy (E₁ := F x y) (F := EuclideanSpace ℝ (Fin 0))
        (by rw [hF]; omega)
  -- The orientations: the rigid trajectories by their signs in index difference one, and `-O` in
  -- index difference two, so that the faces satisfy relation (5.11).
  choose o ho₁ ho₂ using fun (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) ↦
    h.exists_heq_rigidTrajectoryOrientation_aux hf hdense 𝔬 (hind x y) hyx (hF x y) (O x y)
  have hjr (x y : criticalPoints 𝓘(ℝ, E) f) : range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y) =
        (range (Subtype.val : ↥(range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
            hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ := by
    rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl]
  obtain ⟨S, hS⟩ := h.exists_isRepresenting_of_boundaryOrientation_compl_range hf hc hdense
    (G := fun _ _ ↦ EuclideanSpace ℝ (Fin 0)) (fun x y _ ↦ hF x y)
    (fun x y _ ↦ by rw [finrank_euclideanSpace_fin]; have := hind x y; omega)
    (fun x y _ ↦
      h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_two hf hc (hdense x y) (hind x y))
    o fun x z y hyz hzx hA hφ r ↦ by
      have := hind x y
      have hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1 := by omega
      have hzy : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by omega
      have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2 := by omega
      exact face_eq_negOnePow_smul_boundary_aux (F := EuclideanSpace ℝ (Fin 0)) h hf hc hdense 𝔬
        hxz hzy (by rw [hF]; omega) (by rw [hF]; omega) (by rw [hF]; omega) (hj x y) (O x y hxy)
        (hO x y hxy) (by omega) (by omega) (by omega) (o x z hzx) (o z y hyz)
        (o x y (by omega)) (ho₁ x z hzx hxz) (ho₁ z y hyz hzy) (ho₂ x y _ hxy) (hF x y)
        (by omega) hA hφ r
  refine ⟨_, fun x y hyx ↦ ?_, S, hS, fun x y hxy w ↦ ?_⟩
  · rw [dite_eq_left (Nat.cast_lt.2 hyx)]
    exact HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _
  · have hS' := (TwistingChainSystem.isRepresenting_iff _ _).1 hS x y (by omega)
    rw [dite_eq_left (by omega)] at hS'
    exact zeroEquiv_eq_trajectorySign_aux h hf hdense 𝔬 hxy (by rw [hF]; omega) (hj x y)
      (hjr x y) (hcol x y (by omega)) (by omega) (hF x y) (o x y (by omega))
      (ho₁ x y (by omega) hxy) hS' w

/-- **Representing chain systems of the Morse trajectory spaces in index difference at most two,
over every commutative ring.** Let `X` satisfy the Morse–Smale condition, record the broken
trajectories on countably many levels that avoid the critical values and are dense between them,
suppose that no two critical points have Morse indices differing by more than two, as for every
Morse function on a surface, and let `𝔬` orient the unstable manifolds. Then, for every commutative
ring `R`, every trajectory space `L(x, y)` with `ind y < ind x` has a fundamental class `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); R)` relative to its boundary, and some twisting chain
system with coefficients in `R` represents these classes and gives every trajectory `w` between
critical points of consecutive index its sign `ε(w)` for `𝔬`: its `0`-chains are the signed counts
of the rigid trajectories. -/
theorem exists_isRepresenting_of_morseOrientation [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    (R : Type) [CommRing R] :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsFundamentalClassRel (μ x y)) ∧
      ∃ S : TwistingChainSystem
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
          (hX.morseBrokenTrajectorySpaceComp hc) R,
        TwistingChainSystem.IsRepresenting
          (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
            TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
        ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
          (w : hX.morseBrokenTrajectorySpace c x y),
          NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
            hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
              (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  obtain ⟨μ, hμ, S, hS, hsign⟩ := h.exists_isRepresenting_of_morseOrientation_compl_range hf hc
    hdense 𝔬 hind
    fun _ _ ↦ compl_range_subtypeVal_compl
  refine ⟨fun x y ↦ TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _ (μ x y),
    fun x y hyx ↦ ?_, S.mapRingHom (Int.castRingHom R), hS.mapRingHom _, fun x y hxy w ↦ ?_⟩
  · -- The unbroken trajectories are an open manifold of dimension `ind x - ind y - 1`.
    let : ChartedSpace (EuclideanSpace ℝ
        (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
      (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
        fun _ ↦ by omega).some
    have hj := (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
    exact (hμ x y hyx).cubicalHomologyMapRingHom finrank_euclideanSpace_fin
      hj.isOpenEmbedding_subtypeVal Subtype.range_coe.superset _
  · rw [S.zeroEquiv_mapRingHom_chain, hsign, eq_intCast]

/-- **Twisting chain systems with the signed counts over every commutative ring, in index
difference at most two.** Under the hypotheses of `exists_isRepresenting_of_morseOrientation`,
and for every commutative ring `R`, some twisting chain system on the trajectory spaces with
coefficients in `R` gives every trajectory `w` between critical points of consecutive index its
sign `ε(w)` for `𝔬`: change the coefficients of the integral representing chain system along
`ℤ →+* R`. -/
theorem exists_twistingChainSystem_zeroEquiv_chain_eq_trajectorySign
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    (R : Type*) [CommRing R] :
    ∃ S : TwistingChainSystem
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) R,
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
        (w : hX.morseBrokenTrajectorySpace c x y),
        NormalizedCubicalChain.zeroEquiv _ R (S.chain x y 0) w =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  obtain ⟨-, -, S, -, hS⟩ := h.exists_isRepresenting_of_morseOrientation hf hc hdense 𝔬 hind ℤ
  refine ⟨S.mapRingHom (Int.castRingHom R), fun x y hxy w ↦ ?_⟩
  rw [S.zeroEquiv_mapRingHom_chain, hS, Int.cast_id, eq_intCast]

/-- **Twisting chain systems with the signed counts represent the classes of the rigid
orientations.** Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` whose
critical points have indices differing by at most one, and `S` a twisting chain system with
integral coefficients on its trajectory spaces whose `0`-chains give every rigid trajectory its
sign for `𝔬`. Then the unbroken trajectories carry orientations identified with the orientations of
the rigid trajectories by their signs, charted on a family of zero-dimensional spaces `F x y` and
given in the degrees `ind x - ind y - 1`, whose relative fundamental classes `S` represents: the
form in which `TauCeti.ContinuationChainSystem.exists_isRepresenting_of_boundaryOrientation` asks
for the twisting chain systems at the ends. -/
theorem exists_isRepresenting_rigidTrajectoryOrientation [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    {F : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
    [∀ x y, NormedAddCommGroup (F x y)] [∀ x y, NormedSpace ℝ (F x y)]
    [∀ x y, FiniteDimensional ℝ (F x y)]
    [∀ x y, ChartedSpace (F x y) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    (hF : ∀ x y, finrank ℝ (F x y) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    [∀ x y : M, CompactSpace (hX.morseBrokenTrajectorySpace c x y)]
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    (hS : ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
      (w : hX.morseBrokenTrajectorySpace c x y),
      NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
        hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w)) :
    ∃ (hj : ∀ x y : criticalPoints 𝓘(ℝ, E) f, IsOpenEmbedding (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))
      (hcol : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
          IsCollared (Subtype.val : ↥(range (Subtype.val :
            ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
              hX.morseBrokenTrajectorySpace c x y))ᶜ → hX.morseBrokenTrajectorySpace c x y))
      (σ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
          HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
            ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat),
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f) hyx
        (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1),
        HEq (σ x y hyx) (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy
          (by rw [hF]; omega))) ∧
      S.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc)
        (fun x y ↦ (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          hX.morseBrokenTrajectorySpace c x y))ᶜ)
        (fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) <
            manifoldMorseIndex 𝓘(ℝ, E) f x then
          (σ x y hyx).cubicalFundamentalClassRel (hF x y) (hj x y)
            compl_range_subtypeVal_compl.symm (hcol x y hyx) else 0) := by
  -- In index difference one, the orientation of the rigid trajectories by their signs, in the
  -- degree `ind x - ind y - 1 = 0`.
  have hσ (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) :
      ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
        ∀ hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1,
          HEq o (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬 hxy
            (by rw [hF]; omega)) := by
    have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
      have := hind x y
      omega
    have e : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
        manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = 0 := by omega
    exact ⟨cast (congrArg _ e.symm) (h.rigidTrajectoryOrientation (F := F x y) hf (hdense x y) 𝔬
      hxy (by rw [hF]; omega)), fun _ ↦ cast_heq _ _⟩
  choose σ hσ using hσ
  -- The unbroken trajectories are open, and in index difference one there is no boundary.
  have hj (x y : criticalPoints 𝓘(ℝ, E) f) := IsOpen.isOpenEmbedding_subtypeVal
    (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl
  refine ⟨hj, fun x y _ ↦ ?_, σ, hσ, (TwistingChainSystem.isRepresenting_iff _ _).2
    fun x y hyx ↦ ?_⟩
  · rw [compl_range_subtypeVal_compl]
    exact h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf (hind x y)
  have hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
    have := hind x y
    omega
  simp only [dite_eq_left hyx]
  exact isRepresentingChain_of_zeroEquiv_eq_trajectorySign h hf hdense 𝔬 hxy (F := F x y)
    (by rw [hF]; omega) (hj x y) _ _ (by omega) (hF x y) (σ x y hyx) (hσ x y hyx hxy)
    (S.mem_graded x y) (hS x y hxy)

end Integral

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
