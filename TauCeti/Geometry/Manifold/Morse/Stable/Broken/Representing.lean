/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.OrientedChainSystem
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.RigidOrientation
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod.PointClass
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Collar

/-!
# Representing chain systems of the Morse trajectory spaces in index difference at most two

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record the broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `x`
and `y`, the space `L(x, y)` of broken trajectories
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) is compact, and its boundary
`∂L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`) is made of the
trajectories that break.

This file assembles the facts about these spaces into the hypotheses of the existence theorem for
representing chain systems of fundamental classes
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`), in the range where the
boundary is understood: index differences at most two. Writing `ind` for the Morse index:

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

Together with the collar of the boundary in index difference two
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`),
this gives the main theorem
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_isRepresenting_of_subsingleton_units`): if no
two critical points have Morse indices differing by more than two, as for every Morse function on
a surface, then, with coefficients in a commutative ring `k` whose only unit is `1`, such as
`ZMod 2`, the trajectory spaces carry fundamental classes relative to their boundaries, which
generate the local homology at every unbroken trajectory, and some twisting chain system on the
trajectory spaces represents them. This is the chain-level input of the Barraud–Cornea cocycle
(`TauCeti.IsAdaptedPseudoGradient.barraudCorneaCocycle`). The existence theorem works in a single
universe, that of the coefficients and of the model spaces `ℝⁿ` of the trajectory spaces, so the
main theorem takes `M`, the index type of the levels and `k` in `Type`. In higher index differences
the boundary has corners. In index difference three its charts come from the collars of the
index-two spaces (`IsMorseSmale.nonempty_chartedSpace_morseBrokenTrajectorySpaceBoundary`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Corner`), but its collar, and its charts beyond
index difference three, need the gluing of trajectories broken several times, which is not treated
here.

In the same range the representing chain systems are **unique up to homotopy** (Proposition 5.2.8
of Barraud, Damian, Humilière and Oancea, which asks this in every index difference). The
fundamental class relative to the boundary is the only class generating the local homology at
every unbroken trajectory (`IsMorseSmale.existsUnique_isFundamentalClassRel`), so any two twisting
chain systems representing the fundamental classes represent the same classes, and are therefore
joined by a homotopy and give isomorphic DG Morse complexes
(`TauCeti.Geometry.Manifold.Morse.DG.Representing`).

With integral coefficients the fundamental classes are those of orientations of the unbroken
trajectories, and the face condition compares, at each broken trajectory, the boundary orientation
with the product orientation of its face. In index difference one the unbroken trajectories are
oriented by the signs `ε(u)` of the rigid trajectories for orientations `𝔬` of the unstable
manifolds (`IsMorseSmale.rigidTrajectoryOrientation`). In index difference two they carry an
orientation whose boundary orientation at a broken trajectory `u · v` is the sign `ε(u) ε(v)`
(`IsMorseSmale.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul`);
its opposite has boundary orientation `(-1) ^ (ind x - ind z) = -1` times the product orientation
of the face, which is relation (5.11) of Barraud, Damian, Humilière and Oancea. In dimension zero
the product orientation is the product of the signs, because the local cross product of two point
classes is the class of the pair (`TauCeti.localHomologyCross_localHomologyPointClass`). So the
integral existence theorem
(`TauCeti.TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation`) applies: in index
differences at most two, integral representing chain systems exist, and their `0`-chains are the
signed counts of the rigid trajectories (`IsMorseSmale.exists_isRepresenting_of_morseOrientation`).

In index difference one the trajectory space is the finite discrete set of rigid trajectories
(`IsMorseSmale.discreteTopology_morseBrokenTrajectorySpace`), and a `0`-chain whose class generates
the local homology at a trajectory has a unit coefficient there
(`TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top`). So a chain representing
the fundamental class gives every rigid trajectory a unit coefficient
(`IsMorseSmale.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`), the coefficient `1` when `1` is
the only unit (`IsMorseSmale.zeroEquiv_chain_apply_eq_one_of_isRepresenting`): the `0`-chains of a
representing chain system are the mod-two counts of the rigid trajectories, as the classical
comparison of the Barraud–Cornea cocycle with the Morse boundary asks.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_isRepresenting_of_subsingleton_units`: in index differences at most two, fundamental
  classes relative to the boundaries exist and are represented by a twisting chain system.
* `existsUnique_isFundamentalClassRel`: in index differences one and two, the fundamental class
  relative to the boundary is unique.
* `isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: in index difference one, a chain representing
  a fundamental class gives every rigid trajectory a unit coefficient.
* `zeroEquiv_chain_apply_eq_one_of_isRepresenting`: with coefficients in a ring whose only unit is
  `1`, a chain system representing the fundamental classes gives every rigid trajectory the
  coefficient `1`.
* `exists_isRepresenting_of_morseOrientation`: in index differences at most two, integral
  fundamental classes relative to the boundaries exist and are represented by a twisting chain
  system with integral coefficients whose `0`-chains are the signed counts of rigid trajectories.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Propositions 5.2.6 and 5.2.8.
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

omit h hf hc in
/-- The boundary of `L(x, y)` is the complement of the range of the inclusion of the unbroken
trajectories. -/
private theorem compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary
    (x y : criticalPoints 𝓘(ℝ, E) f) :
    (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ =
      hX.morseBrokenTrajectorySpaceBoundary c x y := by
  rw [Subtype.range_coe, compl_compl]

/-- In index difference at most two, the faces of pairs of unbroken trajectories cover the
boundary. -/
private theorem dense_setOf_mem_range_morseBrokenTrajectorySpaceComp
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    Dense {a : ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ | ∃ z : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      (a : hX.morseBrokenTrajectorySpace c x y) ∈ range fun r :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
          ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
        hX.morseBrokenTrajectorySpaceComp hc x z y (r.1, r.2)} := by
  convert dense_univ with a
  obtain ⟨a, ha⟩ := a
  rw [compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary] at ha
  refine iff_of_true ?_ trivial
  obtain ⟨z, a₁, b₁, hxz, hzy, ha₁, hb₁, hab⟩ :=
    h.exists_morseBrokenTrajectorySpaceComp_eq_of_le_add_two hc hf hxy ha
  exact ⟨z, by omega, by omega, ⟨(⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩), hab⟩⟩

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
include hdense

/-- In index differences at most two the boundary, written as the complement of the unbroken
trajectories, is discrete, hence a manifold of dimension `0`. -/
private theorem nonempty_chartedSpace_compl_range [Countable ι] {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 0))
      ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) := by
  rw [compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary]
  have := h.discreteTopology_morseBrokenTrajectorySpaceBoundary hc hf hdense hxy
  exact ⟨ChartedSpace.ofDiscreteTopology⟩

/-- **The boundary is collared in index differences one and two**, written as the complement of
the unbroken trajectories. In index difference one it is empty, and in index difference two this is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`. -/
private theorem isCollared_morseBrokenTrajectorySpaceBoundary_of_le [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    IsCollared (Subtype.val : ↥(range (Subtype.val :
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ →
        hX.morseBrokenTrajectorySpace c x y) := by
  rw [compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary]
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2) with h₁ | h₂
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf h₁
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x y) h₂

omit h hf in
/-- The composition maps land in the boundary, written as the complement of the unbroken
trajectories. -/
private theorem morseBrokenTrajectorySpaceComp_mem_compl_range (x z y : criticalPoints 𝓘(ℝ, E) f)
    (p : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y) :
    hX.morseBrokenTrajectorySpaceComp hc x z y p ∈
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ :=
  (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary x y).symm ▸
    hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y p

/-- On pairs of unbroken trajectories, the composition map is an open embedding into the boundary,
written as the complement of the unbroken trajectories. -/
private theorem isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp [Countable ι]
    (x z y : criticalPoints 𝓘(ℝ, E) f) :
    IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ ↦
      (hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _
        (morseBrokenTrajectorySpaceComp_mem_compl_range hc hdense x z y) (r.1.val, r.2.val) := by
  convert (Homeomorph.setCongr
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary x y).symm).isOpenEmbedding.comp
      (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y) using 1
  funext r
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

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

/-- **Fundamental classes relative to the boundary in index differences one and two**, relative to
any subset `A` equal to the boundary written as the complement of the unbroken trajectories: the
form of the boundary in `TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`,
and the boundary itself. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq (k : Type) [CommRing k]
    [Subsingleton kˣ] {x y : criticalPoints 𝓘(ℝ, E) f}
    {A : Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A)
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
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
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense hyx hxy)

/-- **Fundamental classes relative to the boundary in index differences one and two**, with the
boundary written as the complement of the unbroken trajectories and a junk value when
`ind x ≤ ind y`. -/
private theorem exists_isFundamentalClassRel_compl_range (k : Type) [CommRing k]
    [Subsingleton kˣ] (x y : criticalPoints 𝓘(ℝ, E) f)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    ∃ μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel μ := by
  by_cases hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x
  · obtain ⟨μ, hμ, -⟩ :=
      h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k rfl hyx hxy
    exact ⟨μ, fun _ ↦ hμ⟩
  · exact ⟨0, fun h ↦ absurd h hyx⟩

/-- The existence of representing chain systems, for any family of subsets `A` equal to the
boundaries written as the complements of the ranges of the inclusions of the unbroken trajectories,
the form in which `TauCeti.TwistingChainSystem.exists_isRepresenting_of_subsingleton_units`
produces them. -/
private theorem exists_isRepresenting_compl_range [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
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
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f) :=
    (h.nonempty_chartedSpace_compl_range hf hc hdense (hind x y)).some
  -- The fundamental classes relative to the boundary.
  choose μ hμ using fun x y ↦ h.exists_isFundamentalClassRel_compl_range hf hc hdense k x y
    (hind x y)
  exact ⟨μ, hμ, TwistingChainSystem.exists_isRepresenting_of_subsingleton_units
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (ι := hX.morseBrokenTrajectorySpaceComp hc) (j := j)
    (F := fun x y ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
    (E := fun _ _ ↦ EuclideanSpace ℝ (Fin 0)) (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ by rw [finrank_euclideanSpace_fin]; have := hind x y; omega)
    (fun x y _ ↦ h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega)
      (hind x y))
    (fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y (Nat.cast_lt.1 hyx)))
    (fun x w z y a b d ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y a b d)
    (fun x z y _ _ ↦ morseBrokenTrajectorySpaceComp_mem_compl_range hc hdense x z y)
    (fun x z y _ _ ↦
      h.isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp hf hc hdense x z y)
    (fun x y _ ↦ h.dense_setOf_mem_range_morseBrokenTrajectorySpaceComp hf hc (hind x y))
    (fun x z z' y _ _ hz ↦ by
      rw [hX.range_morseBrokenTrajectorySpaceComp_compl_prod_compl hc]
      exact hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz)
    (fun x z y _ _ p hp ⟨r, hr⟩ ↦ by
      -- A point of the boundary of the product is not a pair of unbroken trajectories.
      obtain rfl : p = (j x z r.1, j z y r.2) :=
        (hX.isEmbedding_morseBrokenTrajectorySpaceComp hc x z y).injective
          ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
      rcases hp with hp | hp
      · exact (TopPair.range_ofSubset_map (B := (range (j x z))ᶜ) ▸ hp) (mem_range_self r.1)
      · exact (TopPair.range_ofSubset_map (B := (range (j z y))ᶜ) ▸ hp) (mem_range_self r.2))⟩

/-- **Representing chain systems of the Morse trajectory spaces in index difference at most
two.** Let `X` satisfy the Morse–Smale condition, record the broken trajectories on countably many
levels that avoid the critical values and are dense between them, and suppose that no two
critical points have Morse indices differing by more than two, as for every Morse function on a
surface. Let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`. Then every
trajectory space `L(x, y)` with `ind y < ind x` has a class `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); k)` whose image in the local homology
`H(L(x, y), L(x, y) ∖ {r}; k)` at every unbroken trajectory `r` generates it, the fundamental
class relative to the boundary with coefficients in `k` (the mod `2` class when `k = ZMod 2`), and
some twisting chain system on the trajectory spaces represents these classes. -/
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
  h.exists_isRepresenting_compl_range hf hc hdense k hind
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary (hX := hX) (c := c))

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
  h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary x y) hyx hxy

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
  rw [isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  have hμw := (isFundamentalClassRel_iff μ).1 hμ w hw
  clear hμ
  -- The class has degree `(ind x - ind y - 1).toNat = 0`.
  generalize hn : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
    manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat = n at μ a ha hμw
  obtain rfl : n = 0 := by omega
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top hw ha hμw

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

/-! ### Integral coefficients -/

section Integral

/-- **A face of zero-dimensional factors.** Let `φ : N₁ × N₂ → Y` be an open embedding and let
`a₁`, `a₂` and `w` be `s₁`, `s₂` and `s` times the classes of the points `r.1`, `r.2` and `φ r` in
local homology, in degrees `p = 0` and `q = 0`, with signs `s₁, s₂ = ±1`. Then the local cross
product of `a₁` and `a₂`, carried along `φ`, is `k • w` as soon as `s₁ s₂ = k s`. The degrees are
general so that the statement applies to degrees that are only propositionally zero. -/
private theorem localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul
    {N₁ N₂ Y : Type} [TopologicalSpace N₁] [TopologicalSpace N₂] [TopologicalSpace Y] [T1Space Y]
    {p q : ℕ} (hp : p = 0) (hq : q = 0) {φ : N₁ × N₂ → Y} (hφ : IsOpenEmbedding φ)
    (r : N₁ × N₂)
    {a₁ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} p}
    {a₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} q}
    {w : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (p + q)}
    {s₁ s₂ s : ℤ} (k : ℤˣ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h₁ : HEq a₁ (s₁ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1))
    (h₂ : HEq a₂ (s₂ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1))
    (hw : HEq w (s • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (φ r) 1))
    (hs : s₁ * s₂ = k * s) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (p + q)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
          (p + q) (localHomologyCross {r.1} {r.2} p q (a₁ ⊗ₜ a₂))) = k • w := by
  subst hp hq
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq hw
  -- The signs are `±1`, so the cross product of the signed classes is the signed product.
  have e : (s₁ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1) ⊗ₜ[ℤ]
      (s₂ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1) =
      (s₁ * s₂) • (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1 ⊗ₜ[ℤ]
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1) := by
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
      simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  rw [e, map_zsmul, localHomologyCross_localHomologyPointClass, map_zsmul,
    localHomologyPointClass_restriction_apply, map_zsmul, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, hs, Units.smul_def, smul_smul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type} [Countable ι]
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  (𝔬 : MorseOrientation f X)

omit [Countable ι] in
include h hf hdense in
/-- The sign of a rigid trajectory, read on the middle-level slice, is `±1`. -/
private theorem trajectorySign_morseBrokenTrajectorySpaceEquivSlice_eq_one_or
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
    (u : hX.morseBrokenTrajectorySpace c x y) :
    hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy u) = 1 ∨
      hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
        (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy u) = -1 :=
  trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart x) (𝔬.coord_mfderiv_chart y) h hf
    (op := 𝔬.orientation x) (oq := 𝔬.orientation y) (hpq := hxy)
    (hX.morseTrajectorySlice_subset x y
      (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy u).property)

omit [Countable ι] in
include h hf hdense in
/-- **Relation (5.11) at a face, in index difference two.** At a pair `r = (u, v)` of rigid
trajectories, if the two factors are oriented by the signs `ε(u)` and `ε(v)` and the boundary
orientation at `u · v` is `-ε(u) ε(v)` times the class of the point, then the product orientation
carried into the boundary is `(-1) ^ (ind x - ind z)` times the boundary orientation. -/
private theorem localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_negOnePow_smul
    {x z y : criticalPoints 𝓘(ℝ, E) f}
    (hxz : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1)
    (hzy : manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) {p q : ℕ}
    (hp : p = 0) (hq : q = 0) {Y : Type} [TopologicalSpace Y] [T1Space Y]
    {φ : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ → Y} (hφ : IsOpenEmbedding φ)
    (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ)
    {a₁ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} p}
    {a₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} q}
    {w : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (p + q)}
    (h₁ : HEq a₁ (hX.trajectorySign (𝔬.chart x) (𝔬.chart z) (𝔬.orientation x) (𝔬.orientation z)
        hxz (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x z) hxz r.1.val) •
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1))
    (h₂ : HEq a₂ (hX.trajectorySign (𝔬.chart z) (𝔬.chart y) (𝔬.orientation z) (𝔬.orientation y)
        hzy (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z y) hzy r.2.val) •
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1))
    (hw : HEq w ((-hX.brokenTrajectorySign 𝔬 x y
        (z, (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x z) hxz r.1.val : M),
          (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense z y) hzy r.2.val : M))) •
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (φ r) 1)) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (p + q)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
          (p + q) (localHomologyCross {r.1} {r.2} p q (a₁ ⊗ₜ a₂))) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow • w := by
  refine localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul hp hq hφ r _
    (h.trajectorySign_morseBrokenTrajectorySpaceEquivSlice_eq_one_or hf hdense 𝔬 hxz _)
    (h.trajectorySign_morseBrokenTrajectorySpaceEquivSlice_eq_one_or hf hdense 𝔬 hzy _) h₁ h₂ hw ?_
  rw [brokenTrajectorySign_of_morseIndex_eq_add_one hxz hzy,
    show (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z = 1 by omega,
    Int.negOnePow_one]
  simp

omit [Countable ι] in
include h hf hdense in
/-- In index difference one, the orientation of the rigid trajectories by their signs, in a degree
`n` that is only propositionally zero: its local orientation at `u` is `ε(u)` times the class of
`u`, and every chain representing its relative fundamental class gives every trajectory its
sign. -/
private theorem exists_heq_rigidTrajectoryOrientation {x y : criticalPoints 𝓘(ℝ, E) f}
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) {n : ℕ}
    (hn : n = 0)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ] :
    ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ
        (EuclideanSpace ℝ (Fin n)) n,
      (∀ u, HEq (o u).val
        (hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy u.val) •
          localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {u} u 1)) ∧
      ∀ (hj : IsOpenEmbedding (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          hX.morseBrokenTrajectorySpace c x y))
        {N : Type} [TopologicalSpace N] {g : N → hX.morseBrokenTrajectorySpace c x y}
        (hjg : range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          hX.morseBrokenTrajectorySpace c x y) = (range g)ᶜ) (hg : IsCollared g)
        (a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseBrokenTrajectorySpace c x y)) ℤ),
        haveI := h.finite_morseBrokenTrajectorySpace_of_eq_add_one (c := c) hf hxy
        IsRepresentingChain a (o.cubicalFundamentalClassRel finrank_euclideanSpace_fin hj hjg hg) →
        ∀ w : hX.morseBrokenTrajectorySpace c x y, NormalizedCubicalChain.zeroEquiv _ ℤ (a 0) w =
          hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
            (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) := by
  subst hn
  have hF := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)
  refine ⟨h.rigidTrajectoryOrientation hf (hdense x y) 𝔬 hxy hF, fun u ↦ heq_of_eq
    (h.coe_rigidTrajectoryOrientation_apply hf (hdense x y) 𝔬 hxy hF u),
    fun hj N _ g hjg hg a ha w ↦ ?_⟩
  have := h.finite_morseBrokenTrajectorySpace_of_eq_add_one (c := c) hf hxy
  rw [HomologicalOrientation.cubicalFundamentalClassRel_congr _ hF hj hjg hg
    (by simp only [Subtype.range_coe])
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf hxy.le),
    isRepresentingChain_iff] at ha
  obtain ⟨a, rfl, ha⟩ := ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact (h.isCubicalRepresentative_cubicalFundamentalClassRel_rigidTrajectoryOrientation_iff hf
    (hdense x y) 𝔬 hxy hF a).1 ha w

omit [Countable ι] in
include h hf hc hdense in
/-- In index difference two, an orientation of the unbroken trajectories, in a degree `n` that
is only propositionally one, whose boundary orientation at the concatenation `u · v` of rigid
trajectories is minus the sign of `u · v` times the class of the point. This is relation (5.11) of
Barraud, Damian, Humilière and Oancea, `(-1) ^ (ind p - ind q) = -1` times the product of the signs
of the two factors. -/
private theorem exists_heq_boundary_neg_brokenTrajectorySign [Countable ι]
    {p r : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f r < manifoldMorseIndex 𝓘(ℝ, E) f p)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {n : ℕ}
    (hn : n = 1)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0))
      ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ →
        hX.morseBrokenTrajectorySpace c p r))ᶜ)] :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
    ∃ o : HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ
        (EuclideanSpace ℝ (Fin n)) n,
      ∀ (m : ℕ) (hm : m + 1 = n) (q : criticalPoints 𝓘(ℝ, E) f)
        (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
        (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
        (u : hX.morseBrokenTrajectorySpace c p q) (v : hX.morseBrokenTrajectorySpace c q r)
        (z : ↥((range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ →
          hX.morseBrokenTrajectorySpace c p r))ᶜ)),
        (z : hX.morseBrokenTrajectorySpace c p r) =
          hX.morseBrokenTrajectorySpaceComp hc p q r (u, v) →
        HEq (o.boundary (F := EuclideanSpace ℝ (Fin 0)) finrank_euclideanSpace_fin
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense p r).isOpen_compl)
            (by simp only [Subtype.range_coe, compl_compl])
            (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense hyx hind.le)
            hm z).val
          ((-hX.brokenTrajectorySign 𝔬 p r
              (q, (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense p q) hpq u : M),
                (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense q r) hqr v : M))) •
            localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {z} z 1) := by
  subst hn
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
  have hE₁ := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  obtain ⟨o, ho⟩ := h.exists_homologicalOrientation_coe_boundary_apply_eq_brokenTrajectorySign_smul
    hf hc hdense 𝔬 hind hE₁ (F := EuclideanSpace ℝ (Fin 0))
  refine ⟨-o, fun m hm q hpq hqr u v z hz ↦ ?_⟩
  obtain rfl : m = 0 := by omega
  refine heq_of_eq ?_
  rw [HomologicalOrientation.boundary_congr (-o) hE₁ _ _ _ rfl
      (by rw [Subtype.range_coe, Subtype.range_coe])
      (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense p r) hind),
    HomologicalOrientation.boundary_neg, HomologicalOrientation.neg_apply,
    LocalOrientation.coe_neg, ho q hpq hqr u v z hz, neg_zsmul]
  rfl


omit [Countable ι] in
include h hf hc hdense in
/-- **Integral representing chain systems from oriented trajectory spaces.** In index differences
at most two, let `o x y` orient the unbroken trajectories of `L(x, y)` so that at each pair `r` of
unbroken trajectories the product orientation of the face, carried into `∂L(x, y)`, is
`(-1) ^ (ind x - ind z)` times the boundary orientation of `o x y` (relation (5.11)). Then some
twisting chain system with integral coefficients represents the relative fundamental classes of
the `o x y`. -/
private theorem exists_isRepresentingChain_cubicalFundamentalClassRel [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    [∀ x y : criticalPoints 𝓘(ℝ, E) f, ChartedSpace
      (EuclideanSpace ℝ
        (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ]
    [∀ x y : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (EuclideanSpace ℝ (Fin 0))
      ↥(range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        hX.morseBrokenTrajectorySpace c x y))ᶜ]
    (o : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
        HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ
          (EuclideanSpace ℝ
            (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
    (hor : haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
      ∀ (x z y : criticalPoints 𝓘(ℝ, E) f)
      (hyz : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f z)
      (hzx : (manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
      (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x z)ᶜ ×
        ↥(hX.morseBrokenTrajectorySpaceBoundary c z y)ᶜ),
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          (h.isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp hf hc hdense x z y) r
          (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
            ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
          (localHomologyCross {r.1} {r.2} _ _ ((o x z hzx r.1).val ⊗ₜ (o z y hyz r.2).val))) =
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z).negOnePow •
        ((o x y (by omega)).boundary finrank_euclideanSpace_fin
          (IsOpen.isOpenEmbedding_subtypeVal
            (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
          (by simp only [Subtype.range_coe, compl_compl])
          (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega)
            (hind x y))
          (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
            ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
          (by omega) (F := EuclideanSpace ℝ (Fin 0))
          ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _
            (morseBrokenTrajectorySpaceComp_mem_compl_range hc hdense x z y)
            (r.1.val, r.2.val))).val) :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
    ∃ S : TwistingChainSystem
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
        (hX.morseBrokenTrajectorySpaceComp hc) ℤ,
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x),
        IsRepresentingChain (S.chain x y) ((o x y hyx).cubicalFundamentalClassRel
          finrank_euclideanSpace_fin (IsOpen.isOpenEmbedding_subtypeVal
            (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
          (by simp only [Subtype.range_coe, compl_compl])
          (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega)
            (hind x y))) := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  -- The inclusion of the unbroken trajectories, whose range is the complement of the boundary.
  let j (x y : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y) := Subtype.val
  -- The relative fundamental classes, with a junk value when `ind x ≤ ind y`.
  let μ (x y : criticalPoints 𝓘(ℝ, E) f) :
      ((TopPair.ofSubset (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ).cubicalChainComplex ℤ).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat :=
    if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x then
      (o x y hyx).cubicalFundamentalClassRel finrank_euclideanSpace_fin
        (IsOpen.isOpenEmbedding_subtypeVal
          (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
        (by simp only [Subtype.range_coe, compl_compl])
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega) (hind x y))
    else 0
  obtain ⟨S, hS⟩ := TwistingChainSystem.exists_isRepresenting_of_boundaryOrientation
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseBrokenTrajectorySpace c x y)
    (ι := hX.morseBrokenTrajectorySpaceComp hc) (j := j)
    (F := fun x y ↦ EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
    (E := fun _ _ ↦ EuclideanSpace ℝ (Fin 0))
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y _ ↦ by rw [finrank_euclideanSpace_fin]; have := hind x y; omega)
    (fun x y hyx ↦ h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega)
      (hind x y)) o (μ := μ) (fun x y hyx ↦ dite_eq_left hyx)
    (fun x w z y a b d ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y a b d)
    (fun x z y _ _ ↦ morseBrokenTrajectorySpaceComp_mem_compl_range hc hdense x z y)
    (fun x z y _ _ ↦
      h.isOpenEmbedding_codRestrict_morseBrokenTrajectorySpaceComp hf hc hdense x z y)
    (fun x y _ ↦ h.dense_setOf_mem_range_morseBrokenTrajectorySpaceComp hf hc (hind x y))
    (fun x z z' y _ _ hz ↦ by
      rw [hX.range_morseBrokenTrajectorySpaceComp_compl_prod_compl hc]
      exact hX.disjoint_range_morseBrokenTrajectorySpaceComp_image hc hdense hz)
    (fun x z y _ _ p hp ⟨r, hr⟩ ↦ by
      -- A point of the boundary of the product is not a pair of unbroken trajectories.
      obtain rfl : p = (j x z r.1, j z y r.2) :=
        (hX.isEmbedding_morseBrokenTrajectorySpaceComp hc x z y).injective
          ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
      rcases hp with hp | hp
      · exact (TopPair.range_ofSubset_map (B := (range (j x z))ᶜ) ▸ hp) (mem_range_self r.1)
      · exact (TopPair.range_ofSubset_map (B := (range (j z y))ᶜ) ▸ hp) (mem_range_self r.2))
    hor
  exact ⟨S, fun x y hyx ↦ (dite_eq_left hyx : μ x y = _) ▸
    (TwistingChainSystem.isRepresenting_iff _ _).1 hS x y hyx⟩

include h hf hc hdense in
/-- The existence of integral representing chain systems, for any family of subsets `A` equal to
the boundaries written as the complements of the ranges of the inclusions of the unbroken
trajectories, the form in which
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
  obtain rfl := funext₂ hA
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  let (x y : criticalPoints 𝓘(ℝ, E) f) :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense (x := x) (y := y)
      (d := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
      fun _ ↦ by omega).some
  let (x y : criticalPoints 𝓘(ℝ, E) f) :=
    (h.nonempty_chartedSpace_compl_range hf hc hdense (hind x y)).some
  -- The orientations: by the signs of the rigid trajectories in index difference one, and with
  -- the boundary orientation of relation (5.11) in index difference two.
  choose o₁ ho₁ using fun (x y : criticalPoints 𝓘(ℝ, E) f)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1) ↦
    h.exists_heq_rigidTrajectoryOrientation hf hdense 𝔬 hxy (by omega)
      (n := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  choose o₂ ho₂ using fun (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
      (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2) ↦
    h.exists_heq_boundary_neg_brokenTrajectorySign hf hc hdense 𝔬 hyx hxy (by omega)
      (n := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  let o (x y : criticalPoints 𝓘(ℝ, E) f)
      (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x) :=
    if h₁ : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 then o₁ x y h₁
    else o₂ x y (by omega) (by have := hind x y; omega)
  obtain ⟨S, hS⟩ := h.exists_isRepresentingChain_cubicalFundamentalClassRel hf hc hdense hind o
    fun x z y hyz hzx r ↦ by
      -- Relation (5.11) at a once-broken trajectory, in index difference two.
      obtain ⟨hind₁, hind₂⟩ :
          manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f z + 1 ∧
          manifoldMorseIndex 𝓘(ℝ, E) f z = manifoldMorseIndex 𝓘(ℝ, E) f y + 1 := by
        have := hind x y; omega
      rw [show o x z hzx = o₁ x z hind₁ from dite_eq_left hind₁,
        show o z y hyz = o₁ z y hind₂ from dite_eq_left hind₂,
        show o x y (by omega) = o₂ x y (by omega) (by omega) from dite_eq_right (by omega)]
      exact h.localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_negOnePow_smul hf hdense
        𝔬 hind₁ hind₂ (by omega) (by omega) _ r ((ho₁ x z hind₁).1 r.1) ((ho₁ z y hind₂).1 r.2)
        (ho₂ x y _ (by omega) _ _ z hind₁ hind₂ r.1.val r.2.val _
          (ContinuousMap.coe_codRestrict_apply _ _ _ _))
  refine ⟨fun x y ↦ if hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x
      then (o x y hyx).cubicalFundamentalClassRel finrank_euclideanSpace_fin
        (IsOpen.isOpenEmbedding_subtypeVal
          (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
        (by simp only [Subtype.range_coe, compl_compl])
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega) (hind x y))
      else 0, fun x y hyx ↦ ?_, S, (TwistingChainSystem.isRepresenting_iff _ _).2
      fun x y hyx ↦ ?_, fun x y hxy w ↦ ?_⟩
  · simp only [Nat.cast_lt.2 hyx, ↓reduceDIte]
    exact HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _
  · simpa only [hyx, ↓reduceDIte] using hS x y hyx
  · have ha := hS x y (by omega)
    rw [show o x y (by omega) = o₁ x y hxy from dite_eq_left hxy] at ha
    exact (ho₁ x y hxy).2 _ _ _ _ ha w

include h hf hc hdense in
/-- **Integral representing chain systems of the Morse trajectory spaces in index difference at
most two.** Let `X` satisfy the Morse–Smale condition, record the broken trajectories on countably
many levels that avoid the critical values and are dense between them, let `𝔬` orient the unstable
manifolds, and suppose that no two critical points have Morse indices differing by more than two,
as for every Morse function on a surface. Then every trajectory space `L(x, y)` with
`ind y < ind x` has an integral fundamental class relative to its boundary, a class `μ x y` of
`H_{ind x - ind y - 1}(L(x, y), ∂L(x, y); ℤ)` generating the local homology at every unbroken
trajectory, and some twisting chain system with integral coefficients represents these classes and
counts the rigid trajectories with their signs: its `0`-chain from `x` to `y`, for
`ind x = ind y + 1`, gives every trajectory `u` its sign `ε(u)` for `𝔬`.

The classes are the relative fundamental classes of the orientations of Barraud, Damian, Humilière
and Oancea (their §5.2): by the signs of the trajectories in index difference one, and in index
difference two the orientation whose boundary orientation at a broken trajectory `u · v` is
`(-1) ^ (ind x - ind z) = -1` times the product orientation `ε(u) ε(v)` of its face, their relation
(5.11). The signed counts are the hypothesis under which the Barraud–Cornea cocycle acts in degree
zero as the integral Morse boundary
(`IsMorseSmale.classicalAction_barraudCorneaCocycle_m_eq_twistedMorseBoundaryMap`, in
`TauCeti.Geometry.Manifold.Morse.DG.Classical`). The analogue with coefficients in a ring whose
only unit is `1` is `IsMorseSmale.exists_isRepresenting_of_subsingleton_units`. -/
theorem exists_isRepresenting_of_morseOrientation [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex ℤ).homology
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
          (ι := hX.morseBrokenTrajectorySpaceComp hc)
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
        ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
          (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 1)
          (w : hX.morseBrokenTrajectorySpace c x y),
          NormalizedCubicalChain.zeroEquiv _ ℤ (S.chain x y 0) w =
            hX.trajectorySign (𝔬.chart x) (𝔬.chart y) (𝔬.orientation x) (𝔬.orientation y) hxy
              (h.morseBrokenTrajectorySpaceEquivSlice hf (hdense x y) hxy w) :=
  h.exists_isRepresenting_of_morseOrientation_compl_range hf hc hdense 𝔬 hind
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary (hX := hX) (c := c))

end Integral

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
