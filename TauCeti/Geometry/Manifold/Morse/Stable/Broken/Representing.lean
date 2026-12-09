/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected
import TauCeti.Data.Set.Prod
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

The same argument works in every index difference once the boundary is collared, in particular when
it is empty: a trajectory space with no broken trajectory has a unique fundamental class
(`IsMorseSmale.existsUnique_isFundamentalClassRel_of_eq_empty`), the mod `2` fundamental class of a
closed manifold when `k = ZMod 2`.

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
* `existsUnique_isFundamentalClassRel_of_eq_empty`: in every index difference, a trajectory space
  with empty boundary has a unique fundamental class.
* `isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: in index difference one, a chain representing
  a fundamental class gives every rigid trajectory a unit coefficient.
* `zeroEquiv_chain_apply_eq_one_of_isRepresenting`: with coefficients in a ring whose only unit is
  `1`, a chain system representing the fundamental classes gives every rigid trajectory the
  coefficient `1`.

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

/-- **The boundary is collared in index differences one and two.** In index difference one it is
empty, and in index difference two this is
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseBrokenTrajectorySpaceBoundary`. -/
private theorem isCollared_morseBrokenTrajectorySpaceBoundary_of_le [Countable ι]
    {x y : criticalPoints 𝓘(ℝ, E) f}
    (hyx : manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hxy : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2) :
    IsCollared (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y) →
      hX.morseBrokenTrajectorySpace c x y) := by
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f y + 2) with h₁ | h₂
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le_add_one hf h₁
  · exact h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc (hdense x y) h₂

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
    (by rwa [compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary])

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
      h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k rfl hyx
        (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense hyx hxy)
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
  have hjB := compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary (hX := hX) (c := c)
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
    (fun x y _ ↦ (hjB x y).symm ▸
      h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense (by omega) (hind x y))
    (fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y (Nat.cast_lt.1 hyx)))
    (fun x w z y a b d ↦ hX.morseBrokenTrajectorySpaceComp_assoc hc x w z y a b d)
    (fun x z y _ _ p ↦ (hjB x y).symm ▸
      hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc hdense x z y p)
    (fun x z y _ _ ↦ by
      convert (Homeomorph.setCongr (hjB x y).symm).isOpenEmbedding.comp
        (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense x z y)
        using 1
      funext r
      exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _))
    (fun x y _ ↦ h.dense_setOf_mem_range_morseBrokenTrajectorySpaceComp hf hc (hind x y))
    (fun x z z' y _ _ hz ↦ by
      rw [Set.range_restrict_prod]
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
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary x y) hyx
    (h.isCollared_morseBrokenTrajectorySpaceBoundary_of_le hf hc hdense hyx hxy)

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
  exact h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k
    (compl_range_subtypeVal_compl_morseBrokenTrajectorySpaceBoundary x y) hyx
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

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
