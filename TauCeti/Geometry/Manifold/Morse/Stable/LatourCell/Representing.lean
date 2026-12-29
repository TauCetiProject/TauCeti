/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.ChainSystem.Coefficients
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.FundamentalChainSystem
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Coefficients
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Prod
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Fundamental classes of the Latour cells and representing cell chain systems

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record the broken half-trajectories on countably
many levels `c i` that avoid the critical values and are dense between them. The Latour cell
`Ū(x)` of a critical point `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is the compact
space of these records, and its boundary `∂Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`) is made of the half-trajectories that
break. The fibration comparison of the DG Morse complex
(`TauCeti.IsAdaptedPseudoGradient.morseFibrationComparison`) takes as input a cell chain system on
the Latour cells over a twisting chain system on the trajectory spaces: fundamental chains of the
cells relative to their boundaries, whose boundaries are the sums of the products of the chains of
the trajectory spaces with the chains of the smaller cells.

This file produces such cell chain systems from the charts of the boundaries of the cells: with
coefficients in a commutative ring `k` whose only unit is `1`, such as `ZMod 2`, and with integral
coefficients for oriented cells.

* The complement of `∂Ū(x)`, the unbroken half-trajectories, is a manifold of dimension `ind x`
  (`TauCeti.IsAdaptedPseudoGradient.nonempty_chartedSpace_compl_morseLatourCellBoundary`), and if
  `ind x = 0` the boundary is empty
  (`IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`), both in
  `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face`.
* The boundary `∂Ū(x)` is a manifold of dimension `ind x - 1`
  (`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`) and is collared
  (`IsMorseSmale.isCollared_morseLatourCellBoundary`), both in
  `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner`. So exactly one class of
  `H_{ind x}(Ū(x), ∂Ū(x); k)` generates the local homology at every unbroken half-trajectory
  (`TauCeti.IsFundamentalClassRel`): the mod `2` fundamental class of the cell relative to its
  boundary (`IsMorseSmale.existsUnique_isFundamentalClassRel_morseLatourCell`), by the fundamental
  class of a compact space relative to a collared subspace
  (`TauCeti.existsUnique_isFundamentalClassRel`).
* Given a twisting chain system on the trajectory spaces representing their fundamental classes,
  some cell chain system over it represents the fundamental classes of the cells
  (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`). The faces of the
  boundaries are those of `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face`, and the
  assembly is `TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`.
* **With integral coefficients** the fundamental classes are those of orientations `τ x` of the
  unbroken half-trajectories, and the local generators are no longer unique, so the faces must
  carry the right orientations. If along the interior of each face `L(x, y) × Ū(y)` the product of
  an orientation of the trajectory space and `τ y` is the boundary orientation of `τ x`
  (`TauCeti.HomologicalOrientation.boundary`), with no sign, then over every integral twisting
  chain system representing the relative fundamental classes of orientations of the trajectory
  spaces, some cell chain system represents the integral relative fundamental classes of the `τ x`,
  and so, after a change of coefficients, their images over every commutative ring
  (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_boundaryOrientation`). The assembly is
  `TauCeti.CellChainSystem.exists_isRepresenting_of_boundaryOrientation`. Over the integral
  twisting chain system of oriented trajectory spaces satisfying relation (5.11)
  (`IsMorseSmale.exists_isRepresenting_of_boundaryOrientation_compl_range`) this gives both chain
  systems together (in the namespace `IsMorseSmale`,
  `exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation`). Such
  orientations exist, and with them both chain systems over every commutative ring; the proof is in
  `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting`.

The statements in the namespace `IsMorseSmale` are in `TauCeti.IsAdaptedPseudoGradient`.

**Twisting chain systems extending to the Latour cells.** A twisting chain system `S` on the
trajectory spaces `L(x, y)` **extends to the Latour cells**
(`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`) when some cell chain system over `S`
represents fundamental classes of the Latour cells relative to their boundaries. The boundary of the
chain of `Ū(x)` is then the sum of the products of the chains of `S` on `L(x, y)` with the chains of
the smaller cells `Ū(y)`. This is the condition on `S` under which the DG Morse complex computes the
homology of the total space of a fibration, stated without a choice of the classes and of the cell
chains.

For a Morse–Smale pseudo-gradient and countably many levels which avoid the critical values and are
dense between them, when `1` is the only unit of the ring, as in `ZMod 2`, every `S` representing
the fundamental classes of the trajectory spaces
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses`) extends to the Latour cells
(`TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.extendsToLatourCells`). Over other
rings this fails (`TauCeti.Geometry.Manifold.Morse.DG.Circle.Extension`), because fundamental
classes can be chosen with the wrong signs. For the height function on the circle, with one maximum
`x` and one minimum `y`, the space `L(x, y)` has two points, and over `ℤ` a fundamental class gives
each of them a sign, `1` or `-1`, chosen freely. The cell `Ū(x)` is a closed interval with these two
points as its ends, so the boundary of a fundamental chain gives them opposite signs, and `S`
extends to the Latour cells only if its two signs are opposite. With equal signs the Morse complex
of the circle would have the differential `2` or `-2`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells`: some cell chain system over a given
  twisting chain system represents fundamental classes of the Latour cells.

## Main results

* `IsMorseSmale.existsUnique_isFundamentalClassRel_morseLatourCell`: over a commutative ring whose
  only unit is `1`, the Latour cell of `x` has exactly one fundamental class relative to its
  boundary, for levels `c` dense between `f x` and every lower critical value.
* `IsMorseSmale.isUnit_augment_of_isFundamentalClassRel_morseLatourCell`: a fundamental chain of
  the Latour cell of a critical point of index `0`, a point, has unit augmentation.
* `IsMorseSmale.augment_chain_eq_one_of_isRepresenting`: so a representing cell chain system has
  augmentation `1` in index `0` when `1` is the only unit.
* `IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`: representing cell
  chain systems over a representing twisting chain system.
* `IsMorseSmale.exists_cellChainSystem_isRepresenting_of_boundaryOrientation`: integral
  representing cell chain systems of oriented Latour cells over an integral representing twisting
  chain system, changed to any commutative ring.
* `exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation`, in
  `IsMorseSmale`: integral representing twisting and cell chain systems of oriented trajectory
  spaces and Latour cells, changed to any commutative ring.
* `TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells.mapRingHom`: extending to the Latour cells
  is preserved by change of coefficients, for a Morse–Smale pseudo-gradient and levels as above.
* `TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.extendsToLatourCells`: when `1`
  is the only unit, twisting chain systems representing the fundamental classes of the trajectory
  spaces extend to the Latour cells, for a Morse–Smale pseudo-gradient and levels as above.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 and Section 2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and Chapter 7
  (the fundamental chains of the Latour cells).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

noncomputable section

open CategoryTheory Set Topology Module
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

/-! ### Chain systems extending to the Latour cells -/

section ExtendsToLatourCells

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type u}
  (hX : IsAdaptedPseudoGradient f X) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type u} [CommRing k]

/-- A twisting chain system `S` on the compactified trajectory spaces of a Morse function
**extends to the Latour cells** if some cell chain system over `S` represents fundamental classes of
the Latour cells `Ū(x)` relative to their boundaries: chains of the cells which generate the local
homology at every unbroken half-trajectory, and whose boundaries are the sums of the products of the
chains of `S` with the chains of the smaller cells.

When `1` is the only unit of `k`, every chain system representing the fundamental classes of the
trajectory spaces has this property (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`RepresentsFundamentalClasses.extendsToLatourCells`). Over `ℤ` it says that the orientations of the
trajectory spaces come from orientations of the unstable manifolds. -/
def ExtendsToLatourCells (S : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k) :
    Prop :=
  ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
    (∀ x, IsFundamentalClassRel (ν x)) ∧
    ∃ Γ : CellChainSystem
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellComp hc) S,
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν

/-- A twisting chain system extends to the Latour cells when some cell chain system over it
represents a family of fundamental classes of the cells relative to their boundaries. -/
theorem extendsToLatourCells_iff {S : TwistingChainSystem
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
    (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (hX.morseBrokenTrajectorySpaceComp hc) k} :
    hX.ExtendsToLatourCells hc S ↔ ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  Iff.rfl

end ExtendsToLatourCells

namespace IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-! ### The fundamental class of a Latour cell -/

include hf in
/-- The charts of the unbroken half-trajectories, with the dimension `ind x` written as the degree
`(ind x : ℤ).toNat` of the cell chain systems. -/
private theorem nonempty_chartedSpace_toNat_compl_morseLatourCellBoundary
    (x : criticalPoints 𝓘(ℝ, E) f) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
      ↥(hX.morseLatourCellBoundary c x)ᶜ) := by
  rw [Int.toNat_natCast]
  exact hX.nonempty_chartedSpace_compl_morseLatourCellBoundary hf x

include h hf hc in
/-- The boundaries of the Latour cells, written as the complements of the unbroken
half-trajectories, are manifolds of dimension `ind x - 1`. -/
private theorem nonempty_chartedSpace_compl_range [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat))
      ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
        TopCat.of (hX.morseLatourCell c x)))ᶜ) := by
  rw [Subtype.range_coe, compl_compl]
  exact h.nonempty_chartedSpace_morseLatourCellBoundary hf hc hdense fun _ ↦ by omega

include h hf hc in
/-- **A fundamental chain of the Latour cell of a critical point of index `0` has unit
augmentation.** The Latour cell `Ū(x)` of a critical point `x` of index `0` is a single point, the
constant half-trajectory at `x`, and its boundary is empty. A chain `a` representing a fundamental
class of `Ū(x)` relative to its boundary, with coefficients in `k`, has a `0`-dimensional part of
unit augmentation. -/
theorem isUnit_augment_of_isFundamentalClassRel_morseLatourCell {k : Type} [CommRing k]
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0)
    {μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology 0}
    (hμ : IsFundamentalClassRel μ)
    {a : normalizedCubicalChainAlgebra (TopCat.of (hX.morseLatourCell c x)) k}
    (ha : IsRepresentingChain a μ) :
    IsUnit (NormalizedCubicalChain.augment _ k (a 0)) := by
  have hx' := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  have := hX.subsingleton_morseLatourCell_of_manifoldMorseIndex_eq_zero (c := c) hf hx' hx
  -- The cell is the constant half-trajectory `u` at `x`, which does not break.
  have hu : ((x : M), fun _ ↦ (x : M)) ∈ hX.morseLatourCell c x := by
    rw [hX.morseLatourCell_eq_singleton_of_manifoldMorseIndex_eq_zero hf hx' hx]
    exact mem_singleton _
  have hub : (⟨_, hu⟩ : hX.morseLatourCell c x) ∉ hX.morseLatourCellBoundary c x := by
    rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hc hf hx]
    exact notMem_empty _
  exact ha.isUnit_augment_of_isFundamentalClassRel hμ hub

include h hf hc in
/-- **A representing cell chain system has augmentation `1` in index `0`.** When `1` is the only
unit of the coefficients `k`, such as for `ZMod 2`, a cell chain system on the Latour cells
representing classes that are fundamental at the critical points of index `0` has, at every such
critical point, a chain of augmentation `1`. -/
theorem augment_chain_eq_one_of_isRepresenting [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type}
    [CommRing k] [Subsingleton kˣ]
    {S : TwistingChainSystem (fun x : criticalPoints 𝓘(ℝ, E) f ↦
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ)) (hX.morseBrokenTrajectorySpaceComp hc) k}
    {Γ : CellChainSystem (hX.morseLatourCellComp hc) S}
    {μ : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat}
    (hμ : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = 0 →
      IsFundamentalClassRel (μ x))
    (hΓ : CellChainSystem.IsRepresenting
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (fun x ↦ hX.morseLatourCellBoundary c x) Γ μ)
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    NormalizedCubicalChain.augment _ k (Γ.chain x 0) = 1 := by
  obtain ⟨ν, hμx, hΓx⟩ :=
    hΓ.exists_isFundamentalClassRel_isRepresentingChain_of_eq_zero (by simp [hx]) (hμ x hx)
  exact isUnit_iff_eq_one.1
    (h.isUnit_augment_of_isFundamentalClassRel_morseLatourCell hf hc hx hμx hΓx)

include h hf hc in
/-- In positive index the once-broken half-trajectories, which break at a critical point of
smaller index, are dense in the boundary of a Latour cell, written as the complement of the
unbroken half-trajectories. -/
private theorem dense_setOf_mem_range_morseLatourCellComp {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    Dense {a : ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
        TopCat.of (hX.morseLatourCell c x)))ᶜ | ∃ y : criticalPoints 𝓘(ℝ, E) f,
      0 ≤ (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      (a : hX.morseLatourCell c x) ∈ range fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
        ↥(hX.morseLatourCellBoundary c y)ᶜ ↦ hX.morseLatourCellComp hc x y (r.1, r.2)} := by
  rw [Subtype.range_coe, compl_compl]
  refine (h.dense_morseLatourCellFaceInterior hc hf hdense).mono fun w hw ↦ ?_
  obtain ⟨z, a, b, ha, hb, hw⟩ := (hX.mem_morseLatourCellFaceInterior hc).1 hw
  exact ⟨z, Int.natCast_nonneg _, Nat.cast_lt.2
    (h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property),
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), hw⟩⟩

omit h in
variable (hX) in
/-- The composition map takes values in the boundary of the Latour cell, written as the complement
of the unbroken half-trajectories. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp_mem_compl_range
    {x y : criticalPoints 𝓘(ℝ, E) f} (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (p : hX.morseBrokenTrajectorySpace c x y × hX.morseLatourCell c y) :
    hX.morseLatourCellComp hc x y p ∈
      (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ := by
  rw [compl_range_subtypeVal_compl]
  exact hX.morseLatourCellComp_mem_morseLatourCellBoundary hc hdense p

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense

/-- On pairs of an unbroken trajectory and an unbroken half-trajectory, the composition map is an
open embedding into the boundary of the Latour cell, written as the complement of the unbroken
half-trajectories. -/
theorem isOpenEmbedding_codRestrict_morseLatourCellComp [Countable ι]
    (x y : criticalPoints 𝓘(ℝ, E) f)
    (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
      (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ) :
    IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
        ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
      (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val) := by
  convert (Homeomorph.setCongr compl_range_subtypeVal_compl.symm).isOpenEmbedding.comp
    (h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense x y) using 1
  funext r
  exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _)

omit h hf hdense in
open MonoidalCategory in
/-- The composition map carries the boundary of the product of a trajectory space and a Latour
cell off the pairs of an unbroken trajectory and an unbroken half-trajectory. -/
private theorem mapsTo_codRestrict_morseLatourCellComp (x y : criticalPoints 𝓘(ℝ, E) f)
    (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
      (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))).fst ⊗
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseLatourCellBoundary c y)ᶜ → hX.morseLatourCell c y))ᶜ :
            Set (TopCat.of (hX.morseLatourCell c y)))).fst))
        ((hX.morseLatourCellComp hc x y).codRestrict _ hA))
      ((TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ → hX.morseBrokenTrajectorySpace c x y))ᶜ :
            Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))).prodSubspace
        (TopPair.ofSubset ((range (Subtype.val :
          ↥(hX.morseLatourCellBoundary c y)ᶜ → hX.morseLatourCell c y))ᶜ :
            Set (TopCat.of (hX.morseLatourCell c y)))))
      (Subtype.val ⁻¹' range fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
          ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
        hX.morseLatourCellComp hc x y (r.1.val, r.2.val))ᶜ := by
  rintro p hp ⟨r, hr⟩
  -- A point of the boundary of the product is not a pair of unbroken (half-)trajectories.
  obtain rfl : p = (r.1.val, r.2.val) :=
    (hX.injective_morseLatourCellComp hc x y)
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
  exact TopPair.mapsTo_prodSubspace_compl_range_prodMap hp ⟨r, rfl⟩

omit hdense in
/-- **The fundamental class of a Latour cell**, relative to any subset `B` equal to the boundary
written as the complement of the unbroken half-trajectories: the form of the boundary in
`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`, and the boundary itself. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq [Countable ι] (k : Type)
    [CommRing k] [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    {B : Set (TopCat.of (hX.morseLatourCell c x))}
    (hB : (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = B) :
    ∃! ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      IsFundamentalClassRel ν := by
  subst hB
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  obtain ⟨C⟩ := nonempty_chartedSpace_toNat_compl_morseLatourCellBoundary (hX := hX) (c := c) hf x
  refine TauCeti.existsUnique_isFundamentalClassRel k
    (E := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
    finrank_euclideanSpace_fin
    (h.isClosed_morseLatourCellBoundary hc hf hdense).isOpen_compl.isOpenEmbedding_subtypeVal
    (compl_compl _).symm ?_
  rw [Subtype.range_coe, compl_compl]
  exact h.isCollared_morseLatourCellBoundary hf hc hdense

omit hdense in
/-- **The fundamental class of a Latour cell relative to its boundary.** Let `k` be a commutative
ring whose only unit is `1`, such as `ZMod 2`, and `x` a critical point with Latour cell `Ū(x)`,
where the levels `c` are dense between `f x` and every lower critical value `f y` (`hdense`).
Then exactly one class of `H_{ind x}(Ū(x), ∂Ū(x); k)` is a fundamental class relative to the
boundary: its image in the local homology `H(Ū(x), Ū(x) ∖ {r}; k)` generates it at every unbroken
half-trajectory `r`. This is `TauCeti.existsUnique_isFundamentalClassRel` for the unbroken
half-trajectories, a manifold of dimension `ind x`. -/
theorem existsUnique_isFundamentalClassRel_morseLatourCell [Countable ι] (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    ∃! ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      IsFundamentalClassRel ν :=
  h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc k hdense
    (by rw [Subtype.range_coe, compl_compl])

/-! ### Representing cell chain systems -/

/-- **Representing cell chain systems on the Latour cells**, for any families of subsets `A` and `B`
equal to the boundaries of the trajectory spaces and of the cells, written as the complements of the
unbroken (half-)trajectories, the form in which
`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units` produces them. -/
private theorem exists_cellChainSystem_isRepresenting_compl_range [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    {A : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y))}
    (hA : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
        TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ = A x y)
    {B : ∀ x : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseLatourCell c x))}
    (hB : ∀ x : criticalPoints 𝓘(ℝ, E) f, (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = B x)
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        IsFundamentalClassRel (μ x y))
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ) :
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) B Γ ν := by
  classical
  obtain ⟨rfl, rfl⟩ := And.intro (funext₂ hA) (funext hB)
  -- The inclusions of the unbroken trajectories and half-trajectories, and their charts.
  let o (x y : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y) := Subtype.val
  let j (x : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x) := Subtype.val
  have hjB (x : criticalPoints 𝓘(ℝ, E) f) : (range (j x))ᶜ = hX.morseLatourCellBoundary c x := by
    rw [Subtype.range_coe, compl_compl]
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f) :=
    (h.nonempty_chartedSpace_compl_range hf hc x (hdense x)).some
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦ h.compactSpace_morseLatourCell hf
    (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  choose ν hν using fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc k (hdense x) rfl).exists
  refine ⟨ν, hν, CellChainSystem.exists_isRepresenting_of_subsingleton_units
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) (o := o) (j := j)
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y (Nat.cast_lt.1 hyx))) hS
    (fun x ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
    (fun _ _ ↦ finrank_euclideanSpace_fin)
    (fun x _ ↦ by rw [hjB x]; exact h.isCollared_morseLatourCellBoundary hf hc (hdense x))
    (fun x _ ↦ (isFundamentalClassRel_compl_range_iff _).1 (hν x))
    (fun x y z a b d ↦ hX.morseLatourCellComp_assoc hc x y z a b d)
    (fun x y _ _ p ↦ hX.morseLatourCellComp_mem_compl_range hc (hdense x y) p)
    (fun x y _ _ ↦ h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense x y _)
    (fun x _ ↦ h.dense_setOf_mem_range_morseLatourCellComp hf hc (hdense x))
    (fun x y y' _ _ hy ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseLatourCellComp_image hc hdense hy)
    (fun x y _ _ ↦ mapsTo_codRestrict_morseLatourCellComp hc x y _)⟩

/-- **Representing cell chain systems on the Latour cells.** Let `k` be a commutative ring whose
only unit is `1`, such as `ZMod 2`, and let `S` be a twisting chain system on the trajectory spaces
representing their fundamental classes relative to the boundaries `μ x y`. Then every Latour cell
has a fundamental class `ν x` relative to its boundary, and some cell chain system over `S`
represents these classes: its chains are fundamental chains of the cells relative to their
boundaries, whose boundaries are the sums of the products of the chains of `S` with the chains of
the smaller cells (Barraud–Damian–Humilière–Oancea, Chapter 7, the existence of the representing
chains of the Latour cells). -/
theorem exists_cellChainSystem_isRepresenting_of_subsingleton_units [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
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
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ) :
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  h.exists_cellChainSystem_isRepresenting_compl_range hf hc hdense k
    (fun _ _ ↦ by rw [Subtype.range_coe, compl_compl])
    (fun _ ↦ by rw [Subtype.range_coe, compl_compl])
    hμ hS

/-- **Representing chain systems extend to the Latour cells when `1` is the only unit** of the
coefficients `k`, such as for `ZMod 2`: the packaged form
`TauCeti.IsAdaptedPseudoGradient.ExtendsToLatourCells` of
`exists_cellChainSystem_isRepresenting_of_subsingleton_units`. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.RepresentsFundamentalClasses.extendsToLatourCells
    [Countable ι] [Fintype (criticalPoints 𝓘(ℝ, E) f)] {k : Type} [CommRing k] [Subsingleton kˣ]
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.RepresentsFundamentalClasses hc S) : hX.ExtendsToLatourCells hc S :=
  let ⟨_, hμ, hSμ⟩ := (hX.representsFundamentalClasses_iff hc).1 hS
  h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hSμ

/-! ### Integral representing cell chain systems -/

section Integral

variable [Countable ι] [Fintype (criticalPoints 𝓘(ℝ, E) f)]
  {F G : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Type}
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
  (o : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
    (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x →
    HomologicalOrientation ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ (F x y)
      ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
  {D B : criticalPoints 𝓘(ℝ, E) f → Type}
  [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)] [∀ x, FiniteDimensional ℝ (D x)]
  [∀ x : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (D x) ↥(hX.morseLatourCellBoundary c x)ᶜ]
  (hD : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    finrank ℝ (D x) = (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)
  [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)] [∀ x, FiniteDimensional ℝ (B x)]
  [∀ x : criticalPoints 𝓘(ℝ, E) f, ChartedSpace (B x) ↥(range (Subtype.val :
    ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ]
  (hB : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
    finrank ℝ (B x) = ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat)
  (τ : ∀ x : criticalPoints 𝓘(ℝ, E) f,
    HomologicalOrientation ↥(hX.morseLatourCellBoundary c x)ᶜ (D x)
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat)

include hB in
/-- **Integral representing cell chain systems of oriented Latour cells**, with the boundaries of
the trajectory spaces and of the cells written as the complements of the unbroken
(half-)trajectories, the form in which
`TauCeti.CellChainSystem.exists_isRepresenting_of_boundaryOrientation` produces them: over any
twisting chain system `S` with integral coefficients representing the relative fundamental classes
of the orientations `o` of the trajectory spaces, some cell chain system represents the relative
fundamental classes of the orientations `τ` of the cells. -/
private theorem exists_cellChainSystem_isRepresenting_of_boundaryOrientation_compl_range
    (horL : haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
        h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
          (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
            ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
          (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ × ↥(hX.morseLatourCellBoundary c y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x y hyx r.1).val ⊗ₜ (τ y r.2).val))) =
        ((τ x).boundary (F := B x) (hD x)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseLatourCellBoundary hf hc (hdense x))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)
            (by omega)
            ((hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))).val)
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
              h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
        else 0)) :
    haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
      h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃ Γ : CellChainSystem
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellComp hc) S,
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (fun x ↦ (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
          TopCat.of (hX.morseLatourCell c x)))ᶜ) Γ
        (fun x ↦ (τ x).cubicalFundamentalClassRel (hD x)
          (IsOpen.isOpenEmbedding_subtypeVal
            (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
          (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
          ((compl_range_subtypeVal_compl (α := TopCat.of (hX.morseLatourCell c x))
            (s := hX.morseLatourCellBoundary c x)).symm ▸
            h.isCollared_morseLatourCellBoundary hf hc (hdense x))) := by
  -- This is `CellChainSystem.exists_isRepresenting_of_boundaryOrientation` over `S`, whose face
  -- condition is `horL` with the boundary presented by its own inclusion.
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  have hoB (x y : criticalPoints 𝓘(ℝ, E) f) :=
    compl_range_subtypeVal_compl (α := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (s := hX.morseBrokenTrajectorySpaceBoundary c x y)
  have hjB (x : criticalPoints 𝓘(ℝ, E) f) :=
    compl_range_subtypeVal_compl (α := TopCat.of (hX.morseLatourCell c x))
      (s := hX.morseLatourCellBoundary c x)
  refine CellChainSystem.exists_isRepresenting_of_boundaryOrientation
    (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseBrokenTrajectorySpace c x y)
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCell c x)
    (ind := fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
    (o := fun _ _ ↦ Subtype.val) (j := fun _ ↦ Subtype.val) (F := F) (G := D) (E := B)
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl) hF
    (fun x y _ ↦ (hoB x y).symm ▸
      h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y) o
    (fun x y hyx ↦ dite_eq_left hyx) hS
    (fun x ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
    (fun x _ ↦ hD x) (fun x hx ↦ hB x (by omega))
    (fun x _ ↦ (hjB x).symm ▸ h.isCollared_morseLatourCellBoundary hf hc (hdense x))
    (fun x _ ↦ τ x) (fun _ _ ↦ rfl)
    (fun x y z a b d ↦ hX.morseLatourCellComp_assoc hc x y z a b d)
    (fun x y _ _ p ↦ hX.morseLatourCellComp_mem_compl_range hc (hdense x y) p)
    (fun x y _ _ ↦ h.isOpenEmbedding_codRestrict_morseLatourCellComp hf hc hdense x y _)
    (fun x _ ↦ h.dense_setOf_mem_range_morseLatourCellComp hf hc (hdense x))
    (fun x y y' _ _ hy ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseLatourCellComp_image hc hdense hy)
    (fun x y _ _ ↦ mapsTo_codRestrict_morseLatourCellComp hc x y _) fun x y _ hyx r ↦ ?_
  rw [HomologicalOrientation.boundary_congr _ _ _ (by rw [Subtype.range_coe, Subtype.range_coe])
    (h.isCollared_morseLatourCellBoundary hf hc (hdense x))]
  exact horL x y hyx (hX.morseLatourCellComp_mem_compl_range hc (hdense x y)) _ r

/-- The change of coefficients along `ℤ →+* R` of an integral cell chain system `Γ` representing the
relative fundamental classes of orientations `τ` of the Latour cells, for any family of subsets `A`
equal to the boundaries of the cells written as the complements of the unbroken half-trajectories,
the form in which `exists_cellChainSystem_isRepresenting_of_boundaryOrientation_compl_range`
produces `Γ`. -/
private theorem exists_cellChainSystem_isRepresenting_mapRingHom_of_compl_range_eq
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) ℤ}
    {Γ : CellChainSystem
      (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellComp hc) S}
    (hΓ : haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
        h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
      CellChainSystem.IsRepresenting
        (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
        (fun x ↦ (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
          TopCat.of (hX.morseLatourCell c x)))ᶜ) Γ
        (fun x ↦ (τ x).cubicalFundamentalClassRel (hD x)
          (IsOpen.isOpenEmbedding_subtypeVal
            (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
          (by rw [Subtype.range_coe (s := (range _)ᶜ), compl_compl])
          ((compl_range_subtypeVal_compl (α := TopCat.of (hX.morseLatourCell c x))
            (s := hX.morseLatourCellBoundary c x)).symm ▸
            h.isCollared_morseLatourCellBoundary hf hc (hdense x))))
    (R : Type) [CommRing R]
    {A : ∀ x : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseLatourCell c x))}
    (hA : ∀ x : criticalPoints 𝓘(ℝ, E) f, (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = A x) :
    haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
      h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (A x)).cubicalChainComplex R).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x : criticalPoints 𝓘(ℝ, E) f,
        ν x = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
              fun _ hp ↦ (hA x).subset hp)) _).hom
            ((τ x).cubicalFundamentalClassRel (hD x)
              (IsOpen.isOpenEmbedding_subtypeVal
                (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseLatourCellBoundary hf hc (hdense x))))) ∧
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ' : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) (S.mapRingHom (Int.castRingHom R)),
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) A Γ' ν := by
  obtain rfl := funext hA
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦
    h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  refine ⟨_, fun x ↦ ?_, fun x ↦ ?_, Γ.mapRingHom (Int.castRingHom R), hΓ.mapRingHom _⟩
  · exact congrArg _ (HomologicalOrientation.homologyMap_ofSubsetMap_id_cubicalFundamentalClassRel
      _ _ _ _ _ _ _ _).symm
  · have hj := (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl
    exact IsFundamentalClassRel.cubicalHomologyMapRingHom (hD x) hj.isOpenEmbedding_subtypeVal
      (fun _ ↦ not_not.1) _
      (HomologicalOrientation.isFundamentalClassRel_cubicalFundamentalClassRel _ _ _ _ _)

include hB in
/-- **Integral representing cell chain systems of oriented Latour cells**, over every commutative
ring (Barraud–Damian–Humilière–Oancea, Chapter 7, given the structure of the boundaries and the
orientations). Let `S` be a twisting chain system with integral coefficients representing the
relative fundamental classes of orientations `o` of the unbroken trajectories, read with the
boundaries written as the complements of the unbroken trajectories, as the chain systems of
`exists_isRepresenting_of_boundaryOrientation_compl_range` do. Suppose that:

* the unbroken half-trajectories `Ū(x) ∖ ∂Ū(x)` of every Latour cell, a manifold of dimension
  `ind x` charted on `D x`, carry an orientation `τ x`;
* when `0 < ind x`, the boundary `∂Ū(x)` is a topological manifold of dimension `ind x - 1`,
  charted on `B x` when written as the complement of the unbroken half-trajectories;
* on every face the product orientation is the boundary orientation: at each pair `r` of an
  unbroken trajectory from `x` to `y` and an unbroken half-trajectory leaving `y`, the product of
  the orientations `o x y` and `τ y`, carried into `∂Ū(x)` by concatenation, is the boundary
  orientation of `τ x` (`TauCeti.HomologicalOrientation.boundary`).

Then, for every commutative ring `R`, every Latour cell `Ū(x)` has a class `ν x` of
`H_{ind x}(Ū(x), ∂Ū(x); R)`, the image of the integral relative fundamental class of `τ x`
(`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`) under `ℤ →+* R`. It is a fundamental
class relative to the boundary, and some cell chain system over the change of coefficients of `S`
along `ℤ →+* R` represents these classes: its chains are fundamental chains of the cells relative
to their boundaries, whose boundaries are the sums of the products of the chains of `S` with the
chains of the smaller cells. This is the integral form of
`exists_cellChainSystem_isRepresenting_of_subsingleton_units`. -/
theorem exists_cellChainSystem_isRepresenting_of_boundaryOrientation
    (horL : haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
        h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
          (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
            ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
          (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ × ↥(hX.morseLatourCellBoundary c y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x y hyx r.1).val ⊗ₜ (τ y r.2).val))) =
        ((τ x).boundary (F := B x) (hD x)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseLatourCellBoundary hf hc (hdense x))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)
            (by omega)
            ((hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))).val)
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
              h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
        else 0))
    (R : Type) [CommRing R] :
    haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
      h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
          (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x : criticalPoints 𝓘(ℝ, E) f,
        ν x = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
              (by rw [Subtype.range_coe, compl_compl]; exact fun _ ↦ id))) _).hom
            ((τ x).cubicalFundamentalClassRel (hD x)
              (IsOpen.isOpenEmbedding_subtypeVal
                (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseLatourCellBoundary hf hc (hdense x))))) ∧
      (∀ x, IsFundamentalClassRel (ν x)) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) (S.mapRingHom (Int.castRingHom R)),
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  have ⟨_, hΓ⟩ := h.exists_cellChainSystem_isRepresenting_of_boundaryOrientation_compl_range hf hc
    hdense hF o hD hB τ horL hS
  h.exists_cellChainSystem_isRepresenting_mapRingHom_of_compl_range_eq hf hc hdense hD τ hΓ R
    fun _ ↦ compl_range_subtypeVal_compl

include hG hB in
/-- **Integral representing chain systems of the oriented trajectory spaces and Latour cells**, in
every index and over every commutative ring (Barraud–Damian–Humilière–Oancea, Proposition 5.2.6
and Chapter 7, given the structure of the boundaries and the orientations). Let `X` satisfy the
Morse–Smale condition and record broken (half-)trajectories on countably many levels that avoid
the critical values and are dense between them. Suppose that the trajectory spaces satisfy the
hypotheses of `exists_isRepresenting_of_boundaryOrientation`, with orientations `o` of their
unbroken trajectories satisfying relation (5.11), and that:

* the unbroken half-trajectories `Ū(x) ∖ ∂Ū(x)` of every Latour cell, a manifold of dimension
  `ind x` charted on `D x`, carry an orientation `τ x`;
* when `0 < ind x`, the boundary `∂Ū(x)` is a topological manifold of dimension `ind x - 1`,
  charted on `B x` when written as the complement of the unbroken half-trajectories;
* on every face the product orientation is the boundary orientation: at each pair `r` of an
  unbroken trajectory from `x` to `y` and an unbroken half-trajectory leaving `y`, the product of
  the orientations `o x y` and `τ y`, carried into `∂Ū(x)` by concatenation, is the boundary
  orientation of `τ x` (`TauCeti.HomologicalOrientation.boundary`).

Then, for every commutative ring `R`, the trajectory spaces carry the classes `μ x y` and the
twisting chain system `S` of `exists_isRepresenting_of_boundaryOrientation`, and every Latour cell
`Ū(x)` has a class `ν x` of `H_{ind x}(Ū(x), ∂Ū(x); R)`, the image of the integral relative
fundamental class of `τ x` (`TauCeti.HomologicalOrientation.cubicalFundamentalClassRel`) under
`ℤ →+* R`. It is a fundamental class relative to the boundary, and some cell chain system over `S`
represents these classes: its chains are fundamental chains of the cells relative to their
boundaries, whose boundaries are the sums of the products of the chains of `S` with the chains of
the smaller cells. The cell chain system is that of
`exists_cellChainSystem_isRepresenting_of_boundaryOrientation` over the integral twisting chain
system of `exists_isRepresenting_of_boundaryOrientation_compl_range`. -/
theorem exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_boundaryOrientation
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
            (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f z - 1).toNat +
              ((manifoldMorseIndex 𝓘(ℝ, E) f z : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
            (by omega)
            ((hX.morseBrokenTrajectorySpaceComp hc x z y).codRestrict _ hA
              (r.1.val, r.2.val))).val)
    (horL : haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
        h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
      ∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x)
        (hA : ∀ p, hX.morseLatourCellComp hc x y p ∈
          (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ → hX.morseLatourCell c x))ᶜ)
        (hφ : IsOpenEmbedding fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
            ↥(hX.morseLatourCellBoundary c y)ᶜ ↦
          (hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))
        (r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ × ↥(hX.morseLatourCellBoundary c y)ᶜ),
        (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r
            (((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)).hom
          (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge _
            (localHomologyCross {r.1} {r.2} _ _ ((o x y hyx r.1).val ⊗ₜ (τ y r.2).val))) =
        ((τ x).boundary (F := B x) (hD x)
            (IsOpen.isOpenEmbedding_subtypeVal
              (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
            (by rw [Subtype.range_coe, Subtype.range_coe])
            (h.isCollared_morseLatourCellBoundary hf hc (hdense x))
            (m := ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) -
                manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat +
              (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ).toNat)
            (by omega)
            ((hX.morseLatourCellComp hc x y).codRestrict _ hA (r.1.val, r.2.val))).val)
    (R : Type) [CommRing R] :
    haveI := h.compactSpace_morseBrokenTrajectorySpace hf hc
    haveI := fun x : criticalPoints 𝓘(ℝ, E) f ↦
      h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
    ∃ μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
          (hX.morseBrokenTrajectorySpaceBoundary c x y)).cubicalChainComplex R).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat,
      (∀ (x y : criticalPoints 𝓘(ℝ, E) f)
        (hyx : (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x),
        μ x y = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
          ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
            (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
              (by rw [Subtype.range_coe, compl_compl]; exact fun _ ↦ id))) _).hom
            ((o x y hyx).cubicalFundamentalClassRel (hF x y hyx)
              (IsOpen.isOpenEmbedding_subtypeVal
                (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
              (by rw [Subtype.range_coe, Subtype.range_coe])
              (h.isCollared_morseBrokenTrajectorySpaceBoundary hf hc hdense x y)))) ∧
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
        ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
            ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
              (hX.morseLatourCellBoundary c x)).cubicalChainComplex R).homology
              (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
          (∀ x : criticalPoints 𝓘(ℝ, E) f,
            ν x = TopPair.cubicalHomologyMapRingHom _ (Int.castRingHom R) _
              ((HomologicalComplex.homologyMap (TopPair.cubicalChainComplexMap ℤ
                (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
                  (by rw [Subtype.range_coe, compl_compl]; exact fun _ ↦ id))) _).hom
                ((τ x).cubicalFundamentalClassRel (hD x)
                  (IsOpen.isOpenEmbedding_subtypeVal
                    (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl)
                  (by rw [Subtype.range_coe, Subtype.range_coe])
                  (h.isCollared_morseLatourCellBoundary hf hc (hdense x))))) ∧
          (∀ x, IsFundamentalClassRel (ν x)) ∧
          ∃ Γ : CellChainSystem
              (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
              (hX.morseLatourCellComp hc) S,
            CellChainSystem.IsRepresenting
              (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
              (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν := by
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc
  obtain ⟨S, hS⟩ := h.exists_isRepresenting_of_boundaryOrientation_compl_range hf hc hdense hF hG
    o hor
  have hΓ := h.exists_cellChainSystem_isRepresenting_of_boundaryOrientation hf hc hdense hF o
    hD hB τ horL hS R
  exact (h.exists_isRepresenting_mapRingHom_of_boundaryOrientation hf hc hdense hF o hS R).imp
    fun μ hμ ↦ ⟨hμ.1, hμ.2.1, _, hμ.2.2, hΓ⟩

end Integral

end IsMorseSmale

/-- **Extending to the Latour cells is preserved by change of coefficients.** For a Morse–Smale
pseudo-gradient and countably many levels which avoid the critical values and are dense between
them, if a twisting chain system `S` over `k` extends to the Latour cells, then so does its change
of coefficients along every ring homomorphism `φ : k →+* k'`: the images of the cell chains
represent the images of the fundamental classes, which are again fundamental classes. -/
theorem ExtendsToLatourCells.mapRingHom.{u}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {ι : Type u} [Countable ι] {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
    {hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x} [Fintype (criticalPoints 𝓘(ℝ, E) f)]
    {k k' : Type u} [CommRing k] [CommRing k'] {S : TwistingChainSystem
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : hX.ExtendsToLatourCells hc S) (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (φ : k →+* k') : hX.ExtendsToLatourCells hc (S.mapRingHom φ) := by
  obtain ⟨ν, hν, Γ, hΓ⟩ := (hX.extendsToLatourCells_iff hc).1 hS
  refine (hX.extendsToLatourCells_iff hc).2
    ⟨_, fun x ↦ ?_, Γ.mapRingHom φ, hΓ.mapRingHom φ⟩
  -- The unbroken half-trajectories are open in the cell and charted on `ℝ^(ind x)`, here in the
  -- universe of the cell.
  obtain ⟨C⟩ := hX.nonempty_chartedSpace_compl_morseLatourCellBoundary (c := c) hf x
  let := ChartedSpace.ofFinrankEq (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (E' := EuclideanSpace ℝ (ULift.{u} (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))))
    ↥(hX.morseLatourCellBoundary c x)ᶜ
    (by rw [finrank_euclideanSpace_ulift_fin, finrank_euclideanSpace_fin])
  exact (hν x).cubicalHomologyMapRingHom
    ((finrank_euclideanSpace_ulift_fin _).trans (Int.toNat_natCast _).symm)
    (h.isClosed_morseLatourCellBoundary hc hf (hdense x)).isOpen_compl.isOpenEmbedding_subtypeVal
    (by rw [Subtype.range_coe]) φ

end IsAdaptedPseudoGradient

end TauCeti
