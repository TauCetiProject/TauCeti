/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.TotallyDisconnected
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Collar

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

This file produces such cell chain systems with coefficients in a commutative ring `k` whose only
unit is `1`, such as `ZMod 2`, from the charts and collars of the boundaries of the cells.

* The complement of `∂Ū(x)`, the unbroken half-trajectories, is a manifold of dimension `ind x`
  (`TauCeti.IsAdaptedPseudoGradient.nonempty_chartedSpace_compl_morseLatourCellBoundary`), and if
  `ind x = 0` the boundary is empty
  (`IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`), both in
  `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face`.
* So when `∂Ū(x)` is collared, which is automatic in index `0`, exactly one class of
  `H_{ind x}(Ū(x), ∂Ū(x); k)` generates the local homology at every unbroken half-trajectory
  (`TauCeti.IsFundamentalClassRel`): the mod `2` fundamental class of the cell relative to its
  boundary (`IsMorseSmale.existsUnique_isFundamentalClassRel_morseLatourCell`), by the fundamental
  class of a compact space relative to a collared subspace
  (`TauCeti.existsUnique_isFundamentalClassRel`).
* Given a twisting chain system on the trajectory spaces representing their fundamental classes,
  and charts of dimension `ind x - 1` and collars on the boundaries `∂Ū(x)` of the cells of
  positive index, some cell chain system over it represents the fundamental classes of the cells
  (`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`). The faces of the
  boundaries are those of `TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face`, and the
  assembly is `TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`.
* When no two critical points have Morse indices differing by more than two, as for every Morse
  function on a surface, the twisting chain system exists
  (`IsMorseSmale.exists_isRepresenting_of_subsingleton_units`), and the charts and collars of the
  boundaries of the cells give both chain systems together
  (`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`).

The statements in the namespace `IsMorseSmale` are in `TauCeti.IsAdaptedPseudoGradient`.

## Main results

* `IsMorseSmale.existsUnique_isFundamentalClassRel_morseLatourCell`: a Latour cell with collared
  boundary has exactly one fundamental class relative to its boundary.
* `IsMorseSmale.isUnit_augment_of_isFundamentalClassRel_morseLatourCell`: a fundamental chain of
  the Latour cell of a critical point of index `0`, a point, has unit augmentation.
* `CellChainSystem.IsRepresenting.exists_isFundamentalClassRel_isRepresentingChain_of_eq_zero`:
  in index `0`, a representing cell chain system represents a degree-`0` fundamental class.
* `IsMorseSmale.augment_chain_eq_one_of_isRepresenting`: so a representing cell chain system has
  augmentation `1` in index `0` when `1` is the only unit.
* `IsMorseSmale.exists_cellChainSystem_isRepresenting_of_subsingleton_units`: representing cell
  chain systems over a representing twisting chain system.
* `IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`: both chain
  systems in index differences at most two.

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

universe u

namespace TauCeti

/-- **The class of a representing cell chain system in index `0`.** If a cell chain system `C`
represents classes `ν x` of `H_{ind x}(U x, B x)` and `ind x = 0`, the class `ν x` is a class of
`H_0(U x, B x)`; when it is a fundamental class, so is this degree-`0` class, and the chain of `x`
represents it. -/
theorem CellChainSystem.IsRepresenting.exists_isFundamentalClassRel_isRepresentingChain_of_eq_zero
    {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*} [∀ x y, TopologicalSpace (M x y)]
    {ι : ∀ x y z, C(M x y × M y z, M x z)} {U : P → TopCat.{u}} {κ : ∀ x y, C(M x y × U y, U x)}
    {k : Type u} [CommRing k] {S : TwistingChainSystem ind ι k} {B : ∀ x, Set (U x)}
    {C : CellChainSystem κ S}
    {ν : ∀ x, ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology (ind x).toNat}
    (hC : C.IsRepresenting B ν) {x : P} (hx : ind x = 0) (hν : IsFundamentalClassRel (ν x)) :
    ∃ μ : ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology 0,
      IsFundamentalClassRel μ ∧ IsRepresentingChain (C.chain x) μ := by
  have hCx := (CellChainSystem.isRepresenting_iff C ν).1 hC x hx.ge
  -- The class has degree `(ind x).toNat = 0`.
  generalize ν x = ν' at hCx hν
  generalize hn : (ind x).toNat = n at ν' hCx hν
  obtain rfl : n = 0 := by omega
  exact ⟨ν', hν, hCx⟩

namespace IsAdaptedPseudoGradient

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
half-trajectories, are manifolds of dimension `ind x - 1` when the boundaries of the cells of
positive index are; in index `0` the boundary is empty. -/
private theorem nonempty_chartedSpace_compl_range
    (hch : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - 1)))
        ↥(hX.morseLatourCellBoundary c x)))
    (x : criticalPoints 𝓘(ℝ, E) f) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat))
      ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
        TopCat.of (hX.morseLatourCell c x)))ᶜ) := by
  rw [Subtype.range_coe, compl_compl]
  rcases Nat.eq_zero_or_pos (manifoldMorseIndex 𝓘(ℝ, E) f x) with hx | hx
  · have := h.isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero hc hf hx
    exact ⟨ChartedSpace.empty _ _⟩
  · have hn : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat =
        manifoldMorseIndex 𝓘(ℝ, E) f x - 1 := by omega
    exact hn ▸ hch x hx

include h hf hc in
/-- In index `0` the boundary of a Latour cell is empty, hence collared. -/
private theorem isCollared_morseLatourCellBoundary {x : criticalPoints 𝓘(ℝ, E) f}
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x) := by
  rcases Nat.eq_zero_or_pos (manifoldMorseIndex 𝓘(ℝ, E) f x) with hx | hx
  · have := h.isEmpty_morseLatourCellBoundary_of_manifoldMorseIndex_eq_zero hc hf hx
    exact isCollared_of_isEmpty _
  · exact hcol hx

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

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- In positive index the once-broken half-trajectories, which break at a critical point of
smaller index, are dense in the boundary of a Latour cell, written as the complement of the
unbroken half-trajectories. -/
private theorem dense_setOf_mem_range_morseLatourCellComp (x : criticalPoints 𝓘(ℝ, E) f) :
    Dense {a : ↥(range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
        TopCat.of (hX.morseLatourCell c x)))ᶜ | ∃ y : criticalPoints 𝓘(ℝ, E) f,
      0 ≤ (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      (a : hX.morseLatourCell c x) ∈ range fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
        ↥(hX.morseLatourCellBoundary c y)ᶜ ↦ hX.morseLatourCellComp hc x y (r.1, r.2)} := by
  rw [Subtype.range_coe, compl_compl]
  refine (h.dense_morseLatourCellFaceInterior hc hf hdense x).mono fun w hw ↦ ?_
  obtain ⟨z, a, b, ha, hb, hw⟩ := (hX.mem_morseLatourCellFaceInterior hc).1 hw
  exact ⟨z, Int.natCast_nonneg _, Nat.cast_lt.2
    (h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property),
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), hw⟩⟩

include h hf hc hdense

/-- **The fundamental class of a Latour cell**, relative to any subset `B` equal to the boundary
written as the complement of the unbroken half-trajectories: the form of the boundary in
`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units`, and the boundary itself. -/
private theorem existsUnique_isFundamentalClassRel_of_compl_range_eq [Countable ι] (k : Type)
    [CommRing k] [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    {B : Set (TopCat.of (hX.morseLatourCell c x))}
    (hB : (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = B)
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃! ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      IsFundamentalClassRel ν := by
  subst hB
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  obtain ⟨C⟩ := nonempty_chartedSpace_toNat_compl_morseLatourCellBoundary (hX := hX) (c := c) hf x
  refine TauCeti.existsUnique_isFundamentalClassRel k
    (E := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
    finrank_euclideanSpace_fin
    (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl.isOpenEmbedding_subtypeVal
    (compl_compl _).symm ?_
  rw [Subtype.range_coe, compl_compl]
  exact h.isCollared_morseLatourCellBoundary hf hc hcol

/-- **The fundamental class of a Latour cell relative to its boundary.** Let `k` be a commutative
ring whose only unit is `1`, such as `ZMod 2`, and `x` a critical point whose Latour cell `Ū(x)` has
collared boundary when the Morse index of `x` is positive; in index `0` the boundary is empty.
Then exactly one class of `H_{ind x}(Ū(x), ∂Ū(x); k)` is a fundamental class relative to the
boundary: its image in the local homology `H(Ū(x), Ū(x) ∖ {r}; k)` generates it at every unbroken
half-trajectory `r`. This is `TauCeti.existsUnique_isFundamentalClassRel` for the unbroken
half-trajectories, a manifold of dimension `ind x`. -/
theorem existsUnique_isFundamentalClassRel_morseLatourCell [Countable ι] (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃! ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      IsFundamentalClassRel ν :=
  h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k
    (by rw [Subtype.range_coe, compl_compl]) hcol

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
      (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ)
    (hch : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - 1)))
        ↥(hX.morseLatourCellBoundary c x)))
    (hcol : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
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
  let (x : criticalPoints 𝓘(ℝ, E) f) := (h.nonempty_chartedSpace_compl_range hf hc hch x).some
  have := fun x : criticalPoints 𝓘(ℝ, E) f ↦ h.compactSpace_morseLatourCell hf
    (mfderiv_ne_zero_of_apply_eq hc) (x : M)
  choose ν hν using fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (h.existsUnique_isFundamentalClassRel_of_compl_range_eq hf hc hdense k rfl (hcol x)).exists
  refine ⟨ν, hν, CellChainSystem.exists_isRepresenting_of_subsingleton_units
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) (o := o) (j := j)
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin)
    (fun x y hyx ↦ (isFundamentalClassRel_compl_range_iff _).1 (hμ x y (Nat.cast_lt.1 hyx))) hS
    (fun x ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl)
    (fun _ _ ↦ finrank_euclideanSpace_fin)
    (fun x hx ↦ by rw [hjB x]; exact hcol x (by omega))
    (fun x _ ↦ (isFundamentalClassRel_compl_range_iff _).1 (hν x))
    (fun x y z a b d ↦ hX.morseLatourCellComp_assoc hc x y z a b d)
    (fun x y _ _ p ↦ (hjB x).symm ▸
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x y) p)
    (fun x y _ _ ↦ by
      convert (Homeomorph.setCongr (hjB x).symm).isOpenEmbedding.comp
        (h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense x y) using 1
      funext r
      exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _))
    (fun x _ ↦ h.dense_setOf_mem_range_morseLatourCellComp hf hc hdense x)
    (fun x y y' _ _ hy ↦ by
      rw [Set.range_restrict_prod]
      exact hX.disjoint_range_morseLatourCellComp_image hc hdense hy)
    (fun x y _ _ p hp ⟨r, hr⟩ ↦ ?_)⟩
  -- A point of the boundary of the product is not a pair of unbroken (half-)trajectories.
  obtain rfl : p = (o x y r.1, j y r.2) :=
    (hX.injective_morseLatourCellComp hc x y)
      ((ContinuousMap.coe_codRestrict_apply _ _ _ _).symm.trans hr.symm)
  rcases hp with hp | hp
  · exact (TopPair.range_ofSubset_map (B := (range (o x y))ᶜ) ▸ hp) (mem_range_self r.1)
  · exact (TopPair.range_ofSubset_map (B := (range (j y))ᶜ) ▸ hp) (mem_range_self r.2)

/-- **Representing cell chain systems on the Latour cells.** Let `k` be a commutative ring whose
only unit is `1`, such as `ZMod 2`, and let `S` be a twisting chain system on the trajectory spaces
representing their fundamental classes relative to the boundaries `μ x y`, as the chain systems of
`exists_isRepresenting_of_subsingleton_units` do. Suppose that the boundary `∂Ū(x)` of the Latour
cell of every critical point `x` of positive Morse index is collared in `Ū(x)` and is a topological
manifold of dimension `ind x - 1`. Then every Latour cell has a fundamental class `ν x` relative to
its boundary, and some cell chain system over `S` represents these classes: its chains are
fundamental chains of the cells relative to their boundaries, whose boundaries are the sums of the
products of the chains of `S` with the chains of the smaller cells (Barraud–Damian–Humilière–Oancea,
Chapter 7, the existence of the representing chains of the Latour cells). -/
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
      (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ)
    (hch : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - 1)))
        ↥(hX.morseLatourCellBoundary c x)))
    (hcol : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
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
    hμ hS hch hcol

/-- **Representing twisting and cell chain systems in index differences at most two.** Suppose
that no two critical points have Morse indices differing by more than two, as for every Morse
function on a surface, and let `k` be a commutative ring whose only unit is `1`, such as `ZMod 2`.
If the boundary `∂Ū(x)` of the Latour cell of every critical point `x` of positive Morse index is
collared and is a topological manifold of dimension `ind x - 1`, then some twisting chain system on
the trajectory spaces represents their fundamental classes relative to the boundaries, and some
cell chain system over it represents the fundamental classes of the Latour cells relative to their
boundaries. -/
theorem exists_isRepresenting_and_exists_cellChainSystem_isRepresenting [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f x ≤ manifoldMorseIndex 𝓘(ℝ, E) f y + 2)
    (hch : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - 1)))
        ↥(hX.morseLatourCellBoundary c x)))
    (hcol : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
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
          (fun x y ↦ hX.morseBrokenTrajectorySpaceBoundary c x y) S μ ∧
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
              (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν := by
  obtain ⟨μ, hμ, S, hS⟩ := h.exists_isRepresenting_of_subsingleton_units hf hc hdense k hind
  exact ⟨μ, hμ, S, hS,
    h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hS hch hcol⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
