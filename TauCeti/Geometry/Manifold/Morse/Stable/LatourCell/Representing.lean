/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Representing
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass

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

* The complement of `∂Ū(x)`, the unbroken half-trajectories, is a copy of the unstable manifold of
  `x`, so it is a manifold of dimension `ind x`
  (`TauCeti.IsAdaptedPseudoGradient.nonempty_chartedSpace_compl_morseLatourCellBoundary`).
* If `ind x = 0`, no half-trajectory leaving `x` breaks, since the Morse index drops at every break
  (`IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`).
* So when `∂Ū(x)` is collared, which is automatic in index `0`, exactly one class of
  `H_{ind x}(Ū(x), ∂Ū(x); k)` generates the local homology at every unbroken half-trajectory: the
  mod `2` fundamental class of the cell relative to its boundary
  (`IsMorseSmale.existsUnique_isLatourCellFundamentalClassRel`), by the fundamental class of a
  compact space with collared boundary
  (`TauCeti.existsUnique_span_localHomologyRestriction_range_eq_top`).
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

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.IsLatourCellFundamentalClassRel`: a class of
  `H_{ind x}(Ū(x), ∂Ū(x); k)` generating the local homology at every unbroken half-trajectory.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.nonempty_chartedSpace_compl_morseLatourCellBoundary`: the
  unbroken half-trajectories form a manifold of dimension `ind x`.
* `IsMorseSmale.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero`: a cell of index
  `0` has empty boundary.
* `IsMorseSmale.existsUnique_isLatourCellFundamentalClassRel`: a Latour cell with collared boundary
  has exactly one fundamental class relative to its boundary.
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

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}

/-! ### The fundamental class of a Latour cell -/

section FundamentalClassRel

variable (hX : IsAdaptedPseudoGradient f X) (c : ι → ℝ)

/-- A class `ν` of `H_{ind x}(Ū(x), ∂Ū(x); k)` is a **fundamental class of the Latour cell relative
to its boundary** when its image in the local homology `H(Ū(x), Ū(x) ∖ {r}; k)` generates it at
every unbroken half-trajectory `r`. With coefficients in a commutative ring whose only unit is `1`,
such as `ZMod 2`, there is exactly one when the boundary is collared
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.existsUnique_isLatourCellFundamentalClassRel`). -/
def IsLatourCellFundamentalClassRel (k : Type) [CommRing k] {x : criticalPoints 𝓘(ℝ, E) f}
    (ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat) : Prop :=
  ∀ r (hr : r ∉ hX.morseLatourCellBoundary c x),
    (k ∙ (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
        (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) _).hom
      ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)) = ⊤

/-- Unfolding `IsLatourCellFundamentalClassRel`: the image of `ν` generates the local homology at
every unbroken half-trajectory. -/
theorem isLatourCellFundamentalClassRel_iff (k : Type) [CommRing k]
    {x : criticalPoints 𝓘(ℝ, E) f}
    (ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
      (hX.morseLatourCellBoundary c x)).cubicalChainComplex k).homology
      (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat) :
    hX.IsLatourCellFundamentalClassRel c k ν ↔
      ∀ r (hr : r ∉ hX.morseLatourCellBoundary c x),
        (k ∙ (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
            (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) _).hom
          ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)) = ⊤ :=
  Iff.rfl

variable {hX c}

/-- **The unbroken half-trajectories form a manifold of dimension `ind x`.** The complement of the
boundary of the Latour cell of a critical point `x` of a Morse function is a copy of the unstable
manifold of `x` (`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_compl_morseLatourCellBoundary`),
which is a manifold of dimension the Morse index of `x`
(`TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_isManifold`). -/
theorem nonempty_chartedSpace_compl_morseLatourCellBoundary (hf : IsMorse 𝓘(ℝ, E) f)
    (x : criticalPoints 𝓘(ℝ, E) f) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
      ↥(hX.morseLatourCellBoundary c x)ᶜ) := by
  obtain ⟨L, hL, C, -⟩ :=
    hX.exists_unstableSet_isManifold hf (mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property)
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) (x : M)
  -- Change the model of the unstable manifold from `L` to `ℝⁿ`, and carry its charts to the
  -- unbroken half-trajectories.
  let := C
  have hdL : finrank ℝ L =
      finrank ℝ (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) := by
    rw [finrank_euclideanSpace_fin, hL]
  let : ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) L :=
    (ContinuousLinearEquiv.ofFinrankEq hdL).toHomeomorph.symm.chartedSpace
  let := ChartedSpace.comp (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) L
    (hX.flow.unstableSet (x : M))
  exact ⟨Φ.symm.chartedSpace⟩

end FundamentalClassRel

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- The boundary of `Ū(x)` is the complement of the range of the inclusion of the unbroken
half-trajectories. -/
private theorem compl_range_subtypeVal_compl_morseLatourCellBoundary (x : M) :
    (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x)))ᶜ = hX.morseLatourCellBoundary c x := by
  rw [Subtype.range_coe, compl_compl]

include h hf hc in
/-- **A Latour cell of index zero has empty boundary.** Every broken half-trajectory leaving `x`
first breaks at a critical point of smaller Morse index, and there is none below index `0`. -/
theorem morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
    hX.morseLatourCellBoundary c x = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨z, a, -, -, -⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  have := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  omega

include h hf hc in
/-- The Latour cells are compact, as subspaces of `TopCat`. -/
private theorem compactSpace_morseLatourCell [Countable ι] (x : criticalPoints 𝓘(ℝ, E) f) :
    CompactSpace (TopCat.of (hX.morseLatourCell c x)) :=
  isCompact_iff_compactSpace.1 <| h.isCompact_morseLatourCell hf
    (fun i y hy hy' ↦ hc i ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hy'⟩ hy.symm) x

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
  rw [compl_range_subtypeVal_compl_morseLatourCellBoundary]
  rcases Nat.eq_zero_or_pos (manifoldMorseIndex 𝓘(ℝ, E) f x) with hx | hx
  · have : IsEmpty (hX.morseLatourCellBoundary c x) := by
      rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hf hc hx]
      infer_instance
    exact ⟨ChartedSpace.empty _ _⟩
  · have hn : ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - 1).toNat =
        manifoldMorseIndex 𝓘(ℝ, E) f x - 1 := by omega
    exact hn ▸ hch x hx

variable (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- In positive index the once-broken half-trajectories, which break at a critical point of
smaller index, are dense in the boundary of a Latour cell. -/
private theorem dense_setOf_mem_range_morseLatourCellComp (x : criticalPoints 𝓘(ℝ, E) f) :
    Dense {a : ↥(hX.morseLatourCellBoundary c x) | ∃ y : criticalPoints 𝓘(ℝ, E) f,
      0 ≤ (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x ∧
      (a : hX.morseLatourCell c x) ∈ range fun r : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ ×
        ↥(hX.morseLatourCellBoundary c y)ᶜ ↦ hX.morseLatourCellComp hc x y (r.1, r.2)} := by
  refine (h.dense_morseLatourCellFaceInterior hc hf hdense x).mono fun w hw ↦ ?_
  obtain ⟨z, a, b, ha, hb, hw⟩ := (hX.mem_morseLatourCellFaceInterior hc).1 hw
  exact ⟨z, Int.natCast_nonneg _, Nat.cast_lt.2
    (h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property),
    ⟨(⟨a, ha⟩, ⟨b, hb⟩), hw⟩⟩

include h hf hc hdense

/-- **The fundamental class of a Latour cell with collared boundary**, with the boundary written as
the complement of the unbroken half-trajectories. With coefficients in a ring whose only unit is
`1`, exactly one class of `H_{ind x}(Ū(x), ∂Ū(x); k)` generates the local homology at every unbroken
half-trajectory. -/
private theorem existsUnique_span_localHomologyRestriction_eq_top [Countable ι] (k : Type)
    [CommRing k] [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃! ν : ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
          TopCat.of (hX.morseLatourCell c x)))ᶜ).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      ∀ r, (k ∙ localHomologyRestriction (ModuleCat.of k k)
        (singleton_subset_iff.2 (mem_range_self r)) _
        ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)) = ⊤ := by
  have : CompactSpace (hX.morseLatourCell c x) := h.compactSpace_morseLatourCell hf hc x
  -- In index `0` the boundary is empty, hence collared.
  have hcol' : IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) →
      hX.morseLatourCell c x) := by
    rcases Nat.eq_zero_or_pos (manifoldMorseIndex 𝓘(ℝ, E) f x) with hx | hx
    · have : IsEmpty (hX.morseLatourCellBoundary c x) := by
        rw [h.morseLatourCellBoundary_eq_empty_of_manifoldMorseIndex_eq_zero hf hc hx]
        infer_instance
      exact isCollared_iff.2 ⟨fun x ↦ isEmptyElim x.1, IsOpenEmbedding.of_isEmpty _,
        fun x ↦ isEmptyElim x⟩
    · exact hcol hx
  obtain ⟨C⟩ := hX.nonempty_chartedSpace_compl_morseLatourCellBoundary (c := c) hf x
  -- The degrees of the cell chain systems are integers.
  have hn : (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat = manifoldMorseIndex 𝓘(ℝ, E) f x :=
    Int.toNat_natCast _
  let : ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
      ↥(hX.morseLatourCellBoundary c x)ᶜ := hn ▸ C
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_span_localHomologyRestriction_range_eq_top
    (E := EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat))
    finrank_euclideanSpace_fin
    (IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl)
    (by simp only [Subtype.range_coe]) k hcol'
  refine ⟨(TopPair.singularCubicalHomologyIso k _ _).hom.hom γ, fun r ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [ModuleCat.inv_hom_apply]
    exact hγ r
  · rw [← huniq _ hν, ModuleCat.hom_inv_apply]

/-- **The fundamental class of a Latour cell relative to its boundary.** Let `k` be a commutative
ring whose only unit is `1`, such as `ZMod 2`, and `x` a critical point whose Latour cell `Ū(x)` has
collared boundary when the Morse index of `x` is positive; in index `0` the boundary is empty.
Then exactly one class of `H_{ind x}(Ū(x), ∂Ū(x); k)` generates the local homology
`H(Ū(x), Ū(x) ∖ {r}; k)` at every unbroken half-trajectory `r`. -/
theorem existsUnique_isLatourCellFundamentalClassRel [Countable ι] (k : Type) [CommRing k]
    [Subsingleton kˣ] {x : criticalPoints 𝓘(ℝ, E) f}
    (hcol : 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃! ν, hX.IsLatourCellFundamentalClassRel c k (x := x) ν := by
  -- Write the boundary as the complement of the unbroken half-trajectories, the form of
  -- `existsUnique_span_localHomologyRestriction_eq_top`.
  suffices H : ∀ (B : Set (TopCat.of (hX.morseLatourCell c x)))
      (_ : (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
        TopCat.of (hX.morseLatourCell c x)))ᶜ = B),
      ∃! ν : ((TopPair.ofSubset B).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      ∀ r (hr : r ∉ B), (k ∙ (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
          (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) _).hom
        ((TopPair.singularCubicalHomologyIso k _ _).inv.hom ν)) = ⊤ from
    H _ (compl_range_subtypeVal_compl_morseLatourCellBoundary (x : M))
  rintro B rfl
  refine (existsUnique_congr fun ν ↦ ⟨fun hν r hr ↦ ?_, fun hν r ↦ ?_⟩).1
    (h.existsUnique_span_localHomologyRestriction_eq_top hf hc hdense k hcol)
  · -- A half-trajectory outside the complement of the unbroken ones is unbroken.
    obtain ⟨r, rfl⟩ := not_not.1 hr
    have := hν r
    rwa [localHomologyRestriction_def] at this
  · rw [localHomologyRestriction_def]
    exact hν _ (not_not.2 (mem_range_self r))

/-! ### Representing cell chain systems -/

/-- **Representing cell chain systems on the Latour cells**, with the boundaries of the trajectory
spaces and of the cells written as the complements of the unbroken (half-)trajectories, the form in
which `TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units` produces them. -/
private theorem exists_cellChainSystem_isRepresenting_compl_range [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    {μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ).cubicalChainComplex k).homology
        ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat}
    (hμ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
      (manifoldMorseIndex 𝓘(ℝ, E) f y : ℤ) < manifoldMorseIndex 𝓘(ℝ, E) f x → ∀ r,
        (k ∙ localHomologyRestriction (ModuleCat.of k k)
          (singleton_subset_iff.2 (mem_range_self r)) _
          ((TopPair.singularCubicalHomologyIso k _ _).inv.hom (μ x y))) = ⊤)
    {S : TwistingChainSystem
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ))
      (hX.morseBrokenTrajectorySpaceComp hc) k}
    (hS : TwistingChainSystem.IsRepresenting
      (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseBrokenTrajectorySpace c x y))
      (ι := hX.morseBrokenTrajectorySpaceComp hc)
      (fun x y : criticalPoints 𝓘(ℝ, E) f ↦ (range (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) S μ)
    (hch : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x - 1)))
        ↥(hX.morseLatourCellBoundary c x)))
    (hcol : ∀ x : criticalPoints 𝓘(ℝ, E) f, 0 < manifoldMorseIndex 𝓘(ℝ, E) f x →
      IsCollared (Subtype.val : ↥(hX.morseLatourCellBoundary c x) → hX.morseLatourCell c x)) :
    ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
      ((TopPair.ofSubset (X := TopCat.of (hX.morseLatourCell c x))
        (range (Subtype.val : ↥(hX.morseLatourCellBoundary c x)ᶜ →
          TopCat.of (hX.morseLatourCell c x)))ᶜ).cubicalChainComplex k).homology
        (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
      (∀ x r, (k ∙ localHomologyRestriction (ModuleCat.of k k)
        (singleton_subset_iff.2 (mem_range_self r)) _
        ((TopPair.singularCubicalHomologyIso k _ _).inv.hom (ν x))) = ⊤) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (range (Subtype.val :
            ↥(hX.morseLatourCellBoundary c x)ᶜ → TopCat.of (hX.morseLatourCell c x)))ᶜ) Γ ν := by
  classical
  -- The inclusions of the unbroken trajectories and half-trajectories, and their charts.
  let o (x y : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
      TopCat.of (hX.morseBrokenTrajectorySpace c x y) := Subtype.val
  let j (x : criticalPoints 𝓘(ℝ, E) f) : ↥(hX.morseLatourCellBoundary c x)ᶜ →
      TopCat.of (hX.morseLatourCell c x) := Subtype.val
  have hjB (x : criticalPoints 𝓘(ℝ, E) f) :=
    compl_range_subtypeVal_compl_morseLatourCellBoundary (hX := hX) (c := c) (x : M)
  let (x y : criticalPoints 𝓘(ℝ, E) f) : ChartedSpace (EuclideanSpace ℝ
      (Fin ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat))
      ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ :=
    (h.nonempty_chartedSpace_compl_morseBrokenTrajectorySpaceBoundary hf hc hdense
      fun _ ↦ by omega).some
  let (x : criticalPoints 𝓘(ℝ, E) f) := (h.nonempty_chartedSpace_compl_range hf hc hch x).some
  choose ν hν using fun x : criticalPoints 𝓘(ℝ, E) f ↦
    (h.existsUnique_span_localHomologyRestriction_eq_top hf hc hdense k (hcol x)).exists
  have := h.compactSpace_morseLatourCell hf hc
  refine ⟨ν, hν, CellChainSystem.exists_isRepresenting_of_subsingleton_units
    (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) (o := o) (j := j)
    (fun x y ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense x y).isOpen_compl)
    (fun _ _ _ ↦ finrank_euclideanSpace_fin) hμ hS
    (fun x ↦ IsOpen.isOpenEmbedding_subtypeVal
      (h.isClosed_morseLatourCellBoundary hc hf hdense x).isOpen_compl)
    (fun _ _ ↦ finrank_euclideanSpace_fin)
    (fun x hx ↦ by rw [hjB x]; exact hcol x (by omega)) (fun x _ ↦ hν x)
    (fun x y z a b d ↦ hX.morseLatourCellComp_assoc hc x y z a b d)
    (fun x y _ _ p ↦ (hjB x).symm ▸
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x y) p)
    (fun x y _ _ ↦ by
      convert (Homeomorph.setCongr (hjB x).symm).isOpenEmbedding.comp
        (h.isOpenEmbedding_morseLatourCellComp_compl_prod_compl hc hf hdense x y) using 1
      funext r
      exact Subtype.ext (ContinuousMap.coe_codRestrict_apply _ _ _ _))
    (fun x _ ↦ ?_)
    (fun x y y' _ _ hy ↦ by
      rw [hX.range_morseLatourCellComp_compl_prod_compl hc]
      exact hX.disjoint_range_morseLatourCellComp_image hc hdense hy)
    (fun x y _ _ p hp ⟨r, hr⟩ ↦ ?_)⟩
  · rw [hjB x]
    exact h.dense_setOf_mem_range_morseLatourCellComp hf hc hdense x
  · -- A point of the boundary of the product is not a pair of unbroken (half-)trajectories.
    obtain rfl : p = ((r.1 : hX.morseBrokenTrajectorySpace c x y),
        (r.2 : hX.morseLatourCell c y)) :=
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
        hX.IsFundamentalClassRel c k (μ x y))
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
      (∀ x, hX.IsLatourCellFundamentalClassRel c k (ν x)) ∧
      ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
        CellChainSystem.IsRepresenting
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν := by
  -- Write the boundaries as the complements of the unbroken (half-)trajectories, the form of
  -- `exists_cellChainSystem_isRepresenting_compl_range`.
  suffices H : ∀ (A : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        Set (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
      (_ : (fun x y : criticalPoints 𝓘(ℝ, E) f ↦ (range (Subtype.val :
        ↥(hX.morseBrokenTrajectorySpaceBoundary c x y)ᶜ →
          TopCat.of (hX.morseBrokenTrajectorySpace c x y)))ᶜ) = A)
      (B : ∀ x : criticalPoints 𝓘(ℝ, E) f, Set (TopCat.of (hX.morseLatourCell c x)))
      (_ : (fun x : criticalPoints 𝓘(ℝ, E) f ↦ (range (Subtype.val :
        ↥(hX.morseLatourCellBoundary c x)ᶜ → TopCat.of (hX.morseLatourCell c x)))ᶜ) = B)
      (μ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        ((TopPair.ofSubset (A x y)).cubicalChainComplex k).homology
          ((manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ) - manifoldMorseIndex 𝓘(ℝ, E) f y - 1).toNat)
      (_ : ∀ x y : criticalPoints 𝓘(ℝ, E) f,
        manifoldMorseIndex 𝓘(ℝ, E) f y < manifoldMorseIndex 𝓘(ℝ, E) f x →
        ∀ r (hr : r ∉ A x y), (k ∙ (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseBrokenTrajectorySpace c x y)))
            (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) _).hom
          ((TopPair.singularCubicalHomologyIso k _ _).inv.hom (μ x y))) = ⊤)
      (_ : TwistingChainSystem.IsRepresenting
        (M := fun x y : criticalPoints 𝓘(ℝ, E) f ↦
          TopCat.of (hX.morseBrokenTrajectorySpace c x y))
        (ι := hX.morseBrokenTrajectorySpaceComp hc) A S μ),
      ∃ ν : ∀ x : criticalPoints 𝓘(ℝ, E) f,
          ((TopPair.ofSubset (B x)).cubicalChainComplex k).homology
            (manifoldMorseIndex 𝓘(ℝ, E) f x : ℤ).toNat,
        (∀ x r (hr : r ∉ B x), (k ∙ (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of (hX.morseLatourCell c x)))
            (subset_compl_singleton_iff.2 hr)) (ModuleCat.of k k) _).hom
          ((TopPair.singularCubicalHomologyIso k _ _).inv.hom (ν x))) = ⊤) ∧
        ∃ Γ : CellChainSystem
          (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x))
          (hX.morseLatourCellComp hc) S,
          CellChainSystem.IsRepresenting
            (U := fun x : criticalPoints 𝓘(ℝ, E) f ↦ TopCat.of (hX.morseLatourCell c x)) B Γ ν from
    H _ (funext₂ fun x y ↦ by rw [Subtype.range_coe, compl_compl]) _
      (funext fun x ↦ compl_range_subtypeVal_compl_morseLatourCellBoundary (x : M)) μ
      (fun x y hyx ↦ (isFundamentalClassRel_iff hX c k _).1 (hμ x y hyx)) hS |>.imp
      fun ν hν ↦ ⟨fun x ↦ (isLatourCellFundamentalClassRel_iff hX c k _).2 (hν.1 x), hν.2⟩
  rintro A rfl B rfl μ hμ hS
  obtain ⟨ν, hν, Γ, hΓ⟩ := h.exists_cellChainSystem_isRepresenting_compl_range hf hc hdense k
    (μ := μ) (fun x y hyx r ↦ by
      have := hμ x y (Nat.cast_lt.1 hyx) r (not_not.2 (mem_range_self r))
      rwa [localHomologyRestriction_def]) hS hch hcol
  refine ⟨ν, fun x r hr ↦ ?_, Γ, hΓ⟩
  obtain ⟨r, rfl⟩ := not_not.1 hr
  have := hν x r
  rwa [localHomologyRestriction_def] at this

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
          hX.IsFundamentalClassRel c k (μ x y)) ∧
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
          (∀ x, hX.IsLatourCellFundamentalClassRel c k (ν x)) ∧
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
