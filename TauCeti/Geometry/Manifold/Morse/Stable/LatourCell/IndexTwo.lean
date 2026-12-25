/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Chart
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing

/-!
# Representing chain systems in index at most two

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. Suppose that all critical points have index at most two,
as on a surface. Then the boundary `∂Ū(x)` of the Latour cell of every critical point `x` is a
manifold of dimension `ind x - 1` (`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`),
and so, over a ring whose only unit is `1`, every representing twisting chain system carries a
representing cell chain system, and representing twisting and cell chain systems exist.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_cellChainSystem_isRepresenting_of_le_two`: a representing twisting chain system carries a
  representing cell chain system when every index is at most two.
* `exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`: representing twisting
  and cell chain systems exist when every index is at most two.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  are manifolds with corners, and their fundamental chains).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

-- The representing chain systems are stated for spaces and levels in the lowest universe.
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- **Representing cell chain systems in index at most two.** Suppose that every critical point has
Morse index at most two, as for every Morse function on a surface, and let `k` be a commutative ring
whose only unit is `1`, such as `ZMod 2`. Then every twisting chain system `S` on the trajectory
spaces representing their fundamental classes `μ x y` relative to the boundaries carries a cell
chain system representing the fundamental classes of the Latour cells relative to their boundaries:
the boundaries are manifolds of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`). -/
theorem exists_cellChainSystem_isRepresenting_of_le_two [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ 2)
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
  h.exists_cellChainSystem_isRepresenting_of_subsingleton_units hf hc hdense k hμ hS
    fun x _ ↦ h.nonempty_chartedSpace_morseLatourCellBoundary hf hc hdense (hind x)
      fun _ ↦ by omega

include h hf hc hdense in
/-- **Representing twisting and cell chain systems in index at most two.** Suppose that every
critical point has Morse index at most two, as for every Morse function on a surface, and let `k`
be a commutative ring whose only unit is `1`, such as `ZMod 2`. Then some twisting chain system on
the trajectory spaces represents their fundamental classes relative to the boundaries, and some cell
chain system over it represents the fundamental classes of the Latour cells relative to their
boundaries: the boundaries are manifolds of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`). -/
theorem exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two [Countable ι]
    [Fintype (criticalPoints 𝓘(ℝ, E) f)] (k : Type) [CommRing k] [Subsingleton kˣ]
    (hind : ∀ x : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x ≤ 2) :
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
  obtain ⟨μ, hμ, S, hS⟩ := h.exists_isRepresenting_of_subsingleton_units hf hc hdense k
    fun x y ↦ by have := hind x; omega
  exact ⟨μ, hμ, S, hS, h.exists_cellChainSystem_isRepresenting_of_le_two hf hc hdense k hind hμ hS⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
