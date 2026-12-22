/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Chart
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Shorten

/-!
# The collar of the boundary of an index-two Latour cell

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. This file shows that the boundary `∂Ū(x)` of the Latour
cell of a critical point `x` of index `2` is collared in `Ū(x)`
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`), and deduces that
every representing twisting chain system carries a representing cell chain system when all critical
points have index at most two, as on a surface
(`IsMorseSmale.exists_cellChainSystem_isRepresenting_of_le_two`), so that representing twisting and
cell chain systems then exist
(`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`).

By Brown's collaring theorem it suffices to collar the compact boundary near each of its points,
and by the shortening of half-trajectories only the points `a ⋆ t` that run along a broken
trajectory `a` from `x` to a critical point `z`, broken at least once, and stop at `z` need a local
collar (`IsMorseSmale.isCollared_morseLatourCellBoundary_of_isLocallyCollaredAt`). In index `2`
such an `a` breaks exactly once, at a critical point of index `1`, and `z` has index `0`, so
`a ⋆ t` is a corner over a sink, with its local collar
(`isLocallyCollaredAt_morseLatourCellComp_of_mem_morseBrokenTrajectorySpaceFaceInterior` in
`IsMorseSmale`).

The boundaries of the Latour cells of index `1` are collared already
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`), so for a Morse
function with all indices at most two every boundary is collared, and the existence theorem for
representing chain systems over a ring whose only unit is `1`
(`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting`) applies with no
further hypothesis.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`: the boundary of an index-two
  Latour cell is collared.
* `exists_cellChainSystem_isRepresenting_of_le_two`: a representing twisting chain system carries a
  representing cell chain system when every index is at most two.
* `exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`: representing twisting
  and cell chain systems exist when every index is at most two.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  are manifolds with corners, and their fundamental chains).
* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (the collaring theorem).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

section Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))

include h hf hc hdense in
/-- **The boundary of an index-two Latour cell is collared.** Under the Morse–Smale condition, for
levels avoiding the critical values and dense between them, the boundary `∂Ū(x)` of the Latour cell
of a critical point `x` of index `2` has a collar: an open embedding `∂Ū(x) × [0, 1) → Ū(x)` which
is the inclusion at depth `0`. This is the collar hypothesis of
`TauCeti.CellChainSystem.exists_isRepresenting_of_subsingleton_units` for the critical points of
index `2`. -/
theorem isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two [Countable ι]
    {x : criticalPoints 𝓘(ℝ, E) f} (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 2) :
    IsCollared (Subtype.val : hX.morseLatourCellBoundary c x → hX.morseLatourCell c x) := by
  refine h.isCollared_morseLatourCellBoundary_of_isLocallyCollaredAt hf hc hdense fun z a ha ↦ ?_
  -- The broken trajectory `a` breaks first at a critical point `z'`, of index `1`.
  obtain ⟨z', a₁, a₂, ha₁, rfl⟩ :=
    hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha
  have hz'x := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a₁.property
  have hzz' := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a₂.property
  -- So `a₂` does not break again, and `a` is a once-broken trajectory into the sink `z`.
  have ha₂ : a₂ ∉ hX.morseBrokenTrajectorySpaceBoundary c z' z := fun ha₂ ↦ by
    obtain ⟨z'', b₁, b₂, -, -⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc ha₂
    have := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b₁.property
    have := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b₂.property
    omega
  exact h.isLocallyCollaredAt_morseLatourCellComp_of_mem_morseBrokenTrajectorySpaceFaceInterior hf
    hc hdense (by omega) (a := ⟨_, ha⟩)
    ((hX.mem_morseBrokenTrajectorySpaceFaceInterior hc).2 ⟨z', a₁, a₂, ha₁, ha₂, rfl⟩) _

end Collar

/-! ### Representing chain systems in index at most two -/

section Representing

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
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`), collared in index one
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`) and in index two
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`). -/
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
    (fun x _ ↦ h.nonempty_chartedSpace_morseLatourCellBoundary hf hc hdense (hind x)
      fun _ ↦ by omega)
    fun x hx ↦ (by have := hind x; omega : manifoldMorseIndex 𝓘(ℝ, E) f x = 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2).elim
      (fun h₁ ↦ h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc h₁
        (hdense x))
      (fun h₂ ↦ h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two hf hc hdense h₂)

include h hf hc hdense in
/-- **Representing twisting and cell chain systems in index at most two.** Suppose that every
critical point has Morse index at most two, as for every Morse function on a surface, and let `k`
be a commutative ring whose only unit is `1`, such as `ZMod 2`. Then some twisting chain system on
the trajectory spaces represents their fundamental classes relative to the boundaries, and some cell
chain system over it represents the fundamental classes of the Latour cells relative to their
boundaries: the boundaries are manifolds of dimension `ind x - 1`
(`IsMorseSmale.nonempty_chartedSpace_morseLatourCellBoundary`), collared in index one
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one`) and in index two
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`). -/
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

end Representing

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
