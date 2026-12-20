/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Chart
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Representing
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Centre
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Gluing

/-!
# The collar of the boundary of an index-two Latour cell

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a Morse–Smale adapted
pseudo-gradient, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between them. This file shows that the boundary `∂Ū(x)` of the Latour
cell of a critical point `x` of index `2` is collared in `Ū(x)`
(`IsMorseSmale.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two`), and deduces that
representing twisting and cell chain systems exist for every Morse function whose critical points
all have index at most two, as on a surface
(`IsMorseSmale.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting_of_le_two`).

By Brown's collaring theorem (`TauCeti.IsLocallyCollared.isCollared`) it suffices to collar the
compact boundary near each of its points. A point `w` of `∂Ū(x)` first breaks at some critical point
`z`: it is `a ⋆ b` for an unbroken trajectory `a` from `x` to `z` and a point `b` of the Latour cell
of `z` (`exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).
The index of `z` is `0` or `1`, and there are four kinds of point, each with its local collar.

* If `z` has index `0`, then `w` follows `a` and stops at `z`
  (`IsMorseSmale.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero`).
* If `z` has index `1` and `b` is the trivial half-trajectory at `z`, then `w` follows `a` and stops
  at `z` (`IsMorseSmale.exists_isCollar_morseLatourCellComp_morseLatourCellBase`).
* If `z` has index `1` and `b` is unbroken but does not stay at `z`, then `w` lies in the interior
  of the face at `z`, away from `z`
  (`exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_two_of_manifoldMorseIndex_eq_one`
  in `IsMorseSmale`).
* If `z` has index `1` and `b` is broken, then `b` breaks at a critical point `r` of index `0`
  and stops there, and `w` is a corner
  (`exists_isCollar_morseLatourCellComp_morseLatourCellComp_of_manifoldMorseIndex_eq_two` in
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
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have : CompactSpace (hX.morseLatourCellBoundary c x) :=
    isCompact_iff_compactSpace.1 (h.isClosed_morseLatourCellBoundary hc hf hdense x).isCompact
  -- Brown's theorem assembles the local collars at the points of the boundary.
  refine IsLocallyCollared.isCollared (isLocallyCollared_iff.2 fun w ↦ ?_) Subtype.val_injective
  -- The point `w` first breaks at a critical point `z`, of index `0` or `1`.
  obtain ⟨z, a, b, ha, hw⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc w.property
  obtain rfl : (⟨hX.morseLatourCellComp hc x z (a, b),
      hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense x z) _⟩ :
        hX.morseLatourCellBoundary c x) = w := Subtype.ext hw
  have hzx := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f z = 0 ∨
    manifoldMorseIndex 𝓘(ℝ, E) f z = 1) with hz | hz
  · -- `w` follows `a` and stops at the sink `z`.
    exact h.exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_zero hf hc hz
      (hdense x z) ha b
  by_cases hbB : b ∈ hX.morseLatourCellBoundary c z
  · -- `w` is a corner: `b` breaks at a critical point `r` of index `0` and stops there.
    obtain ⟨r, b', u, -, rfl⟩ :=
      hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hbB
    exact h.exists_isCollar_morseLatourCellComp_morseLatourCellComp_of_manifoldMorseIndex_eq_two
      hf hc hdense hx a b' u
  by_cases hbz : (b : M × (c ⁻¹' Iio (f z) → M)).1 = z
  · -- `w` follows `a` and stops at `z`: `b` is the trivial half-trajectory at `z`.
    obtain rfl : b = hX.morseLatourCellBase c z := Subtype.ext <| by
      rw [hX.coe_morseLatourCellBase]
      refine Prod.ext hbz (funext fun i ↦ ?_)
      rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hbB i, hbz]
      exact hX.upperLevelPoint_of_le i.property.le
    exact h.exists_isCollar_morseLatourCellComp_morseLatourCellBase hc hf hdense
      (fun hxz ↦ by rw [hxz] at hzx; omega) a ha
  · -- `w` lies in the interior of the face at `z`, away from `z`.
    exact
      exists_isCollar_morseLatourCellComp_of_manifoldMorseIndex_eq_two_of_manifoldMorseIndex_eq_one
        h hf hc hx hz (hdense x) a hbB hbz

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
              (fun x : criticalPoints 𝓘(ℝ, E) f ↦ hX.morseLatourCellBoundary c x) Γ ν :=
  h.exists_isRepresenting_and_exists_cellChainSystem_isRepresenting hf hc hdense k
    (fun x y ↦ by have := hind x; omega)
    (fun x hx ↦ h.nonempty_chartedSpace_morseLatourCellBoundary hf hc hdense (hind x)
      fun _ ↦ by omega)
    fun x hx ↦ (by have := hind x; omega : manifoldMorseIndex 𝓘(ℝ, E) f x = 1 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2).elim
      (fun h₁ ↦ h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_one hf hc h₁
        (hdense x))
      (fun h₂ ↦ h.isCollared_morseLatourCellBoundary_of_manifoldMorseIndex_eq_two hf hc hdense h₂)

end Representing

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
