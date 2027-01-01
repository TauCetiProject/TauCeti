/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Retraction
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Corner
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face

/-!
# Latour cells are contractible

Let `X` be a Morse–Smale adapted pseudo-gradient of a Morse function `f` on a compact manifold. The
Latour cell `Ū(x)` of a critical point `x` records the broken half-trajectories leaving `x` on
countably many levels `c i`. When the levels avoid the critical values and are dense between `f x`
and every lower critical value, it is the compactification of the unstable manifold of `x` by broken
half-trajectories. Its unbroken half-trajectories form a copy of the unstable manifold, a
Euclidean space (`TauCeti.IsAdaptedPseudoGradient.contractibleSpace_compl_morseLatourCellBoundary`),
and its boundary, the broken ones, is collared
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCollared_morseLatourCellBoundary`). Pushing the
cell off its boundary along the collar is a homotopy equivalence, so the cell is contractible
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.contractibleSpace_morseLatourCell`).

Contractible cells carry cell chain systems that are determined up to homotopy by their
augmentations in index zero (`TauCeti.CellChainSystem.exists_homotopy`). This is how the images of
Latour cells under a map are compared with the Latour cells of the target.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient.IsMorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} {ι : Type*} [Countable ι] {c : ι → ℝ}

/-- **The Latour cells of a Morse–Smale pseudo-gradient are contractible.** Let `X` be
Morse–Smale, and record broken half-trajectories on countably many levels `c i` that avoid the
critical values and are dense between `f x` and every lower critical value. Then the Latour cell of
`x` is contractible. -/
theorem contractibleSpace_morseLatourCell (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    ContractibleSpace (hX.morseLatourCell c x) := by
  have := h.compactSpace_morseLatourCell hf (mfderiv_ne_zero_of_apply_eq hc) x
  have : CompactSpace (hX.morseLatourCellBoundary c x) :=
    isCompact_iff_compactSpace.1 (h.isClosed_morseLatourCellBoundary hc hf hdense).isCompact
  have := hX.contractibleSpace_compl_morseLatourCellBoundary (c := c) hf x
  obtain ⟨φ, hφ⟩ := isCollared_iff.1 (h.isCollared_morseLatourCellBoundary hf hc hdense)
  exact ((Homeomorph.setCongr (by rw [Subtype.range_coe])).toHomotopyEquiv.trans
    hφ.complHomotopyEquiv).symm.contractibleSpace

end TauCeti.IsAdaptedPseudoGradient.IsMorseSmale
