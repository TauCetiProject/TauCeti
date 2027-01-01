/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Homology of the pieces of a Morse–Bott family

The pieces of a Morse–Bott family on a compact manifold are compact boundaryless manifolds, so they
have finite CW type, and their singular homology over a field is finite-dimensional in every
degree (`TauCeti.IsMorseBottFamily.finite_singularHomology_piece`). For twisted coefficients see
`TauCeti.IsMorseBottFamily.finite_twistedHomology_of_range_subset`.
-/

public section

open AlgebraicTopology Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.IsMorseBottFamily

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [CompactSpace M] {ι : Type*} {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, (J j).Boundaryless]
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  {n : ℕ∞ω} {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M}

/-- **The pieces of a Morse–Bott family on a compact manifold have finite-dimensional homology**
over every field `K`: each piece is a compact boundaryless manifold, so it has finite CW type. -/
theorem finite_singularHomology_piece (h : IsMorseBottFamily i f) (K : Type u) [Field K] (j : ι)
    (m : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) m).obj (ModuleCat.of K K)).obj
      (TopCat.of (S j))) := by
  have : CompactSpace (S j) := h.compactSpace_of_range_subset isCompact_univ (subset_univ _)
  have := (i j).isEmbedding.t2Space
  have := FiniteCWType.of_isManifold (S j) (J j)
  exact finite_singularHomology_of_finiteCWType (S j) (ModuleCat.of K K) m

end TauCeti.IsMorseBottFamily
