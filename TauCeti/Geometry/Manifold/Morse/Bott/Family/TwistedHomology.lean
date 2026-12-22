/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.Family
import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Homology of a Morse–Bott piece with local coefficients

A piece contained in a compact set is compact. Its intrinsic boundarylessness gives a
finite CW model even when the model with corners has boundary. This yields finite generation
of its twisted homology for any local system of finitely generated modules over a Noetherian
ring (`TauCeti.IsMorseBottFamily.finite_twistedHomology_of_range_subset`).
-/

public section

open Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.IsMorseBottFamily

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  {n : ℕ∞ω} {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M}
  (h : IsMorseBottFamily i f)

include h in
/-- A smooth Hausdorff piece of a Morse–Bott family in a `C¹` manifold has finitely generated
twisted homology if its image lies in a compact set and the local coefficients are finitely
generated over a Noetherian ring. The embeddings may have any regularity. -/
theorem finite_twistedHomology_of_range_subset (K : Type v) [Ring K] [IsNoetherianRing K]
    {C : Set M} (hC : IsCompact C) {j : ι} [T2Space (S j)] [IsManifold (J j) ∞ (S j)]
    (hj : range (i j) ⊆ C)
    (L : LocalCoefficientSystem.{v, u, max u w} K (TopCat.of (S j)))
    [∀ x, Module.Finite K (L.obj x)] (k : ℕ) : Module.Finite K (L.twistedHomology k) := by
  have : CompactSpace (S j) := h.compactSpace_of_range_subset hC hj
  have := h.boundarylessManifold j
  let _ := BoundarylessModel.interiorChartedSpace (J j) (M := S j)
  have := FiniteCWType.of_isManifold (BoundarylessModel (J j) (S j)) 𝓘(ℝ, E' j)
  have := (BoundarylessModel.homeomorph (J j) (S j)).finiteCWType
  exact finite_twistedHomology_of_finiteCWType (S j) L k

end TauCeti.IsMorseBottFamily
