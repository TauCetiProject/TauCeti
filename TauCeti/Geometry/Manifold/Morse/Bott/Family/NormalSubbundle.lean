/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.NormalSubbundle
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric

/-!
# Normal metrics and negative normal bundles of a Morse–Bott family

A smooth fibre metric on each normal bundle lets us form its negative normal spaces.
The Morse index is constant on each piece, so the spaces have local frames of the
corresponding size. On σ-compact pieces we can choose the metrics and frames together
(`TauCeti.IsMorseBottFamily.exists_normalMetric_hasLocalSubbundleFrames`).
-/

public section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.IsMorseBottFamily

variable {E M : Type*} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {E' H' P : ι → Type*} {S : ι → Type*}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f)

/-- On σ-compact pieces choose smooth metrics on the normal bundles, with local frames of
the negative normal spaces indexed by the Morse indices. The normal models can be any spaces
of the prescribed codimensions, in particular Euclidean spaces. -/
theorem exists_normalMetric_hasLocalSubbundleFrames [∀ j, SigmaCompactSpace (S j)]
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j)) :
    haveI := h.finiteDimensional_pieceModel
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ g : ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn,
      ∀ j, HasLocalSubbundleFrames (P j) (Fin (h.index j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric) := by
  have := h.finiteDimensional_pieceModel
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let g (j : ι) := ((i j).nonempty_contMDiffRiemannianMetric_normalSpace hn (hdim j)).some
  exact ⟨g, fun j ↦
    (h.isNondegenerateCriticalSubmanifold j).hasLocalSubbundleFrames_negativeNormalSpace hn
      h.contMDiff (hdim j) (g j) (h.manifoldMorseIndex_eq_index hn j)⟩

end TauCeti.IsMorseBottFamily
