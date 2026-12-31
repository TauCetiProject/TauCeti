/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# Sobolev maps and smooth retractive embeddings

Let `e : N → P` be a smooth retractive embedding of class `C^n`, `1 ≤ n`, with retraction
`r : U → N` of an open neighbourhood `U` of its image. A map `f : M → N` lies in `W^{1,p}_loc(M, N)`
exactly when `e ∘ f` lies in `W^{1,p}_loc(M, P)`. Continuity of `f` is not a hypothesis, since `e`
is a topological embedding. In the other direction, a Sobolev map `u : M → P` with values in `U` is
retracted to a Sobolev map `r ∘ u : M → N`, and `dr ∘ Du` is a weak differential of `r ∘ u` when
`Du` is one of `u`. Bounds on the derivatives of `e` and `r` are not needed.

## Main results

* `TauCeti.SmoothRetractiveEmbedding.isSobolevMap_comp_iff`: `e ∘ f` is a Sobolev map exactly when
  `f` is.
* `TauCeti.IsSobolevMap.retractExtend_comp`: the retraction of a Sobolev map with values in `U`.
* `TauCeti.HasWeakMFDerivMap.retractExtend_comp`: its weak differential.
-/

public section

open Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
  {p : ℝ≥0∞} {n : ℕ∞ω}

/-- The retraction of a smooth retractive embedding sends a Sobolev map with values in its domain
to a Sobolev map. -/
theorem IsSobolevMap.retractExtend_comp [Nonempty N] {u : M → P} (hu : IsSobolevMap I K p u)
    (e : SmoothRetractiveEmbedding J K n N P) (hn : 1 ≤ n) (hmem : ∀ x, u x ∈ e.nhd) :
    IsSobolevMap I J p (e.retractExtend ∘ u) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact isSobolevMap_iff.2 ⟨continuous_of_const isEmptyElim, isEmptyElim⟩
  have : CompleteSpace E'' := (hu.memW1pLoc x₀).completeSpace
  have : CompleteSpace E' := e.completeSpace (zero_lt_one.trans_le hn).ne'
  exact hu.contMDiffOn_comp e.contMDiffOn_retractExtend hn e.nhd.isOpen hmem

/-- If `Du` is a weak differential of the continuous map `u` with values in the domain of the
retraction `r`, then `dr ∘ Du` is a weak differential of `r ∘ u`. -/
theorem HasWeakMFDerivMap.retractExtend_comp [Nonempty N] {u : M → P}
    {Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (u x)} (h : HasWeakMFDerivMap I K u Du)
    (hu : Continuous u) (e : SmoothRetractiveEmbedding J K n N P) (hn : 1 ≤ n)
    (hmem : ∀ x, u x ∈ e.nhd) :
    HasWeakMFDerivMap I J (e.retractExtend ∘ u)
      fun x ↦ (mfderiv K J e.retractExtend (u x)).comp (Du x) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact hasWeakMFDerivMap_iff.2 isEmptyElim
  have : CompleteSpace E'' := (hasWeakMFDerivMap_iff.1 h x₀).completeSpace
  have : CompleteSpace E' := e.completeSpace (zero_lt_one.trans_le hn).ne'
  exact h.contMDiffOn_comp hu e.contMDiffOn_retractExtend hn e.nhd.isOpen hmem

/-- **Sobolev maps through a smooth retractive embedding.** For a smooth retractive embedding
`e : N → P` of class `C^n`, `1 ≤ n`, a map `f : M → N` lies in `W^{1,p}_loc(M, N)` if and only if
`e ∘ f` lies in `W^{1,p}_loc(M, P)`. -/
theorem SmoothRetractiveEmbedding.isSobolevMap_comp_iff [CompleteSpace E'']
    (e : SmoothRetractiveEmbedding J K n N P) (hn : 1 ≤ n) {f : M → N} :
    IsSobolevMap I K p (e ∘ f) ↔ IsSobolevMap I J p f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.contMDiff_comp e.contMDiff hn⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · have : IsEmpty M := f.isEmpty
    exact isSobolevMap_iff.2 ⟨continuous_of_const isEmptyElim, isEmptyElim⟩
  · have hcomp : e.retractExtend ∘ e ∘ f = f := funext fun x ↦ e.retractExtend_apply (f x)
    simpa only [hcomp] using h.retractExtend_comp e hn fun x ↦ e.apply_mem_nhd (f x)

end TauCeti
