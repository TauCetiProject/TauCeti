/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChainRule
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Map.ChartChange

/-!
# Postcomposition of Sobolev maps between manifolds

Let `M`, `N` and `P` be boundaryless `C¹` manifolds, `M` modelled on a finite-dimensional real
space with Haar `volume`, and `N` and `P` on real normed spaces, that of `P` complete. If
`f : M → N` is in `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) and `g : N → P` is `C¹` on an open
set containing the image of `f`, then `g ∘ f` is in `W^{1,p}_loc(M, P)`; and if `Df` is a weak
differential of the continuous map `f` (`TauCeti.HasWeakMFDerivMap`), then `x ↦ dg_{f x} ∘ Df x` is
a weak differential of `g ∘ f`. No bound on the derivative of `g` is assumed, and no Sobolev class
with `N` as source is used. The statements are made for `g` of class `C^n` with `1 ≤ n`.

* `TauCeti.IsSobolevMap.contMDiffOn_comp`, `TauCeti.IsSobolevMap.contMDiff_comp`: postcomposition
  preserves `W^{1,p}_loc(M, N)`.
* `TauCeti.HasWeakMFDerivMap.contMDiffOn_comp`, `TauCeti.HasWeakMFDerivMap.contMDiff_comp`: the
  chain rule for the weak differential.

Both statements are local on `M`. Near a point `y` of the domain of the representative of `g ∘ f`
in charts `e` of `M` and `e'` of `P`, with `ψ` the preferred chart of `N` at `f (e⁻¹ y)`, that
representative is the composite of the representative of `f` in `e` and `ψ`, a continuous member
of the Euclidean class, with the representative of `g` in `ψ` and `e'`, which is `C¹` on an open
set. The Euclidean chain rule for continuous members (`TauCeti.MemW1pLoc.contDiffOn_comp`, and
`TauCeti.hasWeakFDerivOn_extend_comp` for weak derivatives) applies there. The pieces glue by the
locality of the Euclidean class and of weak derivatives, and the independence of the atlas of both
notions (`TauCeti.isSobolevMap_iff_forall_mem_maximalAtlas`,
`TauCeti.hasWeakMFDerivMap_iff_forall_mem_maximalAtlas`) brings them back to the preferred
charts.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), Prop. 1.5.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E H M E' H' N E'' H'' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K 1 P]
  {f : M → N} {g : N → P} {t : Set N} {n : ℕ∞ω} {p : ℝ≥0∞}

/-- **Postcomposition with a `C¹` map.** If `f` is in `W^{1,p}_loc(M, N)` and `g` is `C^n`,
`1 ≤ n`, on an open set `t` containing the image of `f`, then `g ∘ f` is in `W^{1,p}_loc(M, P)`.
No bound on the derivative of `g` is assumed. -/
theorem IsSobolevMap.contMDiffOn_comp (hf : IsSobolevMap I J p f) (hg : ContMDiffOn J K n g t)
    (hn : 1 ≤ n) (ht : IsOpen t) (hft : ∀ x, f x ∈ t) : IsSobolevMap I K p (g ∘ f) := by
  replace hg := hg.of_le hn
  have hc : Continuous (g ∘ f) := hg.continuousOn.comp_continuous hf.continuous hft
  refine isSobolevMap_iff_forall_mem_maximalAtlas.2 ⟨hc, fun e he e' he' ↦
    memW1pLoc_iff_locally.2 fun y hy ↦ ?_⟩
  have hy' := interior_subset hy
  -- Near `y`, read `f` in `e` and the preferred chart `ψ` of `N` at the image of `y`.
  set z := (e.extend I).symm y
  have : CompleteSpace E' := (hf.memW1pLoc z).completeSpace
  set ψ := chartAt H' (f z)
  have hψ : ψ ∈ IsManifold.maximalAtlas J 1 N := IsManifold.chart_mem_maximalAtlas (f z)
  have hs : IsOpen (t ∩ g ⁻¹' e'.source) := hg.continuousOn.isOpen_inter_preimage ht e'.open_source
  have hV := e.isOpen_extend_target_inter_preimage (I := I)
    ((ψ.open_source.inter hs).preimage hf.continuous)
  refine ⟨⟨_, hV⟩, ⟨hy'.1, mem_chart_source H' (f z), hft z, hy'.2⟩,
    interior_maximal (fun w hw ↦ ⟨hw.1, hw.2.2.2⟩) hV, ?_⟩
  -- The representative of `f` in `e` and `ψ` is a continuous member of the Euclidean class there,
  -- and the representative of `g` in `ψ` and `e'` is `C¹` on an open set containing its values.
  have hfV := (hf.memW1pLoc_extend_comp_extend_symm he hψ).mono (Ω' := ⟨_, hV⟩)
    (interior_maximal (fun w hw ↦ ⟨hw.1, hw.2.1⟩) hV)
  refine (hfV.contDiffOn_comp
    ((hf.continuous.continuousOn.extend_comp_extend_symm (s := univ) e ψ).mono
      fun w hw ↦ ⟨hw.1, mem_univ _, hw.2.1⟩)
    (ψ.isOpen_extend_target_inter_preimage hs) (ψ.contDiffOn_extend_comp hψ he' hg)
    fun w hw ↦ ⟨(ψ.extend J).map_source (by rw [ψ.extend_source]; exact hw.2.1), ?_⟩).congr
    fun w hw ↦ ?_
  · rw [mem_preimage, Function.comp_apply, Function.comp_apply, ψ.extend_left_inv hw.2.1]
    exact hw.2.2
  · simp only [Function.comp_apply, ψ.extend_left_inv hw.2.1]

/-- **Postcomposition with a `C¹` map.** If `f` is in `W^{1,p}_loc(M, N)` and `g : N → P` is
`C^n`, `1 ≤ n`, then `g ∘ f` is in `W^{1,p}_loc(M, P)`. -/
theorem IsSobolevMap.contMDiff_comp (hf : IsSobolevMap I J p f) (hg : ContMDiff J K n g)
    (hn : 1 ≤ n) : IsSobolevMap I K p (g ∘ f) :=
  hf.contMDiffOn_comp hg.contMDiffOn hn isOpen_univ fun _ ↦ mem_univ _

/-- **The chain rule for the weak differential.** If `Df` is a weak differential of the continuous
map `f` and `g` is `C^n`, `1 ≤ n`, on an open set `t` containing the image of `f`, then
`x ↦ dg_{f x} ∘ Df x` is a weak differential of `g ∘ f`. No bound on the derivative of `g` is
assumed. -/
theorem HasWeakMFDerivMap.contMDiffOn_comp
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) (hg : ContMDiffOn J K n g t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t) :
    HasWeakMFDerivMap I K (g ∘ f) fun x ↦ (mfderiv J K g (f x)).comp (Df x) := by
  replace hg := hg.of_le hn
  refine (hasWeakMFDerivMap_iff_forall_mem_maximalAtlas
    (hg.continuousOn.comp_continuous hf hft)).2 fun e he e' he' ↦
    hasWeakFDerivOn_iff_locally.2 fun y hy ↦ ?_
  have hy' := interior_subset hy
  -- Near `y`, read `f` in `e` and the preferred chart `ψ` of `N` at the image of `y`.
  set z := (e.extend I).symm y
  have : CompleteSpace E' := (hasWeakMFDerivMap_iff.1 h z).completeSpace
  set ψ := chartAt H' (f z)
  have hψ : ψ ∈ IsManifold.maximalAtlas J 1 N := IsManifold.chart_mem_maximalAtlas (f z)
  have hV := e.isOpen_extend_target_inter_preimage (I := I)
    ((ψ.open_source.inter (hg.continuousOn.isOpen_inter_preimage ht e'.open_source)).preimage hf)
  exact ⟨⟨_, hV⟩, ⟨hy'.1, mem_chart_source H' (f z), hft z, hy'.2⟩,
    hasWeakFDerivOn_extend_comp hψ he' hg ht
      ((h.hasWeakFDerivOn_extend_comp_extend_symm hf he hψ).mono (Ω' := ⟨_, hV⟩)
        (interior_maximal (fun w hw ↦ ⟨hw.1, hw.2.1⟩) hV))
      ((hf.continuousOn.extend_comp_extend_symm (s := univ) e ψ).mono
        fun w hw ↦ ⟨hw.1, mem_univ _, hw.2.1⟩)
      fun w hw ↦ hw.2⟩

/-- **The chain rule for the weak differential.** If `Df` is a weak differential of the continuous
map `f` and `g : N → P` is `C^n`, `1 ≤ n`, then `x ↦ dg_{f x} ∘ Df x` is a weak differential of
`g ∘ f`. -/
theorem HasWeakMFDerivMap.contMDiff_comp
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) (hg : ContMDiff J K n g) (hn : 1 ≤ n) :
    HasWeakMFDerivMap I K (g ∘ f) fun x ↦ (mfderiv J K g (f x)).comp (Df x) :=
  h.contMDiffOn_comp hf hg.contMDiffOn hn isOpen_univ fun _ ↦ mem_univ _

end TauCeti
