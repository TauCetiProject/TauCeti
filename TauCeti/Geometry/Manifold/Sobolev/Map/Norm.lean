/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.MFDeriv.Norm.Comparison
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# The norm of the differential of a Sobolev map between manifolds

Let `M` and `N` carry families of norms `ν x` on `T_xM` and `ν' y` on `T_yN`, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as a weak
differential of a Sobolev map. The function `TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below,
is `x ↦ ‖Df x‖`, the operator norm for `ν x` and `ν' (f x)`. This file characterizes the Sobolev
maps `W^{1,p}_loc(M, N)` by it. That it is measurable is proved in
`TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv.Norm`. The norms are required to be
compatible continuous tangent norms (`TauCeti.IsContinuousTangentNorm`); they need not come from an
inner product, and `N` may be modelled on a Banach space.

## Main results

* `TauCeti.HasWeakMFDerivMap.mfderivNorm_ae_eq`: `‖Df‖` does not depend on the choice of the weak
  differential, almost everywhere.
* `TauCeti.HasWeakMFDerivMap.mfderivNorm_ae_eq_of_comp`,
  `TauCeti.HasWeakMFDerivFun.mfderivNorm_ae_eq_of_comp`: postcomposing a continuous map with a `C^n`
  map (`1 ≤ n`) whose differential preserves the chosen tangent norms along the image leaves `‖Df‖`
  unchanged, almost everywhere.
* `TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`: **the `Lᵖ` characterization.** A continuous map
  with a weak differential `Df` is in `W^{1,p}_loc(M, N)` exactly when `‖Df‖` is locally `Lᵖ`. In
  particular the condition on `‖Df‖` does not depend on the tangent norms.
  The hypothesis says that `f` is in `W^{1,1}_loc(M, N)`, a weak differential being locally
  integrable in charts. `TauCeti.isSobolevMap_iff_exists_memLpLocM_mfderivNorm` is the version in
  which the weak differential is part of the condition.

## Implementation notes

In charts at `x₀` and `y₀`, `‖Df‖` is the operator norm of the chart expression of `Df` for the
norms `ν` and `ν'` read in the tangent trivializations at `x₀` and `y₀`. Near a point it is
comparable with the norm of the chart expression, so the two are locally `Lᵖ` together
(`TauCeti.memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartTangentHom`).

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 and Definition 2.1.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

section Measure

variable [MeasureSpace E] [BorelSpace E] [IsManifold I 1 M] [IsManifold J 1 N]

section Haar

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- The norm of a weak differential does not depend, almost everywhere, on the choice of the weak
differential. -/
theorem HasWeakMFDerivMap.mfderivNorm_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) :
    mfderivNorm ν ν' f Df =ᶠ[Manifold.ae I M] mfderivNorm ν ν' f Df' := by
  filter_upwards [h.ae_eq hf h'] with x hx
  rw [mfderivNorm_apply, mfderivNorm_apply, hx]

variable [I.Boundaryless] [J.Boundaryless] {p : ℝ≥0∞}

/-- **The `Lᵖ` characterization of Sobolev maps.** Let `Df` be a weak differential of the continuous
map `f`, so that `f` is in `W^{1,1}_loc(M, N)`. Then `f` is in `W^{1,p}_loc(M, N)` exactly when
`‖Df‖` is locally `Lᵖ` on `M`, for any compatible continuous tangent norms on `M` and `N`. -/
theorem isSobolevMap_iff_memLpLocM_mfderivNorm (hf : Continuous f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  rw [memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartTangentHom hν hν'
    (hDf.isChartMeasurableMFDeriv hf) hf]
  refine ⟨fun hS x₀ y₀ ↦ (hS.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
      (IsManifold.chart_mem_maximalAtlas y₀)).mono_set <| interior_maximal (fun z hz ↦
        ⟨(mem_chartPreimageDomain.1 hz).1,
          (symm_mem_chartAt_source_of_mem_chartPreimageDomain hz).2⟩)
        (isOpen_chartPreimageDomain hf x₀ y₀),
    fun hL ↦ isSobolevMap_iff.2 ⟨hf, fun x₀ ↦ (ContinuousOn.memW1pLoc_iff ?_).2
      ⟨_, hasWeakMFDerivMap_iff.1 hDf x₀, (hL x₀ (f x₀)).mono_set fun z hz ↦
        mem_chartPreimageDomain.2 (chartDomain_subset hz)⟩⟩⟩
  exact ((contMDiff_iff.1 (contMDiff_zero_iff.2 hf)).2 x₀ (f x₀)).continuousOn.mono
    chartDomain_subset

/-- For a map in `W^{1,p}_loc(M, N)`, the norm of every weak differential is locally `Lᵖ`. -/
theorem IsSobolevMap.memLpLocM_mfderivNorm (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') : MemLpLocM I p (mfderivNorm ν ν' f Df) :=
  (isSobolevMap_iff_memLpLocM_mfderivNorm hf.continuous hDf hν hν').1 hf

/-- On a second-countable manifold, `f` is in `W^{1,p}_loc(M, N)` exactly when it is continuous and
has a weak differential whose norm is locally `Lᵖ`. -/
theorem isSobolevMap_iff_exists_memLpLocM_mfderivNorm [SecondCountableTopology M]
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ Continuous f ∧
      ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        HasWeakMFDerivMap I J f Df ∧ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, fun ⟨hf, _, h, hL⟩ ↦
    (isSobolevMap_iff_memLpLocM_mfderivNorm hf h hν hν').2 hL⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact ⟨isEmptyElim, hasWeakMFDerivMap_iff.2 isEmptyElim, memLpLocM_iff.2 isEmptyElim⟩
  have := (hf.memW1pLoc a).completeSpace
  exact hf.exists_hasWeakMFDerivMap.imp fun _ h ↦ ⟨h, hf.memLpLocM_mfderivNorm h hν hν'⟩

/-- If `g : N → P` is `C^n` (`1 ≤ n`) on an open set `t` containing the image of a continuous map
`f : M → N` and `dg` preserves the chosen tangent norms along the image of `f`, then any weak
differential of `g ∘ f` has the same norm as any weak differential of `f`, almost everywhere. -/
theorem HasWeakMFDerivMap.mfderivNorm_ae_eq_of_comp
    {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless]
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]
    {ν'' : ∀ z : P, Seminorm ℝ (TangentSpace K z)} {n : ℕ∞ω} {g : N → P} {t : Set N}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (g (f x))}
    (hDf : HasWeakMFDerivMap I J f Df) (hD : HasWeakMFDerivMap I K (g ∘ f) D)
    (hf : Continuous f) (hg : ContMDiffOn J K n g t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t)
    (hnorm : ∀ x v, ν'' (g (f x)) (mfderiv J K g (f x) v) = ν' (f x) v) :
    mfderivNorm ν ν'' (g ∘ f) D =ᶠ[Manifold.ae I M] mfderivNorm ν ν' f Df := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact .of_forall isEmptyElim
  have : CompleteSpace E'' := (hasWeakMFDerivMap_iff.1 hD x₀).completeSpace
  have hcomp := hDf.contMDiffOn_comp hf hg hn ht hft
  filter_upwards [hD.mfderivNorm_ae_eq hcomp (hg.continuousOn.comp_continuous hf hft)] with x hx
  exact hx.trans (mfderivNorm_comp_of_forall_eq (hnorm x))

/-- If `g : N → F` is `C^n` (`1 ≤ n`) on an open set `t` containing the image of a continuous map
`f : M → N` into a normed space and `dg` preserves the tangent norms along the image of `f`, then
any weak differential of `g ∘ f` has the same norm as any weak differential of `f`, almost
everywhere. -/
theorem HasWeakMFDerivFun.mfderivNorm_ae_eq_of_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {g : N → F} {t : Set N}
    {Du : (x : M) → TangentSpace I x →L[ℝ] F}
    (hDf : HasWeakMFDerivMap I J f Df) (hDu : HasWeakMFDerivFun I (g ∘ f) Du)
    (hf : Continuous f) (hg : ContMDiffOn J 𝓘(ℝ, F) n g t) (hn : 1 ≤ n) (ht : IsOpen t)
    (hft : ∀ x, f x ∈ t)
    (hnorm : ∀ x v, normSeminorm ℝ F (mfderiv J 𝓘(ℝ, F) g (f x) v) = ν' (f x) v) :
    mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) (g ∘ f) Du =ᶠ[Manifold.ae I M]
      mfderivNorm ν ν' f Df :=
  hDf.mfderivNorm_ae_eq_of_comp (K := 𝓘(ℝ, F))
    (ν'' := fun _ ↦ normSeminorm ℝ F) (hasWeakMFDerivMap_modelWithCornersSelf_iff.2 hDu)
    hf hg hn ht hft hnorm

end Haar

end Measure

end TauCeti
