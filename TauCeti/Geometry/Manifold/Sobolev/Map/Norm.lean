/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv.Norm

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
* `TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`: **the `Lᵖ` characterization.** A continuous map
  with a weak differential `Df` is in `W^{1,p}_loc(M, N)` exactly when `‖Df‖` is locally `Lᵖ`. In
  particular the condition on `‖Df‖` does not depend on the tangent norms.
  The hypothesis says that `f` is in `W^{1,1}_loc(M, N)`, a weak differential being locally
  integrable in charts. `TauCeti.isSobolevMap_iff_exists_memLpLocM_mfderivNorm` is the version in
  which the weak differential is part of the condition.

## Implementation notes

In charts at `x₀` and `y₀`, `‖Df‖` is the operator norm of the chart expression of `Df` for the
norms `ν` and `ν'` read in the tangent trivializations at `x₀` and `y₀`. Near a point it is
comparable with the norm of the chart expression
(`TauCeti.exists_isOpen_bounds_mfderivNorm`), so the two are locally `Lᵖ` together.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 and Definition 2.1.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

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
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨hf, isEmptyElim⟩) (memLpLocM_iff.2 isEmptyElim)
  -- A weak derivative has a complete codomain.
  have := (hasWeakMFDerivMap_iff.1 hDf a).completeSpace
  have hmeas := hDf.isChartMeasurableMFDeriv hf
  have hloc := fun x₀ y₀ y ↦ exists_isOpen_bounds_mfderivNorm (Df := Df) (x₀ := x₀) (y₀ := y₀)
    (y := y) hν hν' hf
  refine ⟨fun hS ↦ memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_,
    fun hL ↦ isSobolevMap_iff.2 ⟨hf, fun x₀ ↦ (memW1pLoc_iff (μ := volume)).2
      ⟨?_, _, hasWeakMFDerivMap_iff.1 hDf x₀, ?_⟩⟩⟩
  · set y₀ := f ((extChartAt I x₀).symm y)
    obtain ⟨V, hVΩ, hVo, hyV, c, -, C, hb⟩ := hloc x₀ y₀ y
      (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    have hT : MemLpLoc p V (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
      (hS.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
        (IsManifold.chart_mem_maximalAtlas y₀)).mono_set <| interior_maximal (fun z hz ↦
          ⟨(mem_chartPreimageDomain.1 (hVΩ hz)).1,
            (symm_mem_chartAt_source_of_mem_chartPreimageDomain (hVΩ hz)).2⟩) hVo
    have hN := (isChartAEMeasurableMap_iff.1
      (hmeas.isChartAEMeasurableMap_mfderivNorm hf hν hν') x₀).aestronglyMeasurable
    refine (hT.const_smul C).of_le
      (hN.mono_set fun z hz ↦ (mem_chartPreimageDomain.1 (hVΩ hz)).1)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _), Pi.smul_apply, norm_smul]
    exact (hb z hz).2.trans (by gcongr; exact Real.le_norm_self C)
  · -- A continuous representative is locally `Lᵖ`.
    refine ContinuousOn.memLpLoc ((hf.continuousOn.extend_comp_extend_symm (s := univ)
      (chartAt H x₀) (chartAt H' (f x₀))).mono fun y hy ↦ ?_)
    have hy' := chartDomain_subset hy
    exact ⟨hy'.1, mem_univ _, by rw [← extChartAt_source (I := J)]; exact hy'.2⟩
  · refine memLpLoc_iff_locally.2 fun y hy ↦ ?_
    obtain ⟨V, hVΩ, hVo, hyV, c, hc, C, hb⟩ := hloc x₀ (f x₀) y
      (mem_chartPreimageDomain.2 (chartDomain_subset hy))
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    refine (((memLpLocM_iff.1 hL x₀).mono_set fun z hz ↦
      (mem_chartPreimageDomain.1 (hVΩ hz)).1).const_smul c⁻¹).of_le
      ((isChartMeasurableMFDeriv_iff.1 hmeas x₀ (f x₀)).mono_set hVΩ)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _),
      Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hc]
    exact (hb z hz).1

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

end Haar

end Measure

end TauCeti
