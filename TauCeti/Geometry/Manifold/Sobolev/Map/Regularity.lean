/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Geometry.Manifold.ContMDiff.TangentMap
import TauCeti.Geometry.Manifold.VectorBundle.Hom.AlongMap

/-!
# Regularity of maps between manifolds from their weak differential

Let `M` and `N` be manifolds without boundary, `M` modelled on a finite-dimensional space with Haar
`volume`, and let `Df` be a weak differential of `f : M → N` (`TauCeti.HasWeakMFDerivMap`). Its
regularity is measured on the tangent bundle, by the map `(x, v) ↦ (f x, Df x v)` from `TM` to `TN`.
This file shows that the regularity of a weak differential passes to `f`:

* if this map is continuous, then `f` is differentiable with differential `Df x` at every point `x`
  (`TauCeti.HasWeakMFDerivMap.hasMFDerivAt_of_continuous`);
* if this map is `C^n`, then `f` is `C^(n + 1)`
  (`TauCeti.HasWeakMFDerivMap.contMDiff_succ`).

In a total differential equation `df = Ψ(x, f)` with `C^n` right-hand side, a weak differential
which satisfies the equation almost everywhere can be replaced by the continuous family
`x ↦ Ψ x (f x)`. So a continuous weak solution is a classical solution
(`TauCeti.HasWeakMFDerivMap.hasMFDerivAt_of_ae_eq`) and is `C^(n + 1)`
(`TauCeti.HasWeakMFDerivMap.contMDiff_succ_of_ae_eq`).
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] in
/-- If `(x, v) ↦ (f x, Df x v)` is continuous, then the chart expression of `Df` in the preferred
charts at `x` and `f x` is continuous, for the operator norm, on the domain of the chart
representative of `f`. -/
private theorem continuousOn_chartTangentHom
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, Df v.proj v.snd⟩ : TangentBundle J N))
    (x : M) :
    ContinuousOn (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df)
      (chartDomain I J f x) := by
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  have : IsManifold J (0 + 1) N := by simpa using ‹IsManifold J 1 N›
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 0 E' (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  -- Points of `chartDomain` come from the source of the chart at `x`, and `f` maps them into the
  -- source of the chart at `f x`.
  have hmem : ∀ z ∈ chartDomain I J f x, (extChartAt I x).symm z ∈ (chartAt H x).source ∧
      f ((extChartAt I x).symm z) ∈ (chartAt H' (f x)).source := fun z hz ↦ by
    obtain ⟨hzt, hzf⟩ := chartDomain_subset hz
    rw [mem_preimage, mem_preimage, extChartAt_source] at hzf
    exact ⟨extChartAt_source (I := I) x ▸ (extChartAt I x).map_target hzt, hzf⟩
  intro y hy
  obtain ⟨hys, hyf⟩ := hmem y hy
  have hcoord : ContinuousAt (fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E'
      (TangentSpace J) x z (f x) (f z) (Df z)) ((extChartAt I x).symm y) :=
    (contMDiffAt_inCoordinates_of_forall_contMDiffAt (IB := I) (IB' := J) (n := 0) hys hyf
      fun v ↦ (contMDiff_zero_iff.2 hD) _).continuousAt
  -- On `chartDomain`, the chart expression of `Df` is its expression in tangent coordinates.
  have heq : EqOn (chartTangentHom I J (chartAt H x) (chartAt H' (f x)) f Df)
      ((fun z ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J)
        x z (f x) (f z) (Df z)) ∘ (extChartAt I x).symm) (chartDomain I J f x) := fun z hz ↦ by
    simpa only [(extChartAt I x).right_inv (chartDomain_subset hz).1, Function.comp_apply] using
      chartTangentHom_chartAt_eq_inCoordinates (J := I) (I := J) Df (hmem z hz).1 (hmem z hz).2
  exact (hcoord.comp_continuousWithinAt ((continuousOn_extChartAt_symm x y
    (chartDomain_subset hy).1).mono fun z hz ↦ (chartDomain_subset hz).1)).congr heq (heq hy)

/-- **A continuous weak differential is the differential.** Let `Df` be a weak differential of
`f : M → N`. If `(x, v) ↦ (f x, Df x v)` is a continuous map `TM → TN`, then `f` is differentiable
at every point `x`, with differential `Df x`. -/
theorem HasWeakMFDerivMap.hasMFDerivAt_of_continuous (h : HasWeakMFDerivMap I J f Df)
    (hD : Continuous fun v : TangentBundle I M ↦ (⟨f v.proj, Df v.proj v.snd⟩ : TangentBundle J N))
    (x : M) : HasMFDerivAt I J f x (Df x) := by
  have hf : Continuous f :=
    (FiberBundle.continuous_proj E' (TangentSpace J)).comp
      (hD.comp
        (contMDiff_zeroSection (n := 0) (IB := I) ℝ (TangentSpace I : M → Type _)).continuous)
  have hx := extChartAt_mem_chartDomain (I := I) (J := J) hf x
  -- In the preferred charts, a continuous weak derivative is the classical one.
  have hF := (hasWeakMFDerivMap_iff.1 h x).hasFDerivAt_of_continuousOn
    (((contMDiff_iff.1 (contMDiff_zero_iff.2 hf)).2 x (f x)).continuousOn.mono chartDomain_subset)
    (continuousOn_chartTangentHom hD x) hx
  have hd : MDifferentiableAt I J f x :=
    (mdifferentiableAt_iff f x).2
      ⟨hf.continuousAt, hF.differentiableAt.differentiableWithinAt⟩
  -- `mfderiv f` and `Df` have the same chart expression at `x`.
  have hs : f x ∈ (chartAt H' (f x)).source := mem_chart_source H' (f x)
  have hsymm : ((chartAt H x).extend I).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have hchart := chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x))
    (interior_mono inter_subset_left (mem_chartDomain.1 hx)) (by rwa [hsymm]) (by rwa [hsymm])
  rw [← (chartTangentHom_chartAt_eq_iff (mem_chart_source H x) hs).1 (hchart.trans hF.fderiv)]
  exact hd.hasMFDerivAt

/-- If a weak differential `Df` of `f` is `C^n`, in the sense that `(x, v) ↦ (f x, Df x v)` is a
`C^n` map `TM → TN`, then `f` is `C^(n + 1)`. -/
theorem HasWeakMFDerivMap.contMDiff_succ {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsManifold J (n + 1) N] (h : HasWeakMFDerivMap I J f Df)
    (hD : ContMDiff I.tangent J.tangent n
      (fun v : TangentBundle I M ↦ (⟨f v.proj, Df v.proj v.snd⟩ : TangentBundle J N))) :
    ContMDiff I J (n + 1) f := by
  have hd := h.hasMFDerivAt_of_continuous hD.continuous
  refine contMDiff_succ_iff_contMDiff_tangentMap.2 ⟨fun x ↦ (hd x).mdifferentiableAt,
    hD.congr fun v ↦ ?_⟩
  rw [tangentMap, (hd v.proj).mfderiv]

section TotalDifferentialEquation

variable {Ψ : ∀ (x : M) (y : N), TangentSpace I x →L[ℝ] TangentSpace J y}

/-- **Weak solutions of a total differential equation are classical.** Let `f` be continuous with a
weak differential `Df` which satisfies `Df x = Ψ x (f x)` for almost every `x`, where
`((x, v), y) ↦ (y, Ψ x y v)` is a continuous map `TM × N → TN`. Then `f` is differentiable with
differential `Ψ x (f x)` at every point `x`. -/
theorem HasWeakMFDerivMap.hasMFDerivAt_of_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f)
    (hΨ : Continuous
      fun p : TangentBundle I M × N ↦ (⟨p.2, Ψ p.1.proj p.2 p.1.snd⟩ : TangentBundle J N))
    (hD : ∀ᶠ x in Manifold.ae I M, Df x = Ψ x (f x)) (x : M) :
    HasMFDerivAt I J f x (Ψ x (f x)) :=
  (h.congr_ae_deriv hD).hasMFDerivAt_of_continuous
    (hΨ.comp (continuous_id.prodMk (hf.comp (FiberBundle.continuous_proj E (TangentSpace I))))) x

/-- **Regularity of weak solutions of total differential equations.** Let `f` be continuous with a
weak differential `Df` which satisfies `Df x = Ψ x (f x)` for almost every `x`, where
`((x, v), y) ↦ (y, Ψ x y v)` is a `C^n` map `TM × N → TN`. Then `f` is `C^(n + 1)`. -/
theorem HasWeakMFDerivMap.contMDiff_succ_of_ae_eq {n : ℕ∞} [IsManifold I (n + 1) M]
    [IsManifold J (n + 1) N] (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f)
    (hΨ : ContMDiff (I.tangent.prod J) J.tangent n
      (fun p : TangentBundle I M × N ↦ (⟨p.2, Ψ p.1.proj p.2 p.1.snd⟩ : TangentBundle J N)))
    (hD : ∀ᶠ x in Manifold.ae I M, Df x = Ψ x (f x)) : ContMDiff I J (n + 1) f :=
  contMDiff_succ_of_forall_hasMFDerivAt hΨ (h.hasMFDerivAt_of_ae_eq hf hΨ.continuous hD)

end TotalDifferentialEquation

end TauCeti
