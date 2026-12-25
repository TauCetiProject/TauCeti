/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.DifferentialForm
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Measure.Chart.PreimageDomain
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule
import TauCeti.Geometry.Manifold.Sobolev.Map.Submersion
import TauCeti.MeasureTheory.Function.MemLpLoc.NormPow

/-!
# Pullback of differential forms along Sobolev maps

Let `f : M → N` be a map in `W^{1,p}_loc(M, N)` with weak differential `Df`
(`TauCeti.HasWeakMFDerivMap`), where `M` is modelled on a finite-dimensional space and `N` on a
Banach space, and let `ω` be a continuous `k`-form on `N` with values in a real normed space. The
pullback `f^♯ω` is the rough form `TauCeti.RoughForm.pullbackAlong f Df ω` on `M`, with value
`ω (f x) (Df x v₁, …, Df x v_k)` at `x`. This file proves its almost-everywhere properties.

## Main results

* `TauCeti.HasWeakMFDerivMap.pullbackAlong_ae_eq`: `f^♯ω` does not depend, almost everywhere, on
  the choice of the weak differential, and
  `TauCeti.HasWeakMFDerivMap.pullbackAlong_ae_eq_mpullback`: it is the pullback `TauCeti.mpullback`
  for `C¹` maps `f`.
* `TauCeti.HasWeakMFDerivMap.isChartMeasurableForm_pullbackAlong`: `f^♯ω` is chart measurable. It
  suffices that `Df` is a chart measurable family along `f`
  (`TauCeti.IsChartMeasurableMFDeriv.isChartMeasurableForm_pullbackAlong`).
* `TauCeti.IsSobolevMap.memLpLocForm_pullbackAlong`: `f^♯ω` is locally `L^{p/k}`, and
  `TauCeti.IsSobolevMap.memLpLocM_comass_pullbackAlong`: so is its comass, for compatible continuous
  tangent norms. The pointwise estimate `|f^♯ω| ≤ (|ω| ∘ f) ‖Df‖^k` is
  `TauCeti.RoughForm.comass_pullbackAlong_le`.
* `TauCeti.IsSmoothForm.pullbackAlong_of_degree_zero`: for `k = 0`, `f^♯ω` is continuous.
* `TauCeti.HasWeakMFDerivMap.pullbackAlong_comp_ae_eq`: `(g ∘ f)^♯ω = f^♯(g^*ω)` almost everywhere
  for `C¹` maps `g`, and `TauCeti.HasWeakMFDerivMap.pullbackAlong_comp_submersion_ae_eq`:
  `(f ∘ θ)^♯ω = θ^*(f^♯ω)` almost everywhere for `C¹` submersions `θ`.

Compatibility with wedge products and with linear maps of the coefficients holds at every point
(`TauCeti.RoughForm.pullbackAlong_wedgeWith`, `TauCeti.RoughForm.pullbackAlong_mapCoeff`).

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §3.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N E'' H'' P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
  {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {k : ℕ} {p : ℝ≥0∞}

/-- **Degree zero.** The pullback of a continuous form of degree zero along a continuous map is
continuous, for every family `Df`. -/
theorem IsSmoothForm.pullbackAlong_of_degree_zero [IsManifold I 1 M] [IsManifold J 1 N]
    {ω : RoughForm J N F 0} (hω : IsSmoothForm J 0 ω) (hf : Continuous f) :
    IsSmoothForm I 0 (RoughForm.pullbackAlong f Df ω) := by
  have h : ω = RoughForm.ofFunction J fun y ↦ ω y 0 := by
    ext y v
    rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]
  rw [h, RoughForm.pullbackAlong_ofFunction, isSmoothForm_ofFunction_iff, contMDiff_zero_iff]
  exact (hω.continuous_apply continuous_id fun j ↦ j.elim0).comp hf

variable [IsManifold J 1 N]

/-- The coefficient of `ω` read at the image point, `y ↦ ω.inChartAt y₀ (ψ (f (φ⁻¹ y)))`, is
continuous on the set where the charts `φ` at `x₀` and `ψ` at `y₀` are used. -/
private theorem continuousOn_inChartAt_comp {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω)
    (hf : Continuous f) (x₀ : M) (y₀ : N) :
    ContinuousOn (fun y ↦ ω.inChartAt y₀ (extChartAt J y₀ (f ((extChartAt I x₀).symm y))))
      (chartPreimageDomain I J x₀ y₀ f) :=
  (hω.continuousOn_inChartAt y₀).comp
    ((continuousOn_extChartAt y₀).comp (hf.comp_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono fun _ hy ↦ (mem_chartPreimageDomain.1 hy).1))
        fun _ hy ↦ (mem_chartPreimageDomain.1 hy).2)
    fun _ hy ↦ (extChartAt J y₀).map_source (mem_chartPreimageDomain.1 hy).2

variable [MeasureSpace E] [BorelSpace E]

/-- **Measurability.** The pullback of a continuous form along a chart measurable family `Df` of
linear maps along a continuous map `f` is chart measurable. -/
theorem IsChartMeasurableMFDeriv.isChartMeasurableForm_pullbackAlong [SecondCountableTopology E]
    [I.Boundaryless] (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω) :
    IsChartMeasurableForm I (RoughForm.pullbackAlong f Df ω) := by
  refine isChartMeasurableForm_iff.2 fun x₀ ↦
    aestronglyMeasurable_extChartAt_target_of_forall_chartPreimageDomain hf (J := J) fun y₀ ↦ ?_
  have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
  exact ((continuous_fst.compContinuousLinearMap continuous_snd).comp_aestronglyMeasurable
    (((continuousOn_inChartAt_comp hω hf x₀ y₀).aestronglyMeasurable hΩ).prodMk
      (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀))).congr
    (ae_restrict_of_forall_mem hΩ fun y hy ↦ (RoughForm.inChartAt_pullbackAlong ω hy).symm)

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [IsManifold I 1 M]

/-- **Independence of the weak differential.** The pullbacks of a form along two weak differentials
of a continuous map agree almost everywhere. -/
theorem HasWeakMFDerivMap.pullbackAlong_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) (ω : RoughForm J N F k) :
    ∀ᶠ x in Manifold.ae I M, RoughForm.pullbackAlong f Df ω x = RoughForm.pullbackAlong f Df' ω x :=
  (h.ae_eq hf h').mono fun _ hx ↦ RoughForm.pullbackAlong_congr hx ω

/-- **`C¹` maps.** For a `C¹` map `f`, the pullback along a weak differential is almost everywhere
the pullback `TauCeti.mpullback` along `f`. -/
theorem HasWeakMFDerivMap.pullbackAlong_ae_eq_mpullback [CompleteSpace E']
    (h : HasWeakMFDerivMap I J f Df) (hf : ContMDiff I J 1 f) (ω : RoughForm J N F k) :
    ∀ᶠ x in Manifold.ae I M, RoughForm.pullbackAlong f Df ω x = mpullback I J f ω x := by
  simpa only [RoughForm.pullbackAlong_mfderiv] using
    h.pullbackAlong_ae_eq hf.hasWeakMFDerivMap_mfderiv hf.continuous ω

variable [J.Boundaryless]

section Boundaryless

variable [I.Boundaryless]

/-- **Postcomposition.** If `Df` is a weak differential of the continuous map `f`, `g` is `C^n`,
`1 ≤ n`, and `D` is a weak differential of `g ∘ f`, then `(g ∘ f)^♯ω = f^♯(g^*ω)` almost
everywhere. -/
theorem HasWeakMFDerivMap.pullbackAlong_comp_ae_eq [CompleteSpace E''] [K.Boundaryless]
    [IsManifold K 1 P] {g : N → P} {n : WithTop ℕ∞}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K ((g ∘ f) x)}
    (hD : HasWeakMFDerivMap I K (g ∘ f) D) (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f)
    (hg : ContMDiff J K n g) (hn : 1 ≤ n) (ω : RoughForm K P F k) :
    ∀ᶠ x in Manifold.ae I M, RoughForm.pullbackAlong (g ∘ f) D ω x =
      RoughForm.pullbackAlong f Df (mpullback J K g ω) x := by
  simpa only [RoughForm.pullbackAlong_mfderiv_comp] using
    hD.pullbackAlong_ae_eq (h.contMDiff_comp hf hg hn) (hg.continuous.comp hf) ω

variable [CompleteSpace E']

/-- The pullback of a continuous form along a weak differential of a continuous map is chart
measurable. -/
theorem HasWeakMFDerivMap.isChartMeasurableForm_pullbackAlong (h : HasWeakMFDerivMap I J f Df)
    (hf : Continuous f) {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω) :
    IsChartMeasurableForm I (RoughForm.pullbackAlong f Df ω) :=
  (h.isChartMeasurableMFDeriv hf).isChartMeasurableForm_pullbackAlong hf hω

/-- **Integrability.** For `f` in `W^{1,p}_loc(M, N)` with weak differential `Df` and a continuous
`k`-form `ω` on `N`, the pullback `f^♯ω` is locally `L^{p/k}`. For `k = 0` and `p ≠ 0` the exponent
is `∞`. -/
theorem IsSobolevMap.memLpLocForm_pullbackAlong (hf : IsSobolevMap I J p f)
    (h : HasWeakMFDerivMap I J f Df) {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω) :
    MemLpLocForm I (p / k) (RoughForm.pullbackAlong f Df ω) := by
  refine memLpLocForm_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_
  have hc := hf.continuous
  -- Near `y`, read `f` in the charts at `x₀` and at the image of `y`.
  set y₀ := f ((extChartAt I x₀).symm y)
  have hΩ := isOpen_chartPreimageDomain (I := I) (J := J) hc x₀ y₀
  have hsub : chartPreimageDomain I J x₀ y₀ f ⊆ (extChartAt I x₀).target :=
    fun _ hz ↦ (mem_chartPreimageDomain.1 hz).1
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds
    (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)), ?_⟩
  have hT : MemLpLoc p (chartPreimageDomain I J x₀ y₀ f)
      (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
    (hf.memLpLoc_chartTangentHom h (IsManifold.chart_mem_maximalAtlas x₀)
      (IsManifold.chart_mem_maximalAtlas y₀)).mono_set <| interior_maximal (fun z hz ↦
        ⟨hsub hz, (symm_mem_chartAt_source_of_mem_chartPreimageDomain hz).2⟩) hΩ
  -- The coefficient of `ω` is continuous, hence locally bounded.
  have hω' := (continuousOn_inChartAt_comp (I := I) hω hc x₀ y₀).norm
  refine ((hT.norm_pow_div k).continuousOn_smul hω').of_le
    ((isChartMeasurableForm_iff.1 (h.isChartMeasurableForm_pullbackAlong hc hω) x₀).mono_set hsub)
    (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz ↦ ?_)
  rw [RoughForm.inChartAt_pullbackAlong ω hz, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  exact (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans_eq
    (by rw [Fintype.card_fin])

/-- For `f` in `W^{1,p}_loc(M, N)` and a continuous `k`-form `ω` on `N`, the comass of `f^♯ω` for
compatible continuous tangent norms is a locally `L^{p/k}` function. -/
theorem IsSobolevMap.memLpLocM_comass_pullbackAlong (hf : IsSobolevMap I J p f)
    (h : HasWeakMFDerivMap I J f Df) {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω)
    {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} (hν : IsContinuousTangentNorm I M ν) :
    MemLpLocM I (p / k) (RoughForm.comass ν (RoughForm.pullbackAlong f Df ω)) :=
  (memLpLocForm_iff_memLpLocM_comass (h.isChartMeasurableForm_pullbackAlong hf.continuous hω)
    hν).1 (hf.memLpLocForm_pullbackAlong h hω)

end Boundaryless

omit [FiniteDimensional ℝ E] in
/-- **Precomposition with a submersion.** If `Df` is a weak differential of the continuous map `f`,
`θ : P → M` is a `C^n` submersion, `1 ≤ n`, and `D` is a weak differential of `f ∘ θ`, then
`(f ∘ θ)^♯ω = θ^*(f^♯ω)` almost everywhere. -/
theorem HasWeakMFDerivMap.pullbackAlong_comp_submersion_ae_eq [K.Boundaryless] [MeasureSpace E'']
    [FiniteDimensional ℝ E''] [BorelSpace E''] [(volume : Measure E'').IsAddHaarMeasure]
    [IsManifold K 1 P] {θ : P → M} {n : WithTop ℕ∞}
    {D : (x : P) → TangentSpace K x →L[ℝ] TangentSpace J ((f ∘ θ) x)}
    (hD : HasWeakMFDerivMap K J (f ∘ θ) D) (h : HasWeakMFDerivMap I J f Df) (hf : Continuous f)
    (hθ : Manifold.IsSubmersion K I n θ) (hn : 1 ≤ n) (ω : RoughForm J N F k) :
    ∀ᶠ x in Manifold.ae K P, RoughForm.pullbackAlong (f ∘ θ) D ω x =
      mpullback K I θ (RoughForm.pullbackAlong f Df ω) x := by
  simpa only [RoughForm.pullbackAlong_comp_mfderiv] using
    hD.pullbackAlong_ae_eq (h.comp_isSubmersion hf hθ hn) (hf.comp hθ.contMDiff.continuous) ω

end TauCeti
