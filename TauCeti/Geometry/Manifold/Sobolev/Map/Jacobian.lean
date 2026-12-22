/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.Riemannian.Jacobian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# The Jacobian of a Sobolev map between oriented Riemannian manifolds

Let `M` and `N` be oriented Riemannian manifolds of the same dimension `n`, and let `Df` be a weak
differential of a map `f : M → N`. This file studies the Jacobian
`TauCeti.orientedJacobianAlong oM oN f Df`, written `J_f` below, of such a `Df`.

## Main results

* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_orientedJacobianAlong`: measurability,
  in particular for a weak differential.
* `TauCeti.HasWeakMFDerivMap.orientedJacobianAlong_ae_eq`: `J_f` does not depend on the choice of
  the weak differential, almost everywhere, and
  `TauCeti.HasWeakMFDerivMap.orientedJacobianAlong_ae_eq_mfderiv`: for a `C¹` map it is almost
  everywhere the Jacobian of `mfderiv f`.
* `TauCeti.HasWeakMFDerivMap.orientedJacobianAlong_comp_ae_eq`: `J_{g ∘ f} = J_g(f) J_f` almost
  everywhere, for a `C¹` map `g` and arbitrary weak differentials of `f` and `g ∘ f`.
* `TauCeti.IsSobolevMap.memLpLocM_orientedJacobianAlong`: for `f` in `W^{1,p}_loc(M, N)`, `J_f` is
  locally `L^q` whenever `q n ≤ p`, and `TauCeti.IsSobolevMap.integrableOn_orientedJacobianAlong`:
  it is integrable on compact sets for the Riemannian volume if `n ≤ p`.

## Implementation notes

Neither the frame of a chart nor the two charts need be positively oriented for measurability: on
the part of a chart that `f` maps into a chart, `J_f` is a continuous function times the determinant
of the chart expression of `Df` (`TauCeti.exists_orientedJacobianAlong_extChartAt_symm_eq`).
-/

public section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {f : M → N} {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [RiemannianBundle fun y : N ↦ TangentSpace J y]
  [MeasureSpace E] [BorelSpace E]

section Chart

variable [I.Boundaryless] [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y]

/-- **Measurability.** For continuous metrics, a continuous map `f` and a chart measurable family
`Df` along `f`, in particular a weak differential, the Jacobian is chart almost-everywhere
measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_orientedJacobianAlong
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) :
    IsChartAEMeasurableMap I (orientedJacobianAlong oM oN f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ ?_
  have hpart (y₀ : N) : AEMeasurable (orientedJacobianAlong oM oN f Df ∘ (extChartAt I x₀).symm)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ f)) := by
    have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
    obtain ⟨C, r, hr, h⟩ := exists_orientedJacobianAlong_extChartAt_symm_eq oM oN hf x₀ y₀
    have hT := isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀
    exact ((hr.aestronglyMeasurable hΩ).mul
      ((ContinuousLinearMap.continuous_det.comp
        (continuous_const.clm_comp continuous_id)).comp_aestronglyMeasurable hT)).aemeasurable.congr
        (ae_restrict_of_forall_mem hΩ fun y hy ↦ (h Df hy).symm)
  -- Countably many such parts cover the chart target.
  obtain ⟨t, -, ht, hcover⟩ := countable_cover_nhdsWithin
    (f := fun y ↦ chartPreimageDomain I J x₀ (f ((extChartAt I x₀).symm y)) f)
    (s := (extChartAt I x₀).target) fun y hy ↦ mem_nhdsWithin_of_mem_nhds <|
      (isOpen_chartPreimageDomain hf x₀ _).mem_nhds
        (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
  have := ht.to_subtype
  rw [biUnion_eq_iUnion] at hcover
  exact (AEMeasurable.iUnion fun y : t ↦ hpart _).mono_set hcover

end Chart

section Haar

variable [(volume : Measure E).IsAddHaarMeasure]

/-- The Jacobian of a weak differential does not depend, almost everywhere, on the choice of the
weak differential. -/
theorem HasWeakMFDerivMap.orientedJacobianAlong_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) :
    orientedJacobianAlong oM oN f Df =ᶠ[Manifold.ae I M] orientedJacobianAlong oM oN f Df' := by
  filter_upwards [h.ae_eq hf h'] with x hx
  rw [orientedJacobianAlong_apply, orientedJacobianAlong_apply, hx]

/-- For a `C¹` map, the Jacobian of every weak differential is that of `mfderiv f`, almost
everywhere. -/
theorem HasWeakMFDerivMap.orientedJacobianAlong_ae_eq_mfderiv (h : HasWeakMFDerivMap I J f Df)
    (hf : ContMDiff I J 1 f) :
    orientedJacobianAlong oM oN f Df =ᶠ[Manifold.ae I M]
      orientedJacobianAlong oM oN f fun x ↦ mfderiv I J f x :=
  have := FiniteDimensional.completeSpace ℝ E'
  h.orientedJacobianAlong_ae_eq hf.hasWeakMFDerivMap_mfderiv hf.continuous

variable [I.Boundaryless] [J.Boundaryless]

/-- **The chain rule for Jacobians.** If `g` is `C¹`, then for all weak differentials `Df` of `f`
and `D` of `g ∘ f`, the Jacobian of `D` is `J_g (f x) * J_f x` for almost every `x`. -/
theorem HasWeakMFDerivMap.orientedJacobianAlong_comp_ae_eq {E'' H'' P : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [K.Boundaryless] [TopologicalSpace P] [ChartedSpace H'' P]
    [IsManifold K 1 P] [RiemannianBundle fun z : P ↦ TangentSpace K z]
    {oP : Manifold.Orientation K P (Fin n)} {g : N → P}
    {D : (x : M) → TangentSpace I x →L[ℝ] TangentSpace K (g (f x))}
    (h : HasWeakMFDerivMap I J f Df) (hD : HasWeakMFDerivMap I K (g ∘ f) D) (hf : Continuous f)
    (hg : ContMDiff J K 1 g) :
    orientedJacobianAlong oM oP (g ∘ f) D =ᶠ[Manifold.ae I M] fun x ↦
      orientedJacobianAlong oN oP g (fun y ↦ mfderiv J K g y) (f x) *
        orientedJacobianAlong oM oN f Df x := by
  have := FiniteDimensional.completeSpace ℝ E''
  exact (hD.orientedJacobianAlong_ae_eq (h.contMDiff_comp hf hg le_rfl)
    (hg.continuous.comp hf)).trans (Eventually.of_forall fun x ↦ orientedJacobianAlong_comp _ x)

variable [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E' fun y : N ↦ TangentSpace J y] {p q : ℝ≥0∞}

/-- **Local integrability of the Jacobian.** For `f` in `W^{1,p}_loc(M, N)`, the Jacobian of a weak
differential is locally `L^q` whenever `q * n ≤ p`. -/
theorem IsSobolevMap.memLpLocM_orientedJacobianAlong (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hq : q * n ≤ p) :
    MemLpLocM I q (orientedJacobianAlong oM oN f Df) := by
  have := FiniteDimensional.completeSpace ℝ E'
  have hmeas :=
    (hDf.isChartMeasurableMFDeriv hf.continuous).isChartAEMeasurableMap_orientedJacobianAlong
      (oM := oM) (oN := oN) hf.continuous
  refine memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_
  set y₀ := f ((extChartAt I x₀).symm y)
  have hΩ := isOpen_chartPreimageDomain (I := I) (J := J) hf.continuous x₀ y₀
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds
    (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)), ?_⟩
  obtain ⟨C, r, hr, h⟩ := exists_orientedJacobianAlong_extChartAt_symm_eq oM oN hf.continuous x₀ y₀
  have hT : MemLpLoc (q * n) (chartPreimageDomain I J x₀ y₀ f)
      (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
    ((hf.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
      (IsManifold.chart_mem_maximalAtlas y₀)).mono_set (interior_maximal (fun z hz ↦ by
        have h := mem_chartPreimageDomain.1 hz
        rw [extChartAt_source] at h
        exact h) hΩ)).mono_exponent hq
  -- The `n`-th power of the norm of the chart expression is locally `L^q`.
  have hpow : MemLpLoc q (chartPreimageDomain I J x₀ y₀ f) fun z ↦
      ‖chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df z‖ ^ n := by
    refine memLpLoc_iff.2 fun K hK hKc ↦ ?_
    by_cases hn : n = 0
    · have : IsFiniteMeasure ((volume : Measure E).restrict K) :=
        isFiniteMeasure_restrict.2 hKc.measure_ne_top
      simpa only [hn, pow_zero] using memLp_const (1 : ℝ)
    · have h := (memLpLoc_iff.1 hT K hK hKc).norm_rpow_div (q := n) (.inr (by exact_mod_cast hn))
        (ENNReal.natCast_ne_top n)
      rwa [ENNReal.mul_div_cancel_right (by exact_mod_cast hn) (ENNReal.natCast_ne_top n),
        ENNReal.toReal_natCast, funext fun z ↦ Real.rpow_natCast _ n] at h
  refine ((hpow.const_smul (‖C‖ ^ n)).continuousOn_smul hr).of_le
    ((isChartAEMeasurableMap_iff.1 hmeas x₀).aestronglyMeasurable.mono_set
      fun z hz ↦ (mem_chartPreimageDomain.1 hz).1)
    (ae_restrict_of_forall_mem hΩ.measurableSet fun z hz ↦ ?_)
  have hdim : finrank ℝ E = n := by simpa using oM.card_eq.symm
  have hdet := (C ∘L chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df
    z).norm_det_le_opNorm_pow.trans
      (pow_le_pow_left₀ (norm_nonneg _) (C.opNorm_comp_le _) _)
  rw [hdim, mul_pow] at hdet
  rw [h Df hz]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, norm_norm]
  gcongr

/-- **Integrability of the Jacobian on compact sets.** For `f` in `W^{1,p}_loc(M, N)` with `n ≤ p`,
the Jacobian of a weak differential is integrable on compact sets for the Riemannian volume. -/
theorem IsSobolevMap.integrableOn_orientedJacobianAlong [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hp : n ≤ p) {K : Set M} (hK : IsCompact K) :
    IntegrableOn (orientedJacobianAlong oM oN f Df) K (riemannianVolume I M) :=
  memLp_one_iff_integrable.1 <| memLpLoc_iff.1
    (isPositiveDensityMeasure_riemannianVolume.memLpLocM_iff.1
      (hf.memLpLocM_orientedJacobianAlong hDf (q := 1) (by rwa [one_mul]))) K (subset_univ K) hK

end Haar

end TauCeti
