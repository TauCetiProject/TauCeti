/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv.Norm

/-!
# Differential norms for comparable tangent norms and density measures

Let `f : M → N` be a map between manifolds and `Df x : T_xM →L[ℝ] T_{f x}N` a family of linear maps
along `f`, such as a weak differential. Its norm `‖Df‖` (`TauCeti.mfderivNorm`) depends on tangent
norms `ν` on `M` and `ν'` on `N`, and the `Lᵖ` norm of `‖Df‖` depends moreover on a measure `μ` on
`M`. This file compares two choices `(ν, ν', μ)` and `(ν₂, ν₂', μ₂)`. The measure is independent of
the tangent norms, neither norm need come from an inner product, and `N` may be modelled on a Banach
space.

If `ν ≤ a • ν₂` and `ν₂' ≤ b • ν'`, then `‖Df‖₂ ≤ a * b * ‖Df‖`
(`TauCeti.mfderivNorm_le_mul_mfderivNorm`). If `μ₂` is moreover `μ` weighted by a density `ρ`, then
the `Lᵖ` norm of `‖Df‖₂` for `μ₂` is at most `C ^ (1 / p) * (a * b)` times that of `‖Df‖` for `μ`
where `ρ ≤ C`, and, with the reverse bounds on the tangent norms, at least `c ^ (1 / p) / (a * b)`
times it where `c ≤ ρ`. Each bound assumes that the norm of the differential on its smaller side is
almost everywhere strongly measurable. For `p = ∞` the density factors are `1`, by the conventions
`1 / ∞ = 0` and `c ^ 0 = 1`.

## Main results

* `TauCeti.eLpNorm_mfderivNorm_le_of_le_smul`,
  `TauCeti.rpow_div_mul_eLpNorm_mfderivNorm_le_of_smul_le`: the comparison for two measures one of
  which is bounded by a multiple of the other. The bounds on the tangent norms are needed almost
  everywhere, those on `N` along the map `f`; `f` need not be continuous.
* `TauCeti.eLpNorm_mfderivNorm_restrict_withDensity_le`,
  `TauCeti.rpow_div_mul_eLpNorm_mfderivNorm_restrict_le`: the case of a density `ρ` bounded above or
  below on a measurable set.
* `TauCeti.exists_forall_eLpNorm_mfderivNorm_le_of_isCompact`: on a compact set `K` on which `f` is
  continuous, any two choices of compatible continuous tangent norms and positive continuous density
  measures give `Lᵖ` norms that are bounded by multiples of each other, uniformly in the `Df` whose
  norm on the smaller side is almost everywhere strongly measurable.
* `TauCeti.memLp_restrict_mfderivNorm_iff_of_isCompact`, `TauCeti.memLpLocM_mfderivNorm_iff`: for
  continuous `f` and chart measurable `Df`, such as a weak differential, whether `‖Df‖` is in `Lᵖ`
  on a compact set, or locally `Lᵖ`, does not depend on the choices.
* `TauCeti.memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartTangentHom`: for continuous `f` and chart
  measurable `Df`, the norm `‖Df‖` is locally `Lᵖ` exactly when the chart expressions of `Df` are.

## References

* P. Hajłasz, *Sobolev mappings between manifolds and metric spaces*, in *Sobolev Spaces in
  Mathematics I*, Int. Math. Ser. 8, Springer, 2009, §1, p. 187 (Riemannian metrics on a compact
  manifold are equivalent).
-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}
  {p : ℝ≥0∞} {a b : ℝ≥0}

section Measure

variable [MeasurableSpace M] {μ μ₂ : Measure M}

/-! ### Two measures -/

section

variable (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν')
include hν hν'

/-- The pointwise comparison of `‖Df‖` for two pairs of tangent norms, almost everywhere. -/
private theorem ae_enorm_mfderivNorm_le (h : ∀ᵐ x ∂μ, ν x ≤ a • ν₂ x)
    (h' : ∀ᵐ x ∂μ, ν₂' (f x) ≤ b • ν' (f x)) :
    ∀ᵐ x ∂μ, ‖mfderivNorm ν₂ ν₂' f Df x‖ₑ ≤ (a * b : ℝ≥0) * ‖mfderivNorm ν ν' f Df x‖ₑ := by
  filter_upwards [h, h'] with x hx hx'
  rw [Real.eNorm_of_nonneg (mfderivNorm_nonneg x), Real.eNorm_of_nonneg (mfderivNorm_nonneg x),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), NNReal.coe_mul]
  exact ENNReal.ofReal_le_ofReal (mfderivNorm_le_mul_mfderivNorm hν hν' hx hx')

/-- **Upper comparison.** Suppose `μ₂ ≤ C • μ` and, almost everywhere for `μ₂`, `ν x ≤ a • ν₂ x` and
`ν₂' (f x) ≤ b • ν' (f x)`. If `‖Df‖` for `ν₂` and `ν₂'` is almost everywhere strongly measurable
for `μ₂`, then its `Lᵖ(μ₂)` norm is at most `C ^ (1 / p) * (a * b)` times the `Lᵖ(μ)` norm of `‖Df‖`
for `ν` and `ν'`. -/
theorem eLpNorm_mfderivNorm_le_of_le_smul {C : ℝ≥0∞} (hμ : μ₂ ≤ C • μ)
    (h : ∀ᵐ x ∂μ₂, ν x ≤ a • ν₂ x) (h' : ∀ᵐ x ∂μ₂, ν₂' (f x) ≤ b • ν' (f x))
    (hm : AEStronglyMeasurable (mfderivNorm ν₂ ν₂' f Df) μ₂) :
    eLpNorm (mfderivNorm ν₂ ν₂' f Df) p μ₂ ≤
      C ^ (1 / p).toReal * (a * b) * eLpNorm (mfderivNorm ν ν' f Df) p μ := by
  calc eLpNorm (mfderivNorm ν₂ ν₂' f Df) p μ₂
      ≤ (a * b : ℝ≥0) * eLpNorm (mfderivNorm ν ν' f Df) p μ₂ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hm (ae_enorm_mfderivNorm_le hν hν' h h') p
    _ ≤ (a * b : ℝ≥0) * (C ^ (1 / p).toReal • eLpNorm (mfderivNorm ν ν' f Df) p μ) := by
        gcongr
        exact eLpNorm_le_of_measure_le_smul hμ
    _ = C ^ (1 / p).toReal * (a * b) * eLpNorm (mfderivNorm ν ν' f Df) p μ := by
        rw [smul_eq_mul, ENNReal.coe_mul]
        ring

/-- Under the hypotheses of `TauCeti.eLpNorm_mfderivNorm_le_of_le_smul`, if `‖Df‖` is in `Lᵖ(μ)` for
`ν` and `ν'`, then it is in `Lᵖ(μ₂)` for `ν₂` and `ν₂'`. -/
theorem memLp_mfderivNorm_of_le_smul {C : ℝ≥0∞} (hC : C ≠ ∞) (hμ : μ₂ ≤ C • μ)
    (h : ∀ᵐ x ∂μ₂, ν x ≤ a • ν₂ x) (h' : ∀ᵐ x ∂μ₂, ν₂' (f x) ≤ b • ν' (f x))
    (hm : AEStronglyMeasurable (mfderivNorm ν₂ ν₂' f Df) μ₂)
    (hL : MemLp (mfderivNorm ν ν' f Df) p μ) : MemLp (mfderivNorm ν₂ ν₂' f Df) p μ₂ := by
  refine (hL.of_measure_le_smul hC hμ).of_le_mul (c := a * b) hm ?_
  filter_upwards [h, h'] with x hx hx'
  rw [Real.norm_of_nonneg (mfderivNorm_nonneg x), Real.norm_of_nonneg (mfderivNorm_nonneg x)]
  exact mfderivNorm_le_mul_mfderivNorm hν hν' hx hx'

/-- **Upper comparison for a density.** On a measurable set `s`, let `ρ ≤ C`, `ν x ≤ a • ν₂ x` and
`ν₂' (f x) ≤ b • ν' (f x)`. If `‖Df‖` for `ν₂` and `ν₂'` is almost everywhere strongly measurable on
`s` for the measure `ρ μ`, then its `Lᵖ` norm on `s` for `ρ μ` is at most `C ^ (1 / p) * (a * b)`
times that of `‖Df‖` for `ν`, `ν'` and `μ`. -/
theorem eLpNorm_mfderivNorm_restrict_withDensity_le {ρ : M → ℝ≥0∞} {C : ℝ≥0∞} {s : Set M}
    (hs : MeasurableSet s) (hρ : ∀ x ∈ s, ρ x ≤ C) (h : ∀ x ∈ s, ν x ≤ a • ν₂ x)
    (h' : ∀ x ∈ s, ν₂' (f x) ≤ b • ν' (f x))
    (hm : AEStronglyMeasurable (mfderivNorm ν₂ ν₂' f Df) ((μ.withDensity ρ).restrict s)) :
    eLpNorm (mfderivNorm ν₂ ν₂' f Df) p ((μ.withDensity ρ).restrict s) ≤
      C ^ (1 / p).toReal * (a * b) * eLpNorm (mfderivNorm ν ν' f Df) p (μ.restrict s) := by
  refine eLpNorm_mfderivNorm_le_of_le_smul hν hν' ?_ (ae_restrict_of_forall_mem hs h)
    (ae_restrict_of_forall_mem hs h') hm
  rw [restrict_withDensity hs, ← withDensity_const]
  exact withDensity_mono (ae_restrict_of_forall_mem hs hρ)

end

section

variable (hν₂ : IsContinuousTangentNorm I M ν₂) (hν₂' : IsContinuousTangentNorm J N ν₂')
include hν₂ hν₂'

/-- **Lower comparison.** Suppose `c • μ ≤ μ₂` with `c ≠ 0` and, almost everywhere for `μ`,
`ν₂ x ≤ a • ν x` and `ν' (f x) ≤ b • ν₂' (f x)`. If `‖Df‖` for `ν` and `ν'` is almost everywhere
strongly measurable for `μ`, then the `Lᵖ(μ₂)` norm of `‖Df‖` for `ν₂` and `ν₂'` is at least
`c ^ (1 / p) / (a * b)` times the `Lᵖ(μ)` norm of `‖Df‖` for `ν` and `ν'`. -/
theorem rpow_div_mul_eLpNorm_mfderivNorm_le_of_smul_le {c : ℝ≥0∞} (hc : c ≠ 0) (hμ : c • μ ≤ μ₂)
    (h : ∀ᵐ x ∂μ, ν₂ x ≤ a • ν x) (h' : ∀ᵐ x ∂μ, ν' (f x) ≤ b • ν₂' (f x))
    (hm : AEStronglyMeasurable (mfderivNorm ν ν' f Df) μ) :
    c ^ (1 / p).toReal / (a * b) * eLpNorm (mfderivNorm ν ν' f Df) p μ ≤
      eLpNorm (mfderivNorm ν₂ ν₂' f Df) p μ₂ := by
  rw [ENNReal.mul_comm_div, ← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul' ?_
  calc c ^ (1 / p).toReal * eLpNorm (mfderivNorm ν ν' f Df) p μ
      ≤ c ^ (1 / p).toReal * ((a * b : ℝ≥0) * eLpNorm (mfderivNorm ν₂ ν₂' f Df) p μ) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hm (ae_enorm_mfderivNorm_le hν₂ hν₂' h h') p
    _ = (a * b : ℝ≥0) * eLpNorm (mfderivNorm ν₂ ν₂' f Df) p (c • μ) := by
        rw [eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]
        ring
    _ ≤ a * b * eLpNorm (mfderivNorm ν₂ ν₂' f Df) p μ₂ := by
        rw [ENNReal.coe_mul]
        gcongr

/-- **Lower comparison for a density.** On a measurable set `s`, let `c ≤ ρ` with `c ≠ 0`,
`ν₂ x ≤ a • ν x` and `ν' (f x) ≤ b • ν₂' (f x)`. If `‖Df‖` for `ν` and `ν'` is almost everywhere
strongly measurable on `s` for `μ`, then the `Lᵖ` norm on `s` of `‖Df‖` for `ν₂`, `ν₂'` and the
measure `ρ μ` is at least `c ^ (1 / p) / (a * b)` times that for `ν`, `ν'` and `μ`. -/
theorem rpow_div_mul_eLpNorm_mfderivNorm_restrict_le {ρ : M → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0)
    {s : Set M} (hs : MeasurableSet s) (hρ : ∀ x ∈ s, c ≤ ρ x) (h : ∀ x ∈ s, ν₂ x ≤ a • ν x)
    (h' : ∀ x ∈ s, ν' (f x) ≤ b • ν₂' (f x))
    (hm : AEStronglyMeasurable (mfderivNorm ν ν' f Df) (μ.restrict s)) :
    c ^ (1 / p).toReal / (a * b) * eLpNorm (mfderivNorm ν ν' f Df) p (μ.restrict s) ≤
      eLpNorm (mfderivNorm ν₂ ν₂' f Df) p ((μ.withDensity ρ).restrict s) := by
  refine rpow_div_mul_eLpNorm_mfderivNorm_le_of_smul_le hν₂ hν₂' hc ?_
    (ae_restrict_of_forall_mem hs h) (ae_restrict_of_forall_mem hs h') hm
  rw [restrict_withDensity hs, ← withDensity_const]
  exact withDensity_mono (ae_restrict_of_forall_mem hs hρ)

end

end Measure

/-! ### Compact sets and local `Lᵖ` classes -/

section Compact

variable (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
  (hν' : IsContinuousTangentNorm J N ν') (hν₂' : IsContinuousTangentNorm J N ν₂')
include hν hν₂ hν' hν₂'

/-- On a compact set on which `f` is continuous, any two pairs of compatible continuous tangent
norms are comparable, those on `N` along `f`. -/
theorem exists_forall_le_smul_and_comp_le_smul_of_isCompact {K : Set M} (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    ∃ a b : ℝ≥0, ∀ x ∈ K, ν x ≤ a • ν₂ x ∧ ν₂' (f x) ≤ b • ν' (f x) := by
  obtain ⟨a, ha⟩ := hν.exists_forall_le_smul_of_isCompact hν₂ hK
  obtain ⟨b, hb⟩ := hν₂'.exists_forall_le_smul_of_isCompact hν' (hK.image_of_continuousOn hf)
  exact ⟨a, b, fun x hx ↦ ⟨ha x hx, hb _ (mem_image_of_mem f hx)⟩⟩

section Density

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {μ μ₂ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
  (hμ₂ : IsPositiveDensityMeasure I μ₂)
include hμ hμ₂

/-- **Comparison on compact sets.** Let `f` be continuous on the compact set `K`. For any two
choices of compatible continuous tangent norms on `M` and `N` and of positive continuous density
measures on `M` there is a constant `A` such that, for every `Df` whose norm `‖Df‖` for the second
choice is almost everywhere strongly measurable on `K`, the `Lᵖ` norm of `‖Df‖` on `K` for the
second choice is at most `A` times that for the first. -/
theorem exists_forall_eLpNorm_mfderivNorm_le_of_isCompact {K : Set M} (hK : IsCompact K)
    (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    ∃ A : ℝ≥0, ∀ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
      AEStronglyMeasurable (mfderivNorm ν₂ ν₂' f Df) (μ₂.restrict K) →
        eLpNorm (mfderivNorm ν₂ ν₂' f Df) p (μ₂.restrict K) ≤
          A * eLpNorm (mfderivNorm ν ν' f Df) p (μ.restrict K) := by
  obtain ⟨a, b, hab⟩ :=
    exists_forall_le_smul_and_comp_le_smul_of_isCompact hν hν₂ hν' hν₂' hK hf
  obtain ⟨C, hC⟩ := hμ.exists_restrict_le_smul_of_isCompact hμ₂ hK
  refine ⟨C ^ (1 / p).toReal * (a * b), fun Df hm ↦ ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ ENNReal.toReal_nonneg]
  exact eLpNorm_mfderivNorm_le_of_le_smul hν hν' hC
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ (hab x hx).1)
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ (hab x hx).2) hm

end Density

variable [MeasureSpace E] [BorelSpace E]

section Density

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {μ μ₂ : Measure M}

/-- **Independence of the choices on compact sets.** For a continuous map `f` and a chart measurable
family `Df` along `f`, whether `‖Df‖` is in `Lᵖ` on a compact set depends neither on the compatible
continuous tangent norms nor on the positive continuous density measure. -/
theorem memLp_restrict_mfderivNorm_iff_of_isCompact (hμ : IsPositiveDensityMeasure I μ)
    (hμ₂ : IsPositiveDensityMeasure I μ₂) (hDf : IsChartMeasurableMFDeriv I J f Df)
    (hf : Continuous f) {K : Set M} (hK : IsCompact K) :
    MemLp (mfderivNorm ν ν' f Df) p (μ.restrict K) ↔
      MemLp (mfderivNorm ν₂ ν₂' f Df) p (μ₂.restrict K) := by
  -- The two directions are the same statement for exchanged choices.
  have key {ν ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)}
      {ν' ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)} {μ μ₂ : Measure M}
      (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
      (hν' : IsContinuousTangentNorm J N ν') (hν₂' : IsContinuousTangentNorm J N ν₂')
      (hμ : IsPositiveDensityMeasure I μ) (hμ₂ : IsPositiveDensityMeasure I μ₂)
      (hL : MemLp (mfderivNorm ν ν' f Df) p (μ.restrict K)) :
      MemLp (mfderivNorm ν₂ ν₂' f Df) p (μ₂.restrict K) := by
    obtain ⟨a, b, hab⟩ :=
      exists_forall_le_smul_and_comp_le_smul_of_isCompact hν hν₂ hν' hν₂' hK hf.continuousOn
    obtain ⟨C, hC⟩ := hμ.exists_restrict_le_smul_of_isCompact hμ₂ hK
    exact memLp_mfderivNorm_of_le_smul hν hν' (C := C) ENNReal.coe_ne_top hC
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ (hab x hx).1)
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ (hab x hx).2)
      (hμ₂.aemeasurable_restrict_of_isCompact
        (hDf.isChartAEMeasurableMap_mfderivNorm hf hν₂ hν₂') hK).aestronglyMeasurable hL
  exact ⟨key hν hν₂ hν' hν₂' hμ hμ₂, key hν₂ hν hν₂' hν' hμ₂ hμ⟩

end Density

/-- **Independence of the local class.** For a continuous map `f` and a chart measurable family `Df`
along `f`, such as a weak differential, whether `‖Df‖` is locally `Lᵖ` does not depend on the
compatible continuous tangent norms on `M` and `N`. By
`TauCeti.IsPositiveDensityMeasure.memLpLocM_iff` the condition can be tested on compact sets with
any positive continuous density measure. -/
theorem memLpLocM_mfderivNorm_iff [SecondCountableTopology E]
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f) :
    MemLpLocM I p (mfderivNorm ν ν' f Df) ↔ MemLpLocM I p (mfderivNorm ν₂ ν₂' f Df) := by
  have key {ν ν₂ : ∀ x : M, Seminorm ℝ (TangentSpace I x)}
      {ν' ν₂' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}
      (hν : IsContinuousTangentNorm I M ν) (hν₂ : IsContinuousTangentNorm I M ν₂)
      (hν' : IsContinuousTangentNorm J N ν') (hν₂' : IsContinuousTangentNorm J N ν₂')
      (hL : MemLpLocM I p (mfderivNorm ν ν' f Df)) : MemLpLocM I p (mfderivNorm ν₂ ν₂' f Df) := by
    refine memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff.2 fun K hKs hK ↦ ?_
    -- Compare the norms on the compact subset of `M` that `K` parametrizes.
    obtain ⟨a, b, hab⟩ := exists_forall_le_smul_and_comp_le_smul_of_isCompact hν hν₂ hν' hν₂'
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKs)) hf.continuousOn
    refine (memLpLoc_iff.1 (memLpLocM_iff.1 hL x₀) K hKs hK).of_le_mul (c := a * b)
      ((isChartAEMeasurableMap_iff.1 (hDf.isChartAEMeasurableMap_mfderivNorm hf hν₂ hν₂')
        x₀).aestronglyMeasurable.mono_set hKs)
      (ae_restrict_of_forall_mem hK.measurableSet fun y hy ↦ ?_)
    obtain ⟨h, h'⟩ := hab _ (mem_image_of_mem _ hy)
    rw [Function.comp_apply, Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _),
      Real.norm_of_nonneg (mfderivNorm_nonneg _)]
    exact mfderivNorm_le_mul_mfderivNorm hν hν' h h'
  exact ⟨key hν hν₂ hν' hν₂', key hν₂ hν hν₂' hν'⟩

end Compact

/-- **The `Lᵖ` condition in charts.** For a continuous map `f` and a chart measurable family `Df`
along `f`, the norm `‖Df‖` is locally `Lᵖ` exactly when the expression of `Df` in every pair of
preferred charts is locally `Lᵖ` on the part of the source chart that `f` maps into the target
chart. -/
theorem memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartTangentHom [MeasureSpace E] [BorelSpace E]
    [SecondCountableTopology E] [I.Boundaryless] (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') (hDf : IsChartMeasurableMFDeriv I J f Df)
    (hf : Continuous f) :
    MemLpLocM I p (mfderivNorm ν ν' f Df) ↔ ∀ (x₀ : M) (y₀ : N),
      MemLpLoc p (chartPreimageDomain I J x₀ y₀ f)
        (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) := by
  refine ⟨fun hL x₀ y₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_,
    fun hL ↦ memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_⟩
  · obtain ⟨V, hVΩ, hVo, hyV, c, hc, C, hb⟩ :=
      exists_isOpen_bounds_mfderivNorm (Df := Df) hν hν' hf hy
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    refine (((memLpLocM_iff.1 hL x₀).mono_set fun z hz ↦
      (mem_chartPreimageDomain.1 (hVΩ hz)).1).const_smul c⁻¹).of_le
      ((isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀).mono_set hVΩ)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _),
      Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hc]
    exact (hb z hz).1
  · obtain ⟨V, hVΩ, hVo, hyV, c, -, C, hb⟩ :=
      exists_isOpen_bounds_mfderivNorm (Df := Df) (y₀ := f ((extChartAt I x₀).symm y)) hν hν' hf
        (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    have hN := (isChartAEMeasurableMap_iff.1
      (hDf.isChartAEMeasurableMap_mfderivNorm hf hν hν') x₀).aestronglyMeasurable
    refine (((hL x₀ _).mono_set hVΩ).const_smul C).of_le
      (hN.mono_set fun z hz ↦ (mem_chartPreimageDomain.1 (hVΩ hz)).1)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _), Pi.smul_apply, norm_smul]
    exact (hb z hz).2.trans (by gcongr; exact Real.le_norm_self C)

end TauCeti
