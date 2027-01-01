/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Density
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Measures carried by a rectifiable set are determined by their density

Let `Γ` be a countably `k`-rectifiable subset of a finite-dimensional real inner product space `V`,
and let `μ` be a measure on `V`. Then the `k`-dimensional density `Θ^k(μ, x)` exists, in `[0, ∞]`,
at `μHE[k]`-almost every `x ∈ Γ`. If `μ` is finite near every point of `Γ`, is carried by `Γ` and
has finite upper density at `μ`-almost every point, then `μ` is absolutely continuous with respect
to `μHE[k]⌞Γ` and is recovered from its density: `μ = Θ^k(μ, ·) μHE[k]⌞Γ`. No measurability of `Γ`
is assumed.

## Main results

* `TauCeti.CountablyRectifiable.ae_hasDensity_rnDeriv`: if `μ` is locally finite, its density at
  almost every point of `Γ` is its Radon-Nikodym derivative with respect to `μHE[k]⌞Γ`.
* `TauCeti.CountablyRectifiable.ae_hasDensity_upperDensity`: the density of `μ` exists at almost
  every point of `Γ`.
* `TauCeti.CountablyRectifiable.eq_withDensity_upperDensity`: `μ = Θ^k(μ, ·) μHE[k]⌞Γ`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11.
-/

public section

open MeasureTheory Measure Metric Set Filter Topology TopologicalSpace Module
open scoped ENNReal

namespace TauCeti.CountablyRectifiable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ} {Γ : Set V} {μ : Measure V}

/-- The case of `ae_hasDensity_rnDeriv` in which `Γ` is measurable and has finite measure. -/
private theorem ae_hasDensity_rnDeriv_of_isFiniteMeasure [IsLocallyFiniteMeasure μ]
    (hΓ : CountablyRectifiable k Γ) (hΓm : NullMeasurableSet Γ μHE[k])
    [IsFiniteMeasure (μHE[k].restrict Γ)] :
    ∀ᵐ x ∂μHE[k].restrict Γ, μ.HasDensity k x (μ.rnDeriv (μHE[k].restrict Γ) x) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ (μHE[k].restrict Γ),
    (ae_restrict_iff'₀ hΓm).2
      (hΓ.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hΓm)] with x hx hx'
  rw [hasDensity_iff_tendsto_closedEBall]
  have h := ENNReal.Tendsto.mul hx (.inr ENNReal.one_ne_top) hx' (.inl one_ne_zero)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hx'.eventually_ne one_ne_zero, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hne : μHE[k] (Γ ∩ closedBall x r) ≠ 0 := fun h0 ↦ hr (by rw [h0, ENNReal.zero_div])
  have hrestr : μHE[k].restrict Γ (closedBall x r) = μHE[k] (Γ ∩ closedBall x r) := by
    rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
  rw [closedEBall_ofReal hr0.le, hrestr, ← mul_div_assoc,
    ENNReal.div_mul_cancel hne (hrestr ▸ measure_ne_top _ _)]
  simp [volume_closedBall_eq_unitBallVolume_mul _ hr0.le]

/-- **The density on a rectifiable set is the Radon-Nikodym derivative.** At `μHE[k]`-almost every
point of a rectifiable set `Γ`, the `k`-dimensional density of a locally finite measure `μ` exists
and is the Radon-Nikodym derivative of `μ` with respect to `μHE[k]⌞Γ`. The measure `μ` may have a
part that is singular to `μHE[k]⌞Γ`. -/
theorem ae_hasDensity_rnDeriv (μ : Measure V) [IsLocallyFiniteMeasure μ]
    (hΓ : CountablyRectifiable k Γ) :
    ∀ᵐ x ∂μHE[k].restrict Γ, μ.HasDensity k x (μ.rnDeriv (μHE[k].restrict Γ) x) := by
  obtain ⟨Γ', -, hm, hr, hrestr⟩ := hΓ.exists_measurable_superset
  rw [← hrestr]
  have := hr.sigmaFinite_restrict
  obtain ⟨C, hCm, hCU, -, hC⟩ := hr.exists_iUnion_finite
  -- On each piece `C n` the derivatives with respect to `μHE[k]⌞Γ'` and `μHE[k]⌞(Γ' ∩ C n)` agree.
  suffices h : ∀ n, ∀ᵐ x ∂(μHE[k].restrict Γ').restrict (C n),
      μ.HasDensity k x (μ.rnDeriv (μHE[k].restrict Γ') x) by
    simpa [hCU] using (ae_restrict_iUnion_iff C _).2 h
  intro n
  have hn : (μHE[k].restrict Γ').restrict (C n) = μHE[k].restrict (Γ' ∩ C n) := by
    rw [Measure.restrict_restrict (hCm n), inter_comm]
  have : IsFiniteMeasure (μHE[k].restrict (Γ' ∩ C n)) := isFiniteMeasure_restrict.2 (hC n)
  have hsing : (μHE[k].restrict Γ').restrict (C n) ⟂ₘ (μHE[k].restrict Γ').restrict (C n)ᶜ :=
    ⟨(C n)ᶜ, (hCm n).compl,
      by rw [Measure.restrict_apply (hCm n).compl, compl_inter_self, measure_empty],
      by rw [compl_compl, Measure.restrict_apply (hCm n), inter_compl_self, measure_empty]⟩
  have hd := (hr.mono inter_subset_left).ae_hasDensity_rnDeriv_of_isFiniteMeasure (μ := μ)
    (hm.inter (hCm n)).nullMeasurableSet
  rw [← hn] at hd
  have hrn := rnDeriv_add_right_of_mutuallySingular (μ := μ) hsing
  rw [restrict_add_restrict_compl (hCm n)] at hrn
  filter_upwards [hd, hrn] with x hx hx'
  rwa [hx']

/-- The part of `Γ` in an open set `G` of finite mass: there the density of `μ` exists almost
everywhere and is the Radon-Nikodym derivative. -/
private theorem ae_hasDensity_rnDeriv_restrict (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) {G : Set V} (hG : IsOpen G) (hμG : μ G ≠ ∞) :
    ∀ᵐ x ∂μHE[k].restrict (Γ ∩ G),
      μ.HasDensity k x ((μ.restrict G).rnDeriv (μHE[k].restrict (Γ ∩ G)) x) := by
  have : IsFiniteMeasure (μ.restrict G) := isFiniteMeasure_restrict.2 hμG
  filter_upwards [(hΓ.mono inter_subset_left).ae_hasDensity_rnDeriv (μ.restrict G),
    ae_restrict_mem₀ (hΓm.inter hG.measurableSet.nullMeasurableSet)] with x hx hxG
  exact (hasDensity_restrict_iff (hG.mem_nhds hxG.2)).1 hx

/-- The case of `ae_hasDensity_upperDensity` in which `Γ` is measurable and `μ` is finite near its
points. -/
private theorem ae_hasDensity_upperDensity_of_finiteAt (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) (hμ : ∀ x ∈ Γ, μ.FiniteAtFilter (𝓝 x)) :
    ∀ᵐ x ∂μHE[k], x ∈ Γ → μ.HasDensity k x (μ.upperDensity k x) := by
  obtain ⟨T, hT, hTμ, hΓT⟩ := exists_countable_isOpen_measure_lt_top_cover hμ
  have h := (ae_ball_iff hT).2 fun G hG ↦
    (ae_restrict_iff'₀ (hΓm.inter (hTμ G hG).1.measurableSet.nullMeasurableSet)).1
      (hΓ.ae_hasDensity_rnDeriv_restrict hΓm (hTμ G hG).1 (hTμ G hG).2.ne)
  filter_upwards [h] with x hx hxΓ
  obtain ⟨G, hG, hxG⟩ := hΓT hxΓ
  have hd := hx G hG ⟨hxΓ, hxG⟩
  rwa [hd.upperDensity_eq]

/-- The case of `eq_withDensity_upperDensity` in which `Γ` is measurable. -/
private theorem eq_withDensity_upperDensity_of_nullMeasurableSet (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) (hμ : ∀ x ∈ Γ, μ.FiniteAtFilter (𝓝 x))
    (hμΓ : ∀ᵐ x ∂μ, x ∈ Γ) (hd : ∀ᵐ x ∂μ, μ.upperDensity k x ≠ ∞) :
    μ = (μHE[k].restrict Γ).withDensity (μ.upperDensity k) := by
  have hac : μ ≪ μHE[k].restrict Γ := absolutelyContinuous_euclideanHausdorffMeasure_restrict hμΓ hd
  obtain ⟨T, hT, hTμ, hΓT⟩ := exists_countable_isOpen_measure_lt_top_cover hμ
  have := hT.to_subtype
  have hcover : Γ ⊆ ⋃ G : T, G := fun x hx ↦ sUnion_eq_iUnion ▸ hΓT hx
  -- Both measures are carried by `Γ`, so it is enough to compare them on the pieces.
  have h₂ : ∀ᵐ x ∂(μHE[k].restrict Γ).withDensity (μ.upperDensity k), x ∈ Γ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem₀ hΓm)
  refine (restrict_eq_self_of_ae_mem (hμΓ.mono hcover)).symm.trans
    (Eq.trans ?_ (restrict_eq_self_of_ae_mem (h₂.mono hcover)))
  rw [restrict_iUnion_congr]
  rintro ⟨G, hG⟩
  obtain ⟨hGo, hμG⟩ := hTμ G hG
  have : IsFiniteMeasure (μ.restrict G) := isFiniteMeasure_restrict.2 hμG.ne
  have := (hΓ.mono (inter_subset_left (t := G))).sigmaFinite_restrict
  have hη : (μHE[k].restrict Γ).restrict G = μHE[k].restrict (Γ ∩ G) := by
    rw [Measure.restrict_restrict hGo.measurableSet, inter_comm]
  have hacG : μ.restrict G ≪ μHE[k].restrict (Γ ∩ G) := hη ▸ hac.restrict G
  change μ.restrict G = _
  rw [restrict_withDensity hGo.measurableSet, hη]
  refine (withDensity_rnDeriv_eq _ _ hacG).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [hΓ.ae_hasDensity_rnDeriv_restrict hΓm hGo hμG.ne] with x hx
  exact hx.upperDensity_eq.symm

/-- **Densities exist on rectifiable sets.** The `k`-dimensional density of a measure `μ` exists at
`μHE[k]`-almost every point of a rectifiable set `Γ`. It is `∞` at the points near which `μ` is not
finite. -/
theorem ae_hasDensity_upperDensity (μ : Measure V) (hΓ : CountablyRectifiable k Γ) :
    ∀ᵐ x ∂μHE[k], x ∈ Γ → μ.HasDensity k x (μ.upperDensity k x) := by
  obtain ⟨Γ', hΓΓ', hm, hr, -⟩ := hΓ.exists_measurable_superset
  have hU : IsOpen {x | μ.FiniteAtFilter (𝓝 x)} := isOpen_setOf_finiteAt_nhds μ
  filter_upwards [(hr.mono inter_subset_left).ae_hasDensity_upperDensity_of_finiteAt
    (hm.inter hU.measurableSet).nullMeasurableSet (μ := μ) fun x hx ↦ hx.2] with x hx hxΓ
  by_cases hxU : μ.FiniteAtFilter (𝓝 x)
  · exact hx ⟨hΓΓ' hxΓ, hxU⟩
  -- Otherwise every ball about `x` has infinite mass.
  have htop : μ.HasDensity k x ∞ := by
    refine hasDensity_iff.2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    have hball : μ (ball x ρ) = ∞ := by
      by_contra h
      exact hxU ⟨_, ball_mem_nhds x hρ, lt_top_iff_ne_top.2 h⟩
    rw [densityRatio_eq_measure_ball_div, hball, ENNReal.top_div_of_ne_top]
    exact ENNReal.mul_ne_top (unitBallVolume_ne_top k) (by simp)
  rwa [htop.upperDensity_eq]

/-- **A measure carried by a rectifiable set is determined by its density.** Let `Γ` be a
rectifiable set and let `μ` be a measure that is finite near every point of `Γ`, is carried by `Γ`
and has finite upper density at `μ`-almost every point. Then `μ = Θ^k(μ, ·) μHE[k]⌞Γ`. By
`TauCeti.CountablyRectifiable.ae_hasDensity_upperDensity` the upper density is a density at almost
every point of `Γ`. -/
theorem eq_withDensity_upperDensity (hΓ : CountablyRectifiable k Γ)
    (hμ : ∀ x ∈ Γ, μ.FiniteAtFilter (𝓝 x)) (hμΓ : ∀ᵐ x ∂μ, x ∈ Γ)
    (hd : ∀ᵐ x ∂μ, μ.upperDensity k x ≠ ∞) :
    μ = (μHE[k].restrict Γ).withDensity (μ.upperDensity k) := by
  obtain ⟨Γ', hΓΓ', hm, hr, hrestr⟩ := hΓ.exists_measurable_superset
  have hU : IsOpen {x | μ.FiniteAtFilter (𝓝 x)} := isOpen_setOf_finiteAt_nhds μ
  have hsub : Γ ⊆ {x | μ.FiniteAtFilter (𝓝 x)} := hμ
  have hrestr' : (μHE[k] : Measure V).restrict (Γ' ∩ {x | μ.FiniteAtFilter (𝓝 x)}) =
      μHE[k].restrict Γ := by
    rw [inter_comm, ← Measure.restrict_restrict hU.measurableSet, hrestr,
      Measure.restrict_restrict hU.measurableSet, inter_eq_right.2 hsub]
  rw [← hrestr']
  exact (hr.mono inter_subset_left).eq_withDensity_upperDensity_of_nullMeasurableSet
    (hm.inter hU.measurableSet).nullMeasurableSet (fun x hx ↦ hx.2)
    (hμΓ.mono fun x hx ↦ ⟨hΓΓ' hx, hμ x hx⟩) hd

end TauCeti.CountablyRectifiable
