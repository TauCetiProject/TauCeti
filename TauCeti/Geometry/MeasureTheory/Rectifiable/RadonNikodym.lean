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

/-- On a rectifiable set of finite measure, the density of a locally finite measure is its
Radon-Nikodym derivative. -/
private theorem ae_hasDensity_rnDeriv [IsLocallyFiniteMeasure μ] (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) [IsFiniteMeasure (μHE[k].restrict Γ)] :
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

/-- The part of `Γ` in a piece `G ∩ C`, with `G` open of finite mass and `μHE[k] (Γ ∩ C)` finite:
there the density of `μ` exists almost everywhere and is the Radon-Nikodym derivative. -/
private theorem ae_hasDensity_rnDeriv_restrict (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) {G C : Set V} (hG : IsOpen G) (hμG : μ G ≠ ∞)
    (hC : MeasurableSet C) (hΓC : μHE[k] (Γ ∩ C) ≠ ∞) :
    ∀ᵐ x ∂μHE[k].restrict (Γ ∩ (G ∩ C)),
      μ.HasDensity k x ((μ.restrict G).rnDeriv (μHE[k].restrict (Γ ∩ (G ∩ C))) x) := by
  have : IsFiniteMeasure (μ.restrict G) := isFiniteMeasure_restrict.2 hμG
  have : IsFiniteMeasure (μHE[k].restrict (Γ ∩ (G ∩ C))) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hΓC (measure_mono (inter_subset_inter_right _ inter_subset_right)))
  have hm : NullMeasurableSet (Γ ∩ (G ∩ C)) μHE[k] :=
    hΓm.inter (hG.measurableSet.inter hC).nullMeasurableSet
  filter_upwards [(hΓ.mono inter_subset_left).ae_hasDensity_rnDeriv (μ := μ.restrict G) hm,
    ae_restrict_mem₀ hm] with x hx hxG
  exact (hasDensity_restrict_iff (hG.mem_nhds hxG.2.1)).1 hx

/-- The case of `ae_hasDensity_upperDensity` in which `Γ` is measurable and `μ` is finite near its
points. -/
private theorem ae_hasDensity_upperDensity_of_finiteAt (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) (hμ : ∀ x ∈ Γ, μ.FiniteAtFilter (𝓝 x)) :
    ∀ᵐ x ∂μHE[k], x ∈ Γ → μ.HasDensity k x (μ.upperDensity k x) := by
  obtain ⟨T, hT, hTμ, hΓT⟩ := exists_countable_isOpen_measure_lt_top_cover hμ
  obtain ⟨C, hCm, hCU, -, hC⟩ := hΓ.exists_iUnion_finite
  have h := (ae_ball_iff hT).2 fun G hG ↦ ae_all_iff.2 fun n ↦
    (ae_restrict_iff'₀ (hΓm.inter ((hTμ G hG).1.measurableSet.inter (hCm n)).nullMeasurableSet)).1
      (hΓ.ae_hasDensity_rnDeriv_restrict hΓm (hTμ G hG).1 (hTμ G hG).2.ne (hCm n) (hC n))
  filter_upwards [h] with x hx hxΓ
  obtain ⟨G, hG, hxG⟩ := hΓT hxΓ
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU ▸ mem_univ x)
  have hd := hx G hG n ⟨hxΓ, hxG, hn⟩
  rwa [hd.upperDensity_eq]

/-- The case of `eq_withDensity_upperDensity` in which `Γ` is measurable. -/
private theorem eq_withDensity_upperDensity_of_nullMeasurableSet (hΓ : CountablyRectifiable k Γ)
    (hΓm : NullMeasurableSet Γ μHE[k]) (hμ : ∀ x ∈ Γ, μ.FiniteAtFilter (𝓝 x))
    (hμΓ : ∀ᵐ x ∂μ, x ∈ Γ) (hd : ∀ᵐ x ∂μ, μ.upperDensity k x ≠ ∞) :
    μ = (μHE[k].restrict Γ).withDensity (μ.upperDensity k) := by
  have hac : μ ≪ μHE[k].restrict Γ := absolutelyContinuous_euclideanHausdorffMeasure_restrict hμΓ hd
  obtain ⟨T, hT, hTμ, hΓT⟩ := exists_countable_isOpen_measure_lt_top_cover hμ
  obtain ⟨C, hCm, hCU, -, hC⟩ := hΓ.exists_iUnion_finite
  have := hT.to_subtype
  have hcover : Γ ⊆ ⋃ i : T × ℕ, i.1 ∩ C i.2 := fun x hx ↦ by
    obtain ⟨G, hG, hxG⟩ := hΓT hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hCU ▸ mem_univ x)
    exact mem_iUnion.2 ⟨(⟨G, hG⟩, n), hxG, hn⟩
  -- Both measures are carried by `Γ`, so it is enough to compare them on the pieces.
  have h₂ : ∀ᵐ x ∂(μHE[k].restrict Γ).withDensity (μ.upperDensity k), x ∈ Γ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem₀ hΓm)
  refine (restrict_eq_self_of_ae_mem (hμΓ.mono hcover)).symm.trans
    (Eq.trans ?_ (restrict_eq_self_of_ae_mem (h₂.mono hcover)))
  rw [restrict_iUnion_congr]
  rintro ⟨⟨G, hG⟩, n⟩
  obtain ⟨hGo, hμG⟩ := hTμ G hG
  have hAm : MeasurableSet (G ∩ C n) := hGo.measurableSet.inter (hCm n)
  have : IsFiniteMeasure (μ.restrict G) := isFiniteMeasure_restrict.2 hμG.ne
  have : IsFiniteMeasure (μHE[k].restrict (Γ ∩ (G ∩ C n))) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top (hC n) (measure_mono (inter_subset_inter_right _ inter_subset_right)))
  have hη : (μHE[k].restrict Γ).restrict (G ∩ C n) = μHE[k].restrict (Γ ∩ (G ∩ C n)) := by
    rw [Measure.restrict_restrict hAm, inter_comm]
  have hρ : (μ.restrict G).restrict (G ∩ C n) = μ.restrict (G ∩ C n) := by
    rw [Measure.restrict_restrict hAm, inter_eq_left.2 inter_subset_left]
  have hacA : (μ.restrict G).restrict (G ∩ C n) ≪ μHE[k].restrict (Γ ∩ (G ∩ C n)) := by
    rw [hρ, ← hη]
    exact hac.restrict _
  change μ.restrict (G ∩ C n) = _
  rw [restrict_withDensity hAm, hη, ← hρ]
  refine (withDensity_rnDeriv_eq _ _ hacA).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [rnDeriv_restrict (μ.restrict G) (μHE[k].restrict (Γ ∩ (G ∩ C n))) hAm,
    hΓ.ae_hasDensity_rnDeriv_restrict hΓm hGo hμG.ne (hCm n) (hC n),
    ae_restrict_mem₀ (hΓm.inter hAm.nullMeasurableSet)] with x hx hxd hxA
  rw [hx, indicator_of_mem hxA.2, hxd.upperDensity_eq]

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
