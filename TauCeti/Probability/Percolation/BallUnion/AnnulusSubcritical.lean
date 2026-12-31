/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Subcritical
import TauCeti.Probability.Percolation.BallUnion.Covering
import TauCeti.Probability.Percolation.BallUnion.Renormalisation.AnnulusCrossing
import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Decay

/-!
# The annulus-subcritical phase of the Poisson Boolean model is open

Consider the Poisson Boolean model on `ℝ^d` with radius law `ν`, and let `Λ̂(ν)` be the set
`TauCeti.annulusSubcriticalSet d ν` of the positive intensities at which the probability that a
component of the union of the balls meets both spheres of radii `r` and `2 r` tends to `0` as
`r → ∞`. This file proves that the set `Λ̂(ν)` is open when `ν` is finite on `(0, ∞)`, and that
percolation has probability `0` at each of its points. So at an annulus-subcritical intensity such a
model is strictly below the critical intensity. For such `ν`, the set `Λ̂(ν)` contains every
intensity `γ > 0` for which `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most an explicit constant. When `ν` is
finite, `Λ̂(ν)` is nonempty exactly when this moment is finite.

Write `π_γ(α)` for the renormalisation probability and `ε(α)` for the tail moment `ν.radiusTail d α`
of the radius law. In positive dimension, for `r ≥ 0`, a single ball of radius `ρ ≥ 4 r` centred at
distance less than `ρ / 2` from the origin crosses the annulus. So at a positive intensity crossings
can only become unlikely if `ε(α) → 0`, for every s-finite radius law. Then an intensity `γ > 0` is
annulus-subcritical exactly when `π_γ(α) → 0`, and by
`MeasureTheory.Measure.exists_gt_tendsto_renormProb` this decay persists at some larger intensity.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.one_sub_expNeg_le_measure_crossesAnnulus`: the lower
  bound for the crossing probability through one ball.
* `TauCeti.isOpen_annulusSubcriticalSet`: the set `Λ̂(ν)` is open.
* `TauCeti.booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet`: no percolation at an
  annulus-subcritical intensity;
  `TauCeti.coe_lt_booleanCriticalIntensity_of_mem_annulusSubcriticalSet`: such an intensity is
  smaller than the critical one.
* `TauCeti.mem_annulusSubcriticalSet_of_mul_le`: small intensities are annulus-subcritical, with the
  explicit constant `TauCeti.booleanSubcriticalConstant d`.
* `TauCeti.annulusSubcriticalSet_nonempty_iff`: for finite `ν`, the set `Λ̂(ν)` is nonempty if and
  only if `∫ (max ρ 0) ^ d ν(dρ)` is finite.
* `TauCeti.lintegral_ofReal_pow_lt_top_of_mem_annulusSubcriticalSet`: if `ν` is finite and
  `Λ̂(ν)` is nonempty, then `∫ (max ρ 0) ^ d ν(dρ)` is finite. Radii `ρ ≤ 0` give empty balls, so
  nothing follows for the moment of `|ρ|`.

## References

* J.-B. Gouéré and M. Théret, *Positivity of the time constant in a continuous model of first
  passage percolation*, Electron. J. Probab. 22 (2017): Theorem 11 and Lemma 13.
* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Lemmas 3.7 and 3.9.
-/

public section

open Filter MeasureTheory Measure Metric Module Set TauCeti.Probability

open scoped ENNReal NNReal Topology

/-! ### Crossing an annulus with one ball -/

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
  {ν : Measure ℝ} [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure (E × ℝ)}

/-- **One ball crosses an annulus.** In a Poisson Boolean model on a space of positive dimension
`d`, a point of norm `r ≥ 0` and a point of norm `2 * r` lie in one component of the union of the
balls with probability at least `1 - exp (-γ m(B(0, 1 / 2)) ε(4 r))`. -/
theorem IsPoissonRandomMeasure.one_sub_expNeg_le_measure_crossesAnnulus [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) {r : ℝ} (hr : 0 ≤ r) :
    1 - (ENNReal.expNeg (γ * (m (ball 0 2⁻¹) * ν.radiusTail (finrank ℝ E) (4 * r))) : ℝ≥0∞) ≤
      P {ω | (N ω).CrossesAnnulus r} := by
  rw [radiusTail_def,
    ← h.measure_mem_and_dist_lt_mul_ne_zero_eq_one_sub_expNeg_of_nontrivial 0 measurableSet_Ici
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  refine measure_mono fun ω hω ↦ crossesAnnulus_of_measure_ne_zero hr fun h0 ↦ hω ?_
  refine measure_mono_null (fun p hp ↦ ?_) h0
  rw [mem_ofPred_eq, mem_Ici, dist_zero_left] at hp
  rw [mem_ofPred_eq]
  linarith [hp.1, hp.2]

/-- **Unlikely crossings force a vanishing tail moment.** If the probability of crossing the annulus
between the spheres of radii `r` and `2 * r` tends to `0` in a Poisson Boolean model of positive
intensity, on a space of positive dimension `d`, then the tail moment of order `d` of the radius law
tends to `0`. -/
theorem IsPoissonRandomMeasure.tendsto_radiusTail_of_tendsto_measure_crossesAnnulus [Nontrivial E]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hγ : γ ≠ 0)
    (hN : Tendsto (fun r : ℝ ↦ P {ω | (N ω).CrossesAnnulus r}) atTop (𝓝 0)) :
    Tendsto (ν.radiusTail (finrank ℝ E)) atTop (𝓝 0) := by
  have hlim := tendsto_atTop_iInf (ν.radiusTail_antitone (finrank ℝ E))
  set L : ℝ≥0∞ := ⨅ α, ν.radiusTail (finrank ℝ E) α
  suffices hL : L = 0 by rwa [hL] at hlim
  -- The bound through one ball holds with the limit `L` in place of the tail moment.
  have hle : 1 - (ENNReal.expNeg (γ * (m (ball (0 : E) 2⁻¹) * L)) : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto hN ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    refine le_trans ?_ (h.one_sub_expNeg_le_measure_crossesAnnulus hr.le)
    refine ENNReal.monotone_one_sub_expNeg ?_
    gcongr
    exact iInf_le _ _
  by_contra hL
  refine (ENNReal.expNeg_lt_one ?_).not_ge (tsub_nonpos.1 hle)
  exact mul_ne_zero (ENNReal.coe_ne_zero.2 hγ)
    (mul_ne_zero (measure_ball_pos m 0 (by norm_num)).ne' hL)

end TauCeti.Probability

/-! ### The set of annulus-subcritical intensities -/

namespace TauCeti

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ}

/-- At an annulus-subcritical intensity in positive dimension `d`, the tail moment of order `d` of
the radius law tends to `0`. -/
theorem tendsto_radiusTail_of_mem_annulusSubcriticalSet [NeZero d] [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : Tendsto (ν.radiusTail d) atTop (𝓝 0) := by
  obtain ⟨hγ0, hlim⟩ := mem_annulusSubcriticalSet_iff.1 hγ
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν
    ).tendsto_radiusTail_of_tendsto_measure_crossesAnnulus hγ0.ne' hlim

/-- **No percolation at an annulus-subcritical intensity.** -/
theorem booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : booleanLaw d γ ν {μ | μ.Percolates} = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact measure_mono_null (t := ∅) (fun μ hμ ↦ percolates_iff.1 hμ
      (Set.toFinite _).isBounded) measure_empty
  have := NeZero.mk hd
  have hε := tendsto_radiusTail_of_mem_annulusSubcriticalSet hγ
  exact (isPoissonRandomMeasure_booleanLaw d γ ν
    ).measure_percolates_eq_zero_of_tendsto_renormProb
    (tendsto_renormProb_of_mem_annulusSubcriticalSet hγ)
    (by simpa using ENNReal.Tendsto.const_mul hε (.inr ENNReal.coe_ne_top))

/-- If some intensity is annulus-subcritical for a finite radius law `ν`, then the positive part
`max ρ 0` of the radius has a finite moment of order `d`. -/
theorem lintegral_ofReal_pow_lt_top_of_mem_annulusSubcriticalSet [IsFiniteMeasure ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < ∞ := by
  refine lt_top_iff_ne_top.2 fun hν ↦ zero_ne_one (α := ℝ≥0∞) ?_
  rw [← booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet hγ,
    booleanLaw_setOf_percolates_eq_one (mem_annulusSubcriticalSet_iff.1 hγ).1.ne' hν]

/-- **Small intensities are annulus-subcritical**: for a radius law `ν` that is finite on
`(0, ∞)`, every intensity `γ ≠ 0` such that `γ * ∫ (max ρ 0) ^ d ν(dρ)` is at most the explicit
constant `booleanSubcriticalConstant d` is annulus-subcritical. -/
theorem mem_annulusSubcriticalSet_of_mul_le [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (hγ : γ ≠ 0)
    (h : (γ : ℝ≥0∞) * ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≤ booleanSubcriticalConstant d) :
    γ ∈ annulusSubcriticalSet d ν := by
  have hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right
      (ne_top_of_le_ne_top (booleanSubcriticalConstant_ne_top d) h) (ENNReal.coe_ne_zero.2 hγ)).ne
  exact (mem_annulusSubcriticalSet_iff_tendsto_renormProb (tendsto_radiusTail_atTop hν)).2
    ⟨pos_iff_ne_zero.2 hγ, tendsto_renormProb_atTop_of_volume
      (by simpa using le_booleanSubcriticalConstant_iff.1 h)⟩

variable (d ν) in
/-- **Existence of an annulus-subcritical phase.** For a finite radius law `ν`, some positive
intensity is annulus-subcritical if and only if the positive part `max ρ 0` of the radius has a
finite moment of order `d`. -/
theorem annulusSubcriticalSet_nonempty_iff [IsFiniteMeasure ν] :
    (annulusSubcriticalSet d ν).Nonempty ↔ ∫⁻ ρ, ENNReal.ofReal ρ ^ d ∂ν < ∞ := by
  refine ⟨fun ⟨_, hγ⟩ ↦ lintegral_ofReal_pow_lt_top_of_mem_annulusSubcriticalSet hγ, fun hν ↦ ?_⟩
  obtain ⟨γ, hγ0, hγ⟩ := (eventually_mul_lt_booleanSubcriticalConstant hν.ne).exists_gt
  exact ⟨γ, mem_annulusSubcriticalSet_of_mul_le hγ0.ne' hγ.le⟩

/-- For a radius law that is finite on `(0, ∞)`, some intensity above a given annulus-subcritical
intensity is again annulus-subcritical. -/
theorem exists_gt_mem_annulusSubcriticalSet [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : ∃ γ' ∈ annulusSubcriticalSet d ν, γ < γ' := by
  have hγ0 := (mem_annulusSubcriticalSet_iff.1 hγ).1
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨γ + 1, by simp, lt_add_one γ⟩
  have := NeZero.mk hd
  have hε := tendsto_radiusTail_of_mem_annulusSubcriticalSet hγ
  obtain ⟨γ', hlt, hπ⟩ := exists_gt_tendsto_renormProb (by simpa using hε)
    (tendsto_renormProb_of_mem_annulusSubcriticalSet hγ)
  exact ⟨γ', (mem_annulusSubcriticalSet_iff_tendsto_renormProb hε).2 ⟨hγ0.trans hlt, hπ⟩, hlt⟩

variable (d ν) in
/-- **The annulus-subcritical phase is open.** For a radius law `ν` that is finite on
`(0, ∞)`, the set of positive intensities at which the probability of crossing the annulus between
the spheres of radii `r` and `2 * r` tends to `0` is open. -/
theorem isOpen_annulusSubcriticalSet [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))] :
    IsOpen (annulusSubcriticalSet d ν) := by
  refine isOpen_iff_mem_nhds.2 fun γ hγ ↦ ?_
  obtain ⟨γ', hγ', hlt⟩ := exists_gt_mem_annulusSubcriticalSet hγ
  filter_upwards [Ioo_mem_nhds (mem_annulusSubcriticalSet_iff.1 hγ).1 hlt] with x hx
  exact mem_annulusSubcriticalSet_of_le hγ' hx.1 hx.2.le

/-- For a radius law that is finite on `(0, ∞)`, every annulus-subcritical intensity is smaller than
the critical intensity. -/
theorem coe_lt_booleanCriticalIntensity_of_mem_annulusSubcriticalSet
    [SigmaFinite ν] [IsFiniteMeasure (ν.restrict (Ioi 0))]
    (hγ : γ ∈ annulusSubcriticalSet d ν) : (γ : ℝ≥0∞) < booleanCriticalIntensity d ν := by
  obtain ⟨γ', hγ', hlt⟩ := exists_gt_mem_annulusSubcriticalSet hγ
  exact (ENNReal.coe_lt_coe.2 hlt).trans_le (le_booleanCriticalIntensity
    (booleanLaw_setOf_percolates_eq_zero_of_mem_annulusSubcriticalSet hγ'))

end TauCeti
