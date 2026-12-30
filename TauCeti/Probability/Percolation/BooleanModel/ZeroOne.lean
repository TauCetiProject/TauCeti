/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BooleanModel
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.PointProcess.Poisson.Thinning

/-!
# The zero-one law for Poisson Boolean percolation

The Boolean model of a configuration of points in a metric space, with balls of radius `r`,
percolates in the sense of `TauCeti.Percolates` if there is an infinite sequence of distinct atoms
with consecutive distances at most `2r`. For a Poisson point process `N` in a proper metric space,
with any intensity, this has probability `0` or `1`. Percolation is a tail event: removing the
finitely many atoms in a compact set does not change it (`TauCeti.percolates_restrict_compl_iff`),
so it is decided by the restrictions of `N` to the shells of a compact exhaustion outside any of
its members. These restrictions are independent
(`TauCeti.Probability.IsPoissonRandomMeasure.iIndepFun_restrict`), and Kolmogorov's zero-one law
applies (`ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop`).

Percolation is monotone in the intensity: by independent thinning with a location-dependent
retention probability
(`TauCeti.Probability.IsPoissonRandomMeasure.exists_bernoulli_thinning_of_measurable`), a Poisson
point process with intensity `Λ' ≤ Λ` has the law of a part of a Poisson point process with
intensity `Λ`, and adding points preserves percolation. With the zero-one law this gives the two
phases of a Poisson point process in `ℝ^d` with intensity `z • volume`: percolation has probability
`0` for `z` below the threshold `criticalIntensityAt d r` and `1` for `z` above it.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_eq_zero_or_one`: the zero-one law.
* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_le`: monotonicity in the
  intensity.
* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_eq_one_of_criticalIntensityAt_lt`:
  above the threshold a Poisson point process in `ℝ^d` percolates almost surely, for every radius.
  The phase below the threshold is
  `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_eq_zero_of_lt_criticalIntensityAt`.
* `TauCeti.poisson_percolates_zero_one`: the zero-one law and the two phases in `ℝ^d`
  for the radius `1/2`.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Proposition 5.13, p. 206.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, §3.3.4, p. 92.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure S}

/-- **The zero-one law for Boolean percolation.** For a Poisson point process in a proper metric
space, with any intensity, the event `TauCeti.Percolates r`, that there is an infinite sequence of
distinct atoms with consecutive distances at most `2r`, has probability `0` or `1`. -/
theorem IsPoissonPointProcess.measure_percolates_eq_zero_or_one
    (h : IsPoissonPointProcess P N Λ) (r : ℝ) :
    P {ω | Percolates r (N ω)} = 0 ∨ P {ω | Percolates r (N ω)} = 1 := by
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  -- An increasing sequence of compact sets `K n` covering `S`, and the disjoint shells `D i`.
  set K : ℕ → Set S := compactCovering S
  have hK n : MeasurableSet (K n) := (isCompact_compactCovering S n).measurableSet
  set D := disjointed K
  have hD : ∀ i, MeasurableSet (D i) := MeasurableSet.disjointed hK
  let X (i : ℕ) (ω : Ω) : Measure S := (N ω : Measure S).restrict (D i)
  let s (i : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (X i) inferInstance
  have hX i : Measurable (X i) := (IsPoissonRandomMeasure.restrict h (hD i)).measurable
  refine measure_zero_or_one_of_measurableSet_limsup_atTop (s := s)
    (fun i ↦ (hX i).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 (IsPoissonRandomMeasure.iIndepFun_restrict h hD
      (disjoint_disjointed K))) ?_
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  -- Percolation is decided by the restriction to the complement of `K n`.
  have hset : {ω | Percolates r (N ω)} =
      (fun ω ↦ PointMeasure.restrict (N ω) (K n)ᶜ) ⁻¹' {γ | Percolates r γ} := by
    ext ω
    exact (percolates_restrict_compl_iff (isCompact_compactCovering S n).measure_lt_top.ne).symm
  rw [hset]
  refine measurableSet_preimage (PointMeasure.measurable_restrict_compl_of_monotone
    (compactCovering_subset S) hK (iUnion_compactCovering S) n fun i hi ↦ ?_)
    (measurableSet_percolates r)
  exact (comap_measurable (X i)).mono (le_iSup₂ (f := fun i (_ : i ≥ n) ↦ s i) i hi.le) le_rfl

/-- **Percolation is monotone in the intensity.** If `N` is a Poisson point process with intensity
`Λ` and `N'` one with intensity `Λ' ≤ Λ`, then `N'` percolates with at most the probability that
`N` does. -/
theorem IsPoissonPointProcess.measure_percolates_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {N' : Ω' → PointMeasure S} {Λ' : Measure S}
    (h : IsPoissonPointProcess P N Λ) (h' : IsPoissonPointProcess P' N' Λ') (hΛ : Λ' ≤ Λ) (r : ℝ) :
    P' {ω | Percolates r (N' ω)} ≤ P {ω | Percolates r (N ω)} := by
  have := h.isFiniteMeasureOnCompacts
  exact h.measure_mem_le_of_le h' hΛ (measurableSet_percolates r) fun _ _ hle ↦ Percolates.mono hle

/-- **The supercritical phase.** A Poisson point process in `ℝ^d` with intensity `z • volume`,
where `z` is above the threshold `criticalIntensityAt d r`, percolates with probability `1` for the
radius `r`. -/
theorem IsPoissonPointProcess.measure_percolates_eq_one_of_criticalIntensityAt_lt {d : ℕ}
    {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))} {z : ℝ≥0} {r : ℝ}
    (h : IsPoissonPointProcess P N ((z : ℝ≥0∞) • volume)) (hz : criticalIntensityAt d r < z) :
    P {ω | Percolates r (N ω)} = 1 := by
  refine (h.measure_percolates_eq_zero_or_one r).resolve_left fun h0 ↦ ?_
  -- Some smaller intensity `z'` percolates with positive probability.
  rw [criticalIntensityAt_def] at hz
  obtain ⟨_, ⟨z', ⟨Q', hQ', hpos⟩, rfl⟩, hz'⟩ := sInf_lt_iff.1 hz
  have hle := h.measure_percolates_le hQ' (by gcongr) r
  exact hpos.ne' (le_antisymm (hle.trans_eq h0) zero_le)

end TauCeti.Probability

namespace TauCeti

open TauCeti.Probability (IsPoissonPointProcess)

/-- **The zero-one law and the two phases of Poisson Boolean percolation.** A Poisson point
process in `ℝ^d` with intensity `z • volume` percolates, with balls of radius `1/2`, with
probability `0` or `1`; the probability is `0` for `z` below the threshold `criticalIntensity d`
and `1` for `z` above it. -/
theorem poisson_percolates_zero_one {d : ℕ} {z : ℝ≥0}
    {Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume)) :
    (Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates (1 / 2) γ} = 0 ∨
        Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates (1 / 2) γ} = 1) ∧
      ((z : ℝ≥0∞) < criticalIntensity d →
        Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates (1 / 2) γ} = 0) ∧
        (criticalIntensity d < z →
          Q {γ : PointMeasure (EuclideanSpace ℝ (Fin d)) | Percolates (1 / 2) γ} = 1) := by
  rw [criticalIntensity_def]
  exact ⟨hQ.measure_percolates_eq_zero_or_one _,
    hQ.measure_percolates_eq_zero_of_lt_criticalIntensityAt,
    hQ.measure_percolates_eq_one_of_criticalIntensityAt_lt⟩

end TauCeti
