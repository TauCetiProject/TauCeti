/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BooleanModel.Basic
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Thinning

/-!
# The zero-one law for Poisson Boolean percolation

For a Poisson point process `N` in a proper metric space, with any intensity, the Boolean model
with balls of radius `r` percolates with probability `0` or `1`. Percolation is a tail event:
removing the finitely many atoms in a compact set does not change it
(`TauCeti.percolates_restrict_compl_iff`), so it is decided by the restrictions of `N` to the
shells of a compact exhaustion outside any of its members, and these restrictions are
independent. Kolmogorov's zero-one law applies.

Percolation is monotone in the intensity: by independent thinning, a Poisson point process with
intensity `Λ' ≤ Λ` has the law of a part of a Poisson point process with intensity `Λ`,
and adding points preserves percolation. With the zero-one law this gives the two phases of the
stationary Poisson Boolean model in `ℝ^d`. For radius `r`, percolation has probability `0` below
`criticalIntensityAt d r` and `1` above it.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_eq_zero_or_one`: the zero-one law.
* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_le`: monotonicity in the
  intensity.
* `IsPoissonPointProcess.measure_percolates_eq_zero_of_lt_criticalIntensityAt` and
  `IsPoissonPointProcess.measure_percolates_eq_one_of_criticalIntensityAt_lt`: the two phases
  for any radius in `ℝ^d`.
* `TauCeti.poisson_percolates_zero_one`: the zero-one law and the two phases in `ℝ^d`.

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

/-- The part of a random point measure outside the `n`-th set `K n` of the compact exhaustion
`compactCovering S` is measurable for any σ-algebra that makes its restrictions to the shells
`disjointed (compactCovering S) i`, `n ≤ i`, measurable: these shells cover the complement of
`K n`. -/
private theorem measurable_restrict_compl_compactCovering {S Ω : Type*} [TopologicalSpace S]
    [SigmaCompactSpace S] [T2Space S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {mΩ : MeasurableSpace Ω} {N : Ω → PointMeasure S} (n : ℕ)
    (hN : ∀ i, n ≤ i →
      Measurable fun ω ↦ (N ω : Measure S).restrict (disjointed (compactCovering S) i)) :
    Measurable fun ω ↦ PointMeasure.restrict (N ω) (compactCovering S n)ᶜ := by
  have hK i : MeasurableSet (compactCovering S i) := (isCompact_compactCovering S i).measurableSet
  refine measurable_comap_iff.2 ?_
  simp only [Function.comp_def, PointMeasure.toMeasure_restrict]
  refine Measure.measurable_restrict_of_subset_iUnion (ι := {i // n ≤ i})
    (fun i ↦ MeasurableSet.disjointed hK i) (hK n).compl (fun x hx ↦ ?_) fun i ↦ hN i i.property
  obtain ⟨i, hi⟩ : ∃ i, x ∈ disjointed (compactCovering S) i := by
    rw [← mem_iUnion, iUnion_disjointed, iUnion_compactCovering]
    exact mem_univ x
  -- the shells before the `n`-th lie in `K n`
  refine mem_iUnion.2 ⟨⟨i, not_lt.1 fun hin ↦ hx ?_⟩, hi⟩
  exact compactCovering_subset S hin.le (disjointed_subset _ i hi)

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure S}

/-- **The zero-one law for Boolean percolation.** A Poisson point process in a proper metric
space, with any intensity, percolates with probability `0` or `1`. -/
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
  refine measurableSet_preimage (measurable_restrict_compl_compactCovering n fun i hi ↦ ?_)
    (measurableSet_percolates r)
  exact (comap_measurable (X i)).mono (le_iSup₂ (f := fun i (_ : i ≥ n) ↦ s i) i hi) le_rfl

/-- **Percolation is monotone in the intensity.** If `N` is a Poisson point process with intensity
`Λ` and `N'` one with intensity `Λ' ≤ Λ`, then `N'` percolates with at most the
probability that `N` does. By independent thinning, `N'` has the law of a part of `N`. -/
theorem IsPoissonPointProcess.measure_percolates_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {N' : Ω' → PointMeasure S} {Λ' : Measure S} (hΛ : Λ' ≤ Λ)
    (h : IsPoissonPointProcess P N Λ) (h' : IsPoissonPointProcess P' N' Λ')
    (r : ℝ) : P' {ω | Percolates r (N' ω)} ≤ P {ω | Percolates r (N ω)} := by
  have := h.isFiniteMeasureOnCompacts
  have := h'.isFiniteMeasureOnCompacts
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  -- Cap the Radon–Nikodym derivative at one to get a retention probability everywhere.
  let p : S → unitInterval := fun x ↦
    ⟨min (Λ'.rnDeriv Λ x).toReal 1, le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hp : Measurable p :=
    ((Measure.measurable_rnDeriv Λ' Λ).ennreal_toReal.min measurable_const).subtype_mk
  obtain ⟨η, hη, h₁, -, -, hadd⟩ :=
    IsPoissonRandomMeasure.exists_bernoulli_thinning_of_measurable h hp
  have hd : (fun x ↦ (unitInterval.toNNReal (p x) : ℝ≥0∞)) =ᵐ[Λ] Λ'.rnDeriv Λ := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hΛ] with x hx
    dsimp only [Pi.one_apply] at hx
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    dsimp only [p]
    rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)),
      ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne]
  rw [withDensity_congr_ae hd, Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le hΛ)] at h₁
  -- Percolation of point measures is read off a measurable set of measures.
  obtain ⟨T, hT, hTeq⟩ := MeasurableSpace.measurableSet_comap.1 (measurableSet_percolates
    (S := S) r)
  have hset (γ : PointMeasure S) : (γ : Measure S) ∈ T ↔ Percolates r γ := by
    rw [← mem_preimage (f := PointMeasure.toMeasure), hTeq, mem_ofPred_eq]
  have hE : MeasurableSet {ω | Percolates r (N ω)} :=
    measurableSet_preimage h.measurable (measurableSet_percolates r)
  calc P' {ω | Percolates r (N' ω)} = P' ((fun ω ↦ (N' ω : Measure S)) ⁻¹' T) := by
        congr 1
        ext ω
        exact (hset (N' ω)).symm
    _ = _ := (IsPoissonRandomMeasure.identDistrib h' h₁).measure_mem_eq hT
    _ ≤ _ := measure_mono_ae ?_
    _ = P {ω | Percolates r (N ω)} := by
        rw [← Measure.fst_apply hE, Measure.fst_compProd]
  filter_upwards [hadd, IsPoissonRandomMeasure.ae_isIntegerValued h₁,
    IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure h₁] with z hz hint hlf hzT
  -- The thinned part `z.2.1` is a point measure below `N z.1`.
  have hperc : Percolates r (PointMeasure.mk z.2.1 hint) :=
    (hset _).1 (by rwa [PointMeasure.toMeasure_mk])
  refine hperc.mono ?_
  rw [PointMeasure.toMeasure_mk, ← hz]
  exact Measure.le_add_right le_rfl

variable {d : ℕ} {z : ℝ≥0} {r : ℝ}
  {Q : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))}

/-- Below the threshold for radius `r`, Poisson Boolean percolation has probability zero. -/
theorem IsPoissonPointProcess.measure_percolates_eq_zero_of_lt_criticalIntensityAt
    (hQ : IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume))
    (hz : (z : ℝ≥0∞) < criticalIntensityAt d r) :
    Q {γ | Percolates r γ} = 0 := by
  by_contra hne
  exact hz.not_ge (criticalIntensityAt_le hQ (pos_iff_ne_zero.2 hne))

/-- Above the threshold for radius `r`, Poisson Boolean percolation has probability one. -/
theorem IsPoissonPointProcess.measure_percolates_eq_one_of_criticalIntensityAt_lt
    (hQ : IsPoissonPointProcess Q id ((z : ℝ≥0∞) • volume))
    (hz : criticalIntensityAt d r < z) :
    Q {γ | Percolates r γ} = 1 := by
  refine (hQ.measure_percolates_eq_zero_or_one r).resolve_left fun h0 ↦ ?_
  -- Above the threshold some smaller intensity `z'` percolates with positive probability.
  rw [criticalIntensityAt_def] at hz
  obtain ⟨_, ⟨z', ⟨Q', hQ', hpos⟩, rfl⟩, hz'⟩ := sInf_lt_iff.1 hz
  have hle := hQ.measure_percolates_le (fun s ↦ mul_le_mul_left hz'.le (volume s)) hQ' r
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
  exact ⟨hQ.measure_percolates_eq_zero_or_one (1 / 2),
    hQ.measure_percolates_eq_zero_of_lt_criticalIntensityAt,
    hQ.measure_percolates_eq_one_of_criticalIntensityAt_lt⟩

end TauCeti
