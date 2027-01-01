/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Integral.PositiveTruncation
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Tight.Moment

/-!
# Law of the real-valued likelihood ratio

For probability measures the law is a point mass at one for identical measures and at zero
for mutually singular measures. It is carried by `[0, ∞)`, and its mean records the mass of the
absolutely continuous part. Families of these laws with bounded masses of `Q` are relatively
compact, and their weak limits are again carried by `[0, ∞)`.

## Main definitions

* `MeasureTheory.Measure.likelihoodRatioLaw P Q`: the law of `dQ/dP` under `P`.

## Main results

* `MeasureTheory.Measure.ae_nonneg_likelihoodRatioLaw`: the law gives no mass to negative reals.
* `MeasureTheory.Measure.integrable_id_likelihoodRatioLaw`,
  `MeasureTheory.Measure.integral_id_likelihoodRatioLaw`: for finite `Q` the law has a mean, the
  mass of the absolutely continuous part of `Q`.
* `MeasureTheory.Measure.integral_id_likelihoodRatioLaw_eq_one_iff`: for a probability measure `Q`
  the mean is `1` exactly when `Q ≪ P`.
* `MeasureTheory.Measure.integral_positiveTruncation_likelihoodRatioLaw`,
  `MeasureTheory.Measure.integral_positiveTruncation_likelihoodRatioLaw_le`: the truncated means
  are the integrals of `min (dQ/dP) k` under `P`, at most the mass of `Q`.
* `MeasureTheory.Measure.ae_nonneg_of_tendsto_likelihoodRatioLaw`: a weak limit of such laws gives
  no mass to negative reals.
* `MeasureTheory.Measure.isCompact_closure_range_likelihoodRatioLaw`: such laws form a relatively
  compact set when the masses of the measures `Q i` are bounded.
-/

public section

open Filter Set TauCeti TauCeti.MeasureTheory Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of `ω ↦ (Q.rnDeriv P ω).toReal` under the probability measure `P`.
Infinite derivative values map to zero. For finite `Q` the derivative is finite almost
everywhere under `P`, so this is the usual law of the likelihood ratio. -/
noncomputable def likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P] :
    ProbabilityMeasure ℝ :=
  P.toProbabilityMeasure.map fun ω ↦ (Q.rnDeriv P ω).toReal

/-- The law of the likelihood ratio, as a measure. -/
theorem coe_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P] :
    (P.likelihoodRatioLaw Q : Measure ℝ) = P.map fun ω ↦ (Q.rnDeriv P ω).toReal :=
  (rfl)

/-- If `Q` is singular to `P`, the likelihood ratio has law `δ₀`. -/
theorem MutuallySingular.coe_likelihoodRatioLaw {P Q : Measure Ω} [IsProbabilityMeasure P]
    (h : Q ⟂ₘ P) : (P.likelihoodRatioLaw Q : Measure ℝ) = dirac 0 := by
  rw [Measure.coe_likelihoodRatioLaw, map_congr (g := fun _ ↦ 0) (by
    filter_upwards [h.rnDeriv_ae_eq_zero] with ω hω
    simp [hω]), map_const, measure_univ, one_smul]

/-- The likelihood ratio of a probability measure with respect to itself has law `δ₁`. -/
@[simp]
theorem coe_likelihoodRatioLaw_self (P : Measure Ω) [IsProbabilityMeasure P] :
    (P.likelihoodRatioLaw P : Measure ℝ) = dirac 1 := by
  rw [coe_likelihoodRatioLaw, map_congr (g := fun _ ↦ 1) (by
    filter_upwards [rnDeriv_self P] with ω hω
    simp [hω]), map_const, measure_univ, one_smul]

/-- The mean of the likelihood ratio is the total mass of the part of `Q` that is absolutely
continuous with respect to `P`. -/
theorem integral_id_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] :
    ∫ v, v ∂(P.likelihoodRatioLaw Q : Measure ℝ) =
      Q.real univ - (Q.singularPart P).real univ := by
  rw [coe_likelihoodRatioLaw, integral_map
    (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable (by fun_prop), integral_toReal_rnDeriv']

/-- The law of the likelihood ratio is carried by `[0, ∞)`. -/
theorem ae_nonneg_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P] :
    ∀ᵐ x ∂(P.likelihoodRatioLaw Q : Measure ℝ), 0 ≤ x := by
  rw [coe_likelihoodRatioLaw, ae_map_iff (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable
    measurableSet_Ici]
  exact ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg

/-- For finite `Q` the law of the likelihood ratio has a mean. Its value is
`integral_id_likelihoodRatioLaw`. -/
theorem integrable_id_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsFiniteMeasure Q] : Integrable (fun x ↦ x) (P.likelihoodRatioLaw Q : Measure ℝ) := by
  rw [coe_likelihoodRatioLaw, integrable_map_measure (by fun_prop)
    (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable]
  exact integrable_toReal_rnDeriv

/-- For probability measures the mean of the likelihood ratio is `1` exactly when `Q` is absolutely
continuous with respect to `P`. -/
theorem integral_id_likelihoodRatioLaw_eq_one_iff {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ∫ v, v ∂(P.likelihoodRatioLaw Q : Measure ℝ) = 1 ↔ Q ≪ P := by
  rw [integral_id_likelihoodRatioLaw, probReal_univ, sub_eq_self, measureReal_eq_zero_iff,
    measure_univ_eq_zero, singularPart_eq_zero]

/-! ### Truncated means -/

/-- The truncated mean of a likelihood ratio, as an integral over the sample space. -/
theorem integral_positiveTruncation_likelihoodRatioLaw (P Q : Measure Ω) [IsProbabilityMeasure P]
    (k : ℕ) :
    ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ) =
      ∫ ω, min (Q.rnDeriv P ω).toReal k ∂P := by
  rw [coe_likelihoodRatioLaw, integral_map
    (measurable_rnDeriv Q P).ennreal_toReal.aemeasurable (by fun_prop)]
  simp only [positiveTruncation_of_nonneg ENNReal.toReal_nonneg]

/-- The truncated means of a likelihood ratio are at most the mass of `Q`. -/
theorem integral_positiveTruncation_likelihoodRatioLaw_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsFiniteMeasure Q] (k : ℕ) :
    ∫ x, positiveTruncation k x ∂(P.likelihoodRatioLaw Q : Measure ℝ) ≤ Q.real univ := by
  rw [integral_positiveTruncation_likelihoodRatioLaw]
  refine (integral_min_le_left integrable_toReal_rnDeriv (integrable_const (k : ℝ))).trans ?_
  rw [integral_toReal_rnDeriv']
  exact sub_le_self _ measureReal_nonneg

/-! ### Weak limits -/

/-- A weak limit of laws of likelihood ratios is carried by `[0, ∞)`. -/
theorem ae_nonneg_of_tendsto_likelihoodRatioLaw {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {l : Filter ι} [l.NeBot] {P Q : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {V : ProbabilityMeasure ℝ}
    (hV : Tendsto (fun i ↦ (P i).likelihoodRatioLaw (Q i)) l (𝓝 V)) :
    ∀ᵐ x ∂(V : Measure ℝ), 0 ≤ x :=
  mem_ae_iff.2 <| ProbabilityMeasure.measure_compl_eq_zero_of_tendsto (K := Ici 0) isClosed_Ici
    (.of_forall fun i ↦ mem_ae_iff.1 (ae_nonneg_likelihoodRatioLaw (P i) (Q i))) hV

/-- The laws of the likelihood ratios `dQ i / dP i` form a relatively compact set of probability
measures when the masses of the `Q i` are bounded, in particular for probability measures `Q i`. -/
theorem isCompact_closure_range_likelihoodRatioLaw {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hQ : ∀ i, Q i univ ≤ C) :
    IsCompact (closure (range fun i ↦ (P i).likelihoodRatioLaw (Q i))) := by
  refine isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_of_lintegral_edist_rpow_le 0 one_pos hC ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [coe_likelihoodRatioLaw, lintegral_map (by fun_prop)
    (measurable_rnDeriv _ _).ennreal_toReal]
  calc ∫⁻ ω, edist ((Q i).rnDeriv (P i) ω).toReal 0 ^ (1 : ℝ) ∂P i
      ≤ ∫⁻ ω, (Q i).rnDeriv (P i) ω ∂P i := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ENNReal.rpow_one, edist_zero_right, Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
    _ ≤ C := (lintegral_rnDeriv_le).trans (hQ i)

end MeasureTheory.Measure
