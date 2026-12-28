/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Integral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Total variation of mixtures of kernel rows

Averaging two kernels against the same finite measure bounds the total variation distance of
the mixtures by the corresponding weighted sum of row distances. On every source space, a mixture of
the rows by a probability measure is at most as far from a fixed finite measure as the farthest row
(`MeasureTheory.Measure.tvDist_comp_le_of_forall_tvDist_le`).

A finite kernel contracts the distance of two finite measures of equal mass, on every source space,
by the largest distance between its rows, measured by half of Mathlib's total variation distance
(`MeasureTheory.Measure.tvDist_comp_le_mul`): for a Hahn decomposition `t`, `tᶜ` of the two
mixtures, their distance is the difference of the means of `x ↦ κ x tᶜ - κ x t`, and the values of
this function at two points differ by at most the distance of the two rows.

A Markov kernel never increases the total variation distance (the data processing inequality
`MeasureTheory.Measure.etvDist_comp_le`, and `MeasureTheory.Measure.tvDist_comp_le` for the
real-valued distance): on the two parts of a Hahn decomposition, the excess of one mixture over
the other on any event is at most the excess mass of one initial measure over the other.

If the rows of a Markov kernel `κ` have a common minorant `M`, then half of the distance between two
rows is at most `1 - M(β)`, so this is a contraction factor
(`MeasureTheory.Measure.tvDist_comp_le_mul_of_ae_le`). For probability mass functions this is
`PMF.tsum_abs_bind_sub_le`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 4.7 and Lemma 4.11.
-/

public section

open ProbabilityTheory Set
open scoped BigOperators

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- On a finite discrete source, the real mass of a measurable event after applying a finite
kernel is the sum of its masses under the rows, weighted by the initial singleton masses. -/
theorem measureReal_comp_apply_eq_sum [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    {s : Set β} (hs : MeasurableSet s) :
    (κ ∘ₘ μ).real s = ∑ x, μ.real {x} * (κ x).real s := by
  rw [measureReal_def, Measure.bind_apply hs κ.aemeasurable, lintegral_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [measureReal_def, measureReal_def, ENNReal.toReal_mul, mul_comm]

variable [MeasurableSingletonClass α]

/-- The total variation distance of two mixtures with the same weights is at most the
weighted sum of the total variation distances of their components. -/
theorem tvDist_comp_le_sum [Fintype α] (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    tvDist (κ ∘ₘ μ) (η ∘ₘ μ) ≤ ∑ x, μ.real {x} * tvDist (κ x) (η x) := by
  classical
  rw [tvDist_eq_iSup_finPartition_abs]
  refine Real.iSup_le (fun P ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg tvDist_nonneg)
  simp only [measureReal_comp_apply_eq_sum _ _ (Subtype.property _)]
  calc
    _ = ∑ p ∈ P.parts, |∑ x, μ.real {x} * ((κ x).real p - (η x).real p)| := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ P.parts, ∑ x, μ.real {x} * |(κ x).real p - (η x).real p| := by
      apply Finset.sum_le_sum
      intro p _
      simpa [abs_mul, abs_of_nonneg measureReal_nonneg] using
        Finset.abs_sum_le_sum_abs (s := Finset.univ)
          (fun x ↦ μ.real {x} * ((κ x).real p - (η x).real p))
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      apply Finset.sum_le_sum
      exact fun x _ ↦ mul_le_mul_of_nonneg_left
        (sum_abs_measureReal_sub_le_tvDist P) measureReal_nonneg

section DataProcessing

omit [MeasurableSingletonClass α]

/-- On the part of a Hahn decomposition where `μ` exceeds `ν`, the excess of `κ ∘ₘ μ` over
`κ ∘ₘ ν` on any measurable event is at most the excess mass `μ sᶜ - ν sᶜ`. -/
private theorem comp_apply_le_add_of_isHahnDecomposition (κ : Kernel α β)
    [IsZeroOrMarkovKernel κ] {μ ν : Measure α} [IsFiniteMeasure ν] {s : Set α}
    (hs : IsHahnDecomposition μ ν s)
    {A : Set β} (hA : MeasurableSet A) : (κ ∘ₘ μ) A ≤ (κ ∘ₘ ν) A + (μ sᶜ - ν sᶜ) := by
  rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable,
    ← lintegral_add_compl _ hs.measurableSet (μ := μ),
    ← lintegral_add_compl _ hs.measurableSet (μ := ν)]
  have h1 : ∫⁻ x in s, κ x A ∂μ ≤ ∫⁻ x in s, κ x A ∂ν := lintegral_mono' hs.le_on le_rfl
  have h2 : ∫⁻ x in sᶜ, κ x A ∂μ ≤ ∫⁻ x in sᶜ, κ x A ∂ν + (μ sᶜ - ν sᶜ) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hs.ge_on_compl]
    rw [lintegral_add_measure, add_comm]
    gcongr
    calc ∫⁻ x, κ x A ∂(μ.restrict sᶜ - ν.restrict sᶜ)
        ≤ ∫⁻ _, 1 ∂(μ.restrict sᶜ - ν.restrict sᶜ) := lintegral_mono fun x ↦ prob_le_one
      _ = μ sᶜ - ν sᶜ := by
        rw [lintegral_one, Measure.sub_apply MeasurableSet.univ hs.ge_on_compl,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  calc _ ≤ ∫⁻ x in s, κ x A ∂ν + (∫⁻ x in sᶜ, κ x A ∂ν + (μ sᶜ - ν sᶜ)) := add_le_add h1 h2
    _ = _ := (add_assoc _ _ _).symm

/-- **Data processing for total variation.** A Markov kernel (or the zero kernel) does not
increase the extended total variation distance: `etvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ etvDist μ ν`. -/
theorem etvDist_comp_le (κ : Kernel α β) [IsZeroOrMarkovKernel κ] (μ ν : Measure α) :
    etvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  swap
  · rw [etvDist_of_not_isFiniteMeasure hfin]
    exact le_top
  obtain ⟨_, _⟩ := hfin
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.etvDist_eq, add_comm]
  refine etvDist_le_of_forall_le_add (fun A hA ↦ comp_apply_le_add_of_isHahnDecomposition κ hs hA)
    fun A hA ↦ ?_
  simpa only [compl_compl] using comp_apply_le_add_of_isHahnDecomposition κ hs.compl hA

/-- **Data processing for total variation.** A Markov kernel (or the zero kernel) does not
increase the total variation distance: `tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν`. When `μ` or `ν`
is not finite, both sides are the junk value `0`. -/
theorem tvDist_comp_le (κ : Kernel α β) [IsZeroOrMarkovKernel κ] (μ ν : Measure α) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ tvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    exact ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_comp_le κ μ ν)
  rw [tvDist_of_not_isFiniteMeasure hfin]
  rcases eq_zero_or_isMarkovKernel κ with rfl | _
  · simp
  refine (tvDist_of_not_isFiniteMeasure fun h ↦ hfin ⟨⟨?_⟩, ⟨?_⟩⟩).le
  · rw [← Measure.comp_apply_univ (κ := κ)]
    exact h.1.measure_univ_lt_top
  · rw [← Measure.comp_apply_univ (κ := κ)]
    exact h.2.measure_univ_lt_top

/-- The mean under `ρ` of the difference of the masses that the rows of `κ` give to `tᶜ` and `t`. -/
private theorem integral_measureReal_compl_sub (κ : Kernel α β) [IsFiniteKernel κ] (ρ : Measure α)
    [IsFiniteMeasure ρ] {t : Set β} (ht : MeasurableSet t) :
    ∫ x, ((κ x).real tᶜ - (κ x).real t) ∂ρ = (κ ∘ₘ ρ).real tᶜ - (κ ∘ₘ ρ).real t := by
  rw [integral_sub (Kernel.IsFiniteKernel.integrable ρ κ ht.compl)
      (Kernel.IsFiniteKernel.integrable ρ κ ht),
    bind_apply_real κ.aemeasurable ht (.of_forall fun _ ↦ measure_ne_top _ _),
    bind_apply_real κ.aemeasurable ht.compl (.of_forall fun _ ↦ measure_ne_top _ _)]

/-- The difference of the masses of `tᶜ` and `t` changes by at most the total variation distance. -/
private theorem measureReal_compl_sub_sub_le_tvDist (μ ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {t : Set β} (ht : MeasurableSet t) :
    μ.real tᶜ - μ.real t - (ν.real tᶜ - ν.real t) ≤ tvDist μ ν := by
  have h1 := abs_measureReal_sub_le_tvDist (μ := μ.restrict t) (ν := ν.restrict t) .univ
  have h2 := abs_measureReal_sub_le_tvDist (μ := μ.restrict tᶜ) (ν := ν.restrict tᶜ) .univ
  have h3 := tvDist_restrict_add_compl (μ := μ) (ν := ν) ht
  simp only [measureReal_restrict_apply_univ] at h1 h2
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

/-- **Convexity of the total variation distance**: if every row of a finite kernel `κ` is within `c`
of a finite measure `π`, then so is every mixture of the rows by a probability measure. -/
theorem tvDist_comp_le_of_forall_tvDist_le (κ : Kernel α β) [IsFiniteKernel κ] (μ : Measure α)
    [IsProbabilityMeasure μ] {π : Measure β} [IsFiniteMeasure π] {c : ℝ}
    (h : ∀ x, tvDist (κ x) π ≤ c) : tvDist (κ ∘ₘ μ) π ≤ c := by
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition (κ ∘ₘ μ) π
  have hint := integral_mono (μ := μ)
    ((Kernel.IsFiniteKernel.integrable μ κ ht.measurableSet.compl).sub
      (Kernel.IsFiniteKernel.integrable μ κ ht.measurableSet))
    (integrable_const (c + (π.real tᶜ - π.real t))) fun x ↦ by
      simp only [Pi.sub_apply]
      linarith [measureReal_compl_sub_sub_le_tvDist (κ x) π ht.measurableSet, h x]
  simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at hint
  rw [integral_measureReal_compl_sub κ μ ht.measurableSet] at hint
  rw [ht.tvDist_eq]
  linarith

/-- **Contraction by the largest row distance**: let a set `s` carry both of the finite measures `μ`
and `ν` of equal mass. If the total variation distance between every two rows of a finite kernel `κ`
from points of `s` is at most `2 * c`, then `κ` contracts the total variation distance of `μ` and
`ν` by the factor `c`. -/
theorem tvDist_comp_le_mul (κ : Kernel α β) [IsFiniteKernel κ] {μ ν : Measure α}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) {s : Set α} (hμ : ∀ᵐ x ∂μ, x ∈ s)
    (hν : ∀ᵐ x ∂ν, x ∈ s) {c : ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, tvDist (κ x) (κ y) ≤ 2 * c) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * tvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  -- The distance of the mixtures is the difference of the means of `G x = κ x tᶜ - κ x t`.
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition (κ ∘ₘ μ) (κ ∘ₘ ν)
  have hm {A : Set β} (hA : MeasurableSet A) : Measurable fun x ↦ (κ x).real A :=
    (κ.measurable_coe hA).ennreal_toReal
  let G : α → ℝ := fun x ↦ (κ x).real tᶜ - (κ x).real t
  have hosc (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) : G x - G y ≤ 2 * c :=
    (measureReal_compl_sub_sub_le_tvDist (κ x) (κ y) ht.measurableSet).trans (h x hx y hy)
  have hGm : Measurable G := (hm ht.measurableSet.compl).sub (hm ht.measurableSet)
  have hint := abs_integral_sub_integral_le_mul_tvDist_div_two_of_forall_mem_sub_le hmass
    hGm.aestronglyMeasurable hGm.aestronglyMeasurable hμ hν hosc
  rw [integral_measureReal_compl_sub κ μ ht.measurableSet,
    integral_measureReal_compl_sub κ ν ht.measurableSet] at hint
  rw [ht.tvDist_eq]
  linarith [(abs_le.1 hint).2]

/-- **Contraction under a common minorant**: if a measure `M` lies below almost every row of a
Markov kernel `κ`, for both of the measures `μ` and `ν` of equal mass, then `κ` contracts their
total variation distance by the factor `1 - M(β)`. -/
theorem tvDist_comp_le_mul_of_ae_le {κ : Kernel α β} [IsMarkovKernel κ] {μ ν : Measure α}
    (hmass : μ univ = ν univ) {M : Measure β}
    (hμ : ∀ᵐ x ∂μ, M ≤ κ x) (hν : ∀ᵐ x ∂ν, M ≤ κ x) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ (1 - M.real univ) * tvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ
  · refine tvDist_comp_le_mul κ hmass (s := {x | M ≤ κ x}) hμ hν fun x hx y hy ↦ ?_
    refine (tvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
    have : IsFiniteMeasure M := isFiniteMeasure_of_le (κ x) hx
    have h1 : M.real Aᶜ ≤ (κ x).real Aᶜ := ENNReal.toReal_mono (measure_ne_top _ _) (hx Aᶜ)
    have h2 : M.real A ≤ (κ y).real A := ENNReal.toReal_mono (measure_ne_top _ _) (hy A)
    linarith [measureReal_add_measureReal_compl (μ := M) hA,
      probReal_add_probReal_compl (μ := κ x) hA]
  · -- The mixtures have the masses of `μ` and `ν`, so both distances are the junk value `0`.
    have h : ¬ IsFiniteMeasure (κ ∘ₘ μ) := fun h ↦
      hfin ⟨by rw [← Measure.comp_apply_univ (κ := κ)]; exact h.measure_univ_lt_top⟩
    simp [tvDist_of_not_isFiniteMeasure_left hfin, tvDist_of_not_isFiniteMeasure_left h]

end DataProcessing

end MeasureTheory.Measure
