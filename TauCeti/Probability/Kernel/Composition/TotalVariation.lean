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
public import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit

/-!
# Total variation of kernel mixtures and invariant probabilities

Averaging two kernels against the same finite measure bounds the total variation distance of
the mixtures by the corresponding weighted sum of row distances on a finite discrete source.
On arbitrary measurable spaces, applying a finite kernel contracts the total variation between
equal-mass measures by a factor bounded by half the largest distance between rows.

A Markov kernel never increases the total variation distance (the data processing inequality
`MeasureTheory.Measure.etvDist_comp_le`, and `MeasureTheory.Measure.tvDist_comp_le` for the
real-valued distance): on the two parts of a Hahn decomposition, the excess of one mixture over
the other on any event is at most the excess mass of one initial measure over the other.

## Invariant probabilities

Total variation convergence of the iterates of a finite initial measure under a Markov or zero
kernel implies invariance of the finite limit. A uniform Cauchy bound on measurable sets for
the iterates of an initial probability law gives an invariant probability limit with the same
bound.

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

omit [MeasurableSingletonClass α] in
/-- A finite kernel contracts the total variation distance between finite measures of equal
mass by a factor `c` if every pair of rows has total variation distance at most `2 * c`. -/
theorem tvDist_comp_le_mul (μ : Measure α) (κ : Kernel α β) [IsFiniteKernel κ]
    {ν : Measure α} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {c : ℝ} (h : ∀ x y, tvDist (κ x) (κ y) ≤ 2 * c) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * tvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (κ ∘ₘ μ) (κ ∘ₘ ν)
  let f (x : α) := (κ x).real s - (κ x).real sᶜ
  have hf : Measurable f :=
    (κ.measurable_coe hs.measurableSet).ennreal_toReal.sub
      (κ.measurable_coe hs.measurableSet.compl).ennreal_toReal
  have hosc (x y : α) : f x - f y ≤ 2 * c := by
    have habs := abs_measureReal_sub_add_abs_measureReal_compl_sub_le_tvDist
      (μ := κ x) (ν := κ y) hs.measurableSet
    dsimp [f]
    linarith [h x y, le_abs_self ((κ x).real s - (κ y).real s),
      neg_le_abs ((κ x).real sᶜ - (κ y).real sᶜ)]
  have hre (η : Measure α) [IsFiniteMeasure η] :
      (∫ x, f x ∂η) = (κ ∘ₘ η).real s - (κ ∘ₘ η).real sᶜ := by
    rw [integral_sub (Kernel.IsFiniteKernel.integrable η κ hs.measurableSet)
      (Kernel.IsFiniteKernel.integrable η κ hs.measurableSet.compl)]
    rw [Measure.bind_apply_real κ.aemeasurable hs.measurableSet
        (.of_forall fun _ ↦ measure_ne_top _ _),
      Measure.bind_apply_real κ.aemeasurable hs.measurableSet.compl
        (.of_forall fun _ ↦ measure_ne_top _ _)]
  have hb := abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le hmass
    hf.aestronglyMeasurable hf.aestronglyMeasurable hosc
  rw [hre μ, hre ν] at hb
  linarith [hs.tvDist_eq, (abs_le.mp hb).1, (abs_le.mp hb).2]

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

end DataProcessing

end MeasureTheory.Measure

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The finite total variation limit of the iterates of a finite initial measure under a
Markov or zero kernel is invariant. -/
theorem Kernel.invariant_of_tendsto_tvDist_pow_comp (P : Kernel E E) [IsZeroOrMarkovKernel P]
    {μ π : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (htv : Tendsto (fun n : ℕ ↦ tvDist ((P ^ n : Kernel E E) ∘ₘ μ) π) atTop (𝓝 0)) :
    P.Invariant π := by
  have hstep : Tendsto (fun n ↦ tvDist (P ∘ₘ ((P ^ n : Kernel E E) ∘ₘ μ)) (P ∘ₘ π))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ Measure.tvDist_comp_le P _ _) htv
  have hshift (n : ℕ) : P ∘ₘ ((P ^ n : Kernel E E) ∘ₘ μ) = (P ^ (n + 1) : Kernel E E) ∘ₘ μ := by
    rw [pow_succ', Kernel.mul_def, Measure.comp_assoc]
  simp only [hshift] at hstep
  exact eq_of_tendsto_tvDist hstep (htv.comp (tendsto_add_atTop_nat 1))

/-- If the real-valued difference between iterates `n` and `n + k` from a probability law of a
Markov kernel is bounded by `ε n` for every `k` and every measurable set, with `ε n → 0`,
there is an invariant probability measure `π` within `ε n` of iterate `n` on those sets. -/
theorem Kernel.exists_invariant_probability_of_forall_abs_pow_comp_measureReal_sub_le
    (P : Kernel E E) [IsMarkovKernel P] {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n k, ∀ A, MeasurableSet A →
      |((P ^ n : Kernel E E) ∘ₘ μ₀).real A -
        ((P ^ (n + k) : Kernel E E) ∘ₘ μ₀).real A| ≤ ε n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π ∧
      ∀ n, ∀ A, MeasurableSet A → |((P ^ n : Kernel E E) ∘ₘ μ₀).real A - π.real A| ≤ ε n := by
  let μ (n : ℕ) := (P ^ n : Kernel E E) ∘ₘ μ₀
  have : ∀ n, IsProbabilityMeasure (μ n) := fun _ ↦ inferInstance
  have hb : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
    simpa using hε.const_mul 2
  have hc' (n m : ℕ) (hnm : n ≤ m) : tvDist (μ n) (μ m) ≤ 2 * ε n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    apply (tvDist_le_two_mul_iff (by simp : (μ n) univ = (μ (n + k)) univ)).2
    intro A hA
    linarith [(abs_le.1 (hc n k A hA)).2]
  obtain ⟨π, hπfin, hle⟩ := exists_isFiniteMeasure_forall_tvDist_le hc' hb
  have htend : Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ tvDist_nonneg) hle hb
  have hπprob := isProbabilityMeasure_of_tendsto_tvDist htend
  have hπ n A (_ : MeasurableSet A) : |(μ n).real A - π.real A| ≤ ε n := by
    have h := abs_measureReal_sub_le_tvDist_div_two (μ := μ n) (ν := π) (by simp) A
    linarith [hle n]
  exact ⟨π, hπprob, P.invariant_of_tendsto_tvDist_pow_comp htend, hπ⟩

end ProbabilityTheory

end

end
