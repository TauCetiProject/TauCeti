/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
public import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.Limit
import TauCeti.MeasureTheory.Measure.SetwiseLimit
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Total variation of kernel mixtures and invariant probabilities

Averaging two kernels against the same finite measure bounds the total variation distance of
the mixtures by the corresponding weighted sum of row distances. Applying this to an optimal
coupling of two initial measures gives a contraction bound with the largest row distance as
the factor, using half of Mathlib's total variation distance for that factor.

A Markov kernel never increases the total variation distance (the data processing inequality
`MeasureTheory.Measure.etvDist_comp_le`, and `MeasureTheory.Measure.tvDist_comp_le` for the
real-valued distance): on the two parts of a Hahn decomposition, the excess of one mixture over
the other on any event is at most the excess mass of one initial measure over the other.

## Invariant probabilities

If the iterates `Pⁿ x` of a Markov kernel converge uniformly over measurable sets, they give
criteria for invariance, existence and uniqueness of invariant probability measures shared by
Doeblin's and Harris's ergodic theorems.

## Further results

* `ProbabilityTheory.Kernel.invariant_of_forall_abs_pow_apply_real_sub_le`: A probability measure to
  which the iterates of a Markov kernel from one state converge uniformly over measurable sets is
  invariant.
* `ProbabilityTheory.Kernel.exists_invariant_probability_of_forall_abs_pow_apply_real_sub_le`: If
  the iterates of a Markov kernel from one state are Cauchy, uniformly over measurable sets, with
  rate `ε n → 0`, then there is an invariant probability measure `π` such that `|Pⁿ(x, A) - π A| ≤ ε
  n` for every `n` and every measurable set `A`.
* `ProbabilityTheory.Kernel.eq_of_invariant_of_forall_abs_pow_apply_real_sub_le`: If from every
  state `x` the iterates of a Markov kernel approach a probability measure `π` on every measurable
  set, with error at most `ε x n` and `ε x n → 0`, then every invariant probability measure equals
  `π`.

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

/-- On a finite discrete source, a finite kernel contracts the total variation distance between
finite measures of equal mass by a factor `c` if the distance between every pair of rows is at
most `2 * c`. -/
theorem tvDist_comp_le_mul [Finite α] (μ : Measure α) (κ : Kernel α β) [IsFiniteKernel κ]
    {ν : Measure α} [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    {c : ℝ} (h : ∀ x y, tvDist (κ x) (κ y) ≤ 2 * c) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ c * tvDist μ ν := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨γ, hγ, hopt⟩ := TauCeti.isLeast_measureReal_ne_of_isCoupling hmass |>.1
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have hne : γ.real {z | z.1 ≠ z.2} = tvDist μ ν / 2 := hopt
  have hmix := γ.tvDist_comp_le_sum (κ.comap Prod.fst measurable_fst)
    (κ.comap Prod.snd measurable_snd)
  simp only [Kernel.coe_comap, Function.comp_def] at hmix
  rw [← Measure.bind_map measurable_fst.aemeasurable κ.aemeasurable,
    ← Measure.bind_map measurable_snd.aemeasurable κ.aemeasurable] at hmix
  rw [← Measure.fst, ← Measure.snd, hγ.fst_eq, hγ.snd_eq] at hmix
  refine hmix.trans ?_
  calc
    _ ≤ ∑ z ∈ Finset.univ.filter (fun z : α × α ↦ z.1 ≠ z.2), γ.real {z} * (2 * c) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z.1 = z.2
      · simp [hz, tvDist_self]
      · simp only [hz, ne_eq, not_false_eq_true, ite_true]
        exact mul_le_mul_of_nonneg_left (h _ _) measureReal_nonneg
    _ = c * tvDist μ ν := by
      rw [← Finset.sum_mul, sum_measureReal_singleton]
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      -- Optimality identifies the off-diagonal mass with half of the initial distance.
      rw [hne]
      ring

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

/-- A probability measure to which the iterates of a Markov kernel from one state converge
uniformly over measurable sets is invariant. -/
theorem Kernel.invariant_of_forall_abs_pow_apply_real_sub_le (P : Kernel E E) [IsMarkovKernel P]
    {x : E} {π : Measure E} [IsProbabilityMeasure π] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hπ : ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x).real A - π.real A| ≤ ε n) :
    P.Invariant π := by
  refine P.invariant_of_tendsto_pow_apply
    (fun A hA ↦ MeasureTheory.tendsto_measure_of_tendsto_measureReal
      (TauCeti.tendsto_of_dist_le_of_tendsto_zero hε
        (Filter.Eventually.of_forall fun n ↦ by simpa only [Real.dist_eq] using hπ n A hA)))
    (fun A hA ↦ ?_)
  have hreal : Tendsto (fun n ↦ ∫ y, (P y).real A ∂((P ^ n) x)) atTop
      (𝓝 (∫ y, (P y).real A ∂π)) := by
    refine TauCeti.tendsto_of_dist_le_of_tendsto_zero hε (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.dist_eq]
    have hm := (P.measurable_coe hA).ennreal_toReal
    refine (abs_integral_sub_le_of_forall_abs_measureReal_sub_le (μ := (P ^ n) x)
      (ν := π) (M := 1) (by simp) zero_le_one (hπ n)
      hm.aestronglyMeasurable hm.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)).trans_eq (one_mul _)
  have hconv (μ : Measure E) :
      (∫⁻ y, P y A ∂μ).toReal = ∫ y, (P y).real A ∂μ := by
    rw [← Measure.bind_apply hA P.aemeasurable, ← measureReal_def]
    exact Measure.bind_apply_real P.aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)
  have hfin (μ : Measure E) [IsProbabilityMeasure μ] : ∫⁻ y, P y A ∂μ ≠ ∞ := by
    rw [← Measure.bind_apply hA P.aemeasurable]
    exact measure_ne_top (P ∘ₘ μ) A
  refine (ENNReal.tendsto_toReal_iff (fun n ↦ hfin _) (hfin π)).1 ?_
  simpa only [hconv] using hreal

/-- If the iterates of a Markov kernel from one state are Cauchy, uniformly over measurable sets,
with rate `ε n → 0`, then there is an invariant probability measure `π` such that
`|Pⁿ(x, A) - π A| ≤ ε n` for every `n` and every measurable set `A`. -/
theorem Kernel.exists_invariant_probability_of_forall_abs_pow_apply_real_sub_le
    (P : Kernel E E) [IsMarkovKernel P] {x : E} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n k, ∀ A, MeasurableSet A →
      |((P ^ n) x).real A - ((P ^ (n + k)) x).real A| ≤ ε n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π ∧
      ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x).real A - π.real A| ≤ ε n := by
  obtain ⟨π, hπprob, hπ⟩ := MeasureTheory.exists_isProbabilityMeasure_forall_abs_measureReal_sub_le
    (μ := fun n ↦ (P ^ n) x) (fun n ↦ IsMarkovKernel.pow P n |>.isProbabilityMeasure x) hε
    (fun n m hnm A hA ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact hc n k A hA)
  have := hπprob
  exact ⟨π, hπprob, P.invariant_of_forall_abs_pow_apply_real_sub_le hε hπ, hπ⟩

/-- If from every state `x` the iterates of a Markov kernel approach a probability measure `π`
on every measurable set, with error at most `ε x n` and `ε x n → 0`, then every invariant
probability measure equals `π`. -/
theorem Kernel.eq_of_invariant_of_forall_abs_pow_apply_real_sub_le
    (P : Kernel E E) [IsMarkovKernel P] {π π' : Measure E}
    [IsProbabilityMeasure π] [IsProbabilityMeasure π'] (hπ' : P.Invariant π')
    {ε : E → ℕ → ℝ} (hε : ∀ x, Tendsto (ε x) atTop (𝓝 0))
    (hπ : ∀ x n, ∀ A, MeasurableSet A → |((P ^ n) x).real A - π.real A| ≤ ε x n) :
    π' = π := by
  suffices hsuf : π' = π' univ • π by
    simpa using hsuf
  refine Kernel.Invariant.eq_smul_of_tendsto_pow_apply hπ' (bound := fun _ ↦ 1)
    (fun n ↦ ae_of_all _ fun x ↦ by simp) (by simp)
    (fun A hA ↦ ae_of_all _ fun x ↦ MeasureTheory.tendsto_measure_of_tendsto_measureReal
      (TauCeti.tendsto_of_dist_le_of_tendsto_zero (hε x)
        (Filter.Eventually.of_forall fun n ↦ by simpa only [Real.dist_eq] using hπ x n A hA)))

end ProbabilityTheory

end

end
