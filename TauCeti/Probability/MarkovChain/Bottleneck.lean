/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# The bottleneck ratio of a Markov chain

For a kernel `κ` and a measure `π`, the measure `π ⊗ₘ κ` on pairs of states is the *edge measure*
`Q` of the chain: `Q(A, B) = (π ⊗ₘ κ) (A ×ˢ B)`, which is `∫⁻ x in A, κ x B ∂π` for measurable
sets, is the mass of the transitions from `A` into `B` when the chain is started from `π`. The
*bottleneck ratio* of a set `A` is `Φ(A) = Q(A, Aᶜ) / π(A)`, the probability that the chain
started from `π` conditioned on `A` leaves `A` in one step, and the bottleneck ratio `Φ⋆` of the
chain is the infimum of `Φ(A)` over the measurable sets with `0 < π(A) ≤ 1/2`, with value zero if
there is no such set.

If `π` is invariant, the chain started from `π` restricted to `A` cannot leave `A` faster than
`Q(A, Aᶜ)` per step. On a finite state space this gives the lower bound
`d(t) ≥ 1 - t Φ(A) - π(A)` for the distance to stationarity, and hence the lower bound
`t_mix(1/4) ≥ 1/(4 Φ⋆)` for the mixing time: a set of small bottleneck ratio slows mixing down.
The mixing-time bounds use `⌈·⌉₊` and the convention `x / 0 = 0`, so they are trivial when
`Φ⋆ = 0`: when some set `A` with `0 < π(A) ≤ 1/2` has `Q(A, Aᶜ) = 0`, and when no such set exists.

The bound on the mass that the chain started from `π` restricted to `A` carries outside `A`,
`Kernel.pow_comp_restrict_apply_compl_le`, is in
`TauCeti.Probability.Kernel.Composition.Power`, and the balance `Q(A, Aᶜ) = Q(Aᶜ, A)` of the
edge measure for an invariant finite `π`, `Kernel.Invariant.compProd_prod_compl_comm`, is in
`TauCeti.Probability.Kernel.Invariance`.

## Main declarations

* `Kernel.bottleneckRatioOf` and `Kernel.bottleneckRatio`: the bottleneck ratios `Φ(A)` and `Φ⋆`.
* `Kernel.bottleneckRatioOf_le_one`: for a Markov kernel, `Φ(A) ≤ 1`.
* `Kernel.one_sub_mul_bottleneckRatioOf_sub_measureReal_le_tvToStationary`: on a finite state
  space, for an invariant probability measure and `π(A) > 0`, `1 - t Φ(A) - π(A) ≤ d(t)`.
* `Kernel.ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le`: on a finite state space, for an
  invariant probability measure and a set `A` with `0 < π(A) ≤ 1/2` and `Φ(A) ≤ b`,
  `⌈(1/2 - ε)/b⌉₊ ≤ t_mix(ε)`.
* `Kernel.ceil_sub_div_bottleneckRatio_le_mixingTime` and
  `Kernel.ceil_one_div_four_mul_bottleneckRatio_le_mixingTime`: on a finite state space, for an
  invariant probability measure, `⌈(1/2 - ε)/Φ⋆⌉₊ ≤ t_mix(ε)`, and in particular
  `⌈1/(4 Φ⋆)⌉₊ ≤ t_mix(1/4)`; both are trivial when `Φ⋆ = 0`.

## Implementation notes

The source bounds the distance between the conditioned law `π[|A]` and its image under one step
by `Φ(A)` and sums over `t` steps. Here the bound on the mass outside `A` is proved by induction
on `t` instead: the time-`t` law of the chain started from `π` restricted to `A` is at most `π`, so
the mass it moves from `A` to `Aᶜ` in one step is at most `Q(A, Aᶜ)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 7.2, the bound (7.10) and
  Theorem 7.4.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] {κ : Kernel α α} {π : Measure α} {A : Set α}

section Ratio

/-- The bottleneck ratio `Φ(A) = Q(A, Aᶜ) / π(A)` of a set `A`, where `Q = π ⊗ₘ κ` is the edge
measure of the chain. For a finite measure `π` and a measurable set `A` of positive mass, it is
the probability that the chain started from `π` conditioned on `A` leaves `A` in one step. Its
value is zero if `π A` is zero or infinite. -/
noncomputable def bottleneckRatioOf (κ : Kernel α α) (π : Measure α) (A : Set α) : ℝ :=
  (π ⊗ₘ κ).real (A ×ˢ Aᶜ) / π.real A

/-- The bottleneck ratio `Φ⋆` of `κ` with respect to `π`: the infimum of the bottleneck ratios
`κ.bottleneckRatioOf π A` of the measurable sets `A` with `0 < π(A) ≤ 1/2`. Its value is zero if
there is no such set, for instance if `π` is a point mass. -/
noncomputable def bottleneckRatio (κ : Kernel α α) (π : Measure α) : ℝ :=
  ⨅ A : {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2},
    κ.bottleneckRatioOf π A

/-- The defining formula of the bottleneck ratio of a set. -/
theorem bottleneckRatioOf_def (κ : Kernel α α) (π : Measure α) (A : Set α) :
    κ.bottleneckRatioOf π A = (π ⊗ₘ κ).real (A ×ˢ Aᶜ) / π.real A := (rfl)

/-- The defining formula of the bottleneck ratio of a chain. -/
theorem bottleneckRatio_def (κ : Kernel α α) (π : Measure α) :
    κ.bottleneckRatio π = ⨅ A : {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2},
      κ.bottleneckRatioOf π A := (rfl)

/-- The empty set has bottleneck ratio zero. -/
@[simp]
theorem bottleneckRatioOf_empty (κ : Kernel α α) (π : Measure α) : κ.bottleneckRatioOf π ∅ = 0 := by
  simp [bottleneckRatioOf_def]

/-- The whole space has bottleneck ratio zero. -/
@[simp]
theorem bottleneckRatioOf_univ (κ : Kernel α α) (π : Measure α) :
    κ.bottleneckRatioOf π univ = 0 := by
  simp [bottleneckRatioOf_def]

/-- The bottleneck ratio of a set is nonnegative. -/
theorem bottleneckRatioOf_nonneg : 0 ≤ κ.bottleneckRatioOf π A :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- For a Markov kernel, the bottleneck ratio of a set is at most one. -/
theorem bottleneckRatioOf_le_one [IsMarkovKernel κ] : κ.bottleneckRatioOf π A ≤ 1 := by
  rw [bottleneckRatioOf_def]
  by_cases hA : π A = ∞
  · simp [measureReal_def, hA]
  by_cases hπ : SFinite π
  · refine div_le_one_of_le₀ (ENNReal.toReal_mono hA ?_) measureReal_nonneg
    calc (π ⊗ₘ κ) (A ×ˢ Aᶜ) ≤ (π ⊗ₘ κ) (Prod.fst ⁻¹' A) :=
          measure_mono (prod_subset_preimage_fst _ _)
      _ ≤ (π ⊗ₘ κ).fst A := Measure.le_map_apply measurable_fst.aemeasurable A
      _ = π A := by rw [Measure.fst_compProd]
  · simp [Measure.compProd_of_not_sfinite _ _ hπ]

/-- The bottleneck ratios of the measurable sets `A` with `0 < π(A) ≤ 1/2` are bounded below. -/
theorem bddBelow_range_bottleneckRatioOf :
    BddBelow (range fun A : {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2} ↦
      κ.bottleneckRatioOf π A) :=
  ⟨0, forall_mem_range.2 fun _ ↦ bottleneckRatioOf_nonneg⟩

/-- The bottleneck ratio of a chain is nonnegative. -/
theorem bottleneckRatio_nonneg : 0 ≤ κ.bottleneckRatio π :=
  Real.iInf_nonneg fun _ ↦ bottleneckRatioOf_nonneg

/-- The bottleneck ratio of a chain is at most that of each measurable set `A` with
`0 < π(A) ≤ 1/2`. -/
theorem bottleneckRatio_le_bottleneckRatioOf (hA : MeasurableSet A) (h₀ : 0 < π.real A)
    (h₁ : π.real A ≤ 1 / 2) : κ.bottleneckRatio π ≤ κ.bottleneckRatioOf π A := by
  rw [bottleneckRatio_def]
  exact ciInf_le bddBelow_range_bottleneckRatioOf ⟨A, hA, h₀, h₁⟩

/-- If some measurable set `A` has `0 < π(A) ≤ 1/2`, a lower bound for the bottleneck ratios of
all such sets bounds the bottleneck ratio of the chain. -/
theorem le_bottleneckRatio_iff (h : ∃ A, MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2)
    {r : ℝ} :
    r ≤ κ.bottleneckRatio π ↔ ∀ A, MeasurableSet A → 0 < π.real A → π.real A ≤ 1 / 2 →
      r ≤ κ.bottleneckRatioOf π A := by
  obtain ⟨A, hA⟩ := h
  have : Nonempty {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2} := ⟨⟨A, hA⟩⟩
  rw [bottleneckRatio_def, le_ciInf_iff bddBelow_range_bottleneckRatioOf]
  exact ⟨fun h A hA h₀ h₁ ↦ h ⟨A, hA, h₀, h₁⟩, fun h ⟨A, hA, h₀, h₁⟩ ↦ h A hA h₀ h₁⟩

/-- If no measurable set `A` has `0 < π(A) ≤ 1/2`, the bottleneck ratio of the chain takes the
value zero. -/
theorem bottleneckRatio_eq_zero_of_forall
    (h : ∀ A, MeasurableSet A → 0 < π.real A → 1 / 2 < π.real A) : κ.bottleneckRatio π = 0 := by
  have : IsEmpty {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2} :=
    ⟨fun ⟨A, hA, h₀, h₁⟩ ↦ (h A hA h₀).not_ge h₁⟩
  rw [bottleneckRatio_def, Real.iInf_of_isEmpty]

/-- The bottleneck ratio of a chain with respect to a point mass is zero: every measurable set
has mass `0` or `1`. -/
@[simp]
theorem bottleneckRatio_dirac (κ : Kernel α α) (x : α) :
    κ.bottleneckRatio (Measure.dirac x) = 0 := by
  refine bottleneckRatio_eq_zero_of_forall fun A hA h₀ ↦ ?_
  by_cases hx : x ∈ A
  · norm_num [measureReal_def, Measure.dirac_apply_of_mem hx]
  · simp [measureReal_def, Measure.dirac_apply' x hA, hx] at h₀

/-- For a Markov kernel, the bottleneck ratio of the chain is at most one. -/
theorem bottleneckRatio_le_one [IsMarkovKernel κ] : κ.bottleneckRatio π ≤ 1 := by
  by_cases h : ∃ A, MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2
  · obtain ⟨A, hA, h₀, h₁⟩ := h
    exact (bottleneckRatio_le_bottleneckRatioOf hA h₀ h₁).trans bottleneckRatioOf_le_one
  · push Not at h
    rw [bottleneckRatio_eq_zero_of_forall h]
    exact zero_le_one

end Ratio

section MixingTime

variable [Finite α] [MeasurableSingletonClass α] [IsMarkovKernel κ] [IsProbabilityMeasure π]

/-- **Bottlenecks slow mixing.** On a finite state space, for an invariant probability measure
`π` and a set `A` with `π(A) > 0`, the distance to stationarity after `t` steps is at least
`1 - t Φ(A) - π(A)`. -/
theorem one_sub_mul_bottleneckRatioOf_sub_measureReal_le_tvToStationary (hπ : κ.Invariant π)
    (hA : 0 < π.real A) (t : ℕ) :
    1 - t * κ.bottleneckRatioOf π A - π.real A ≤ κ.tvToStationary π t := by
  have hAm : MeasurableSet A := A.toFinite.measurableSet
  have hA₀ : π A ≠ 0 := fun h ↦ hA.ne' (by simp [measureReal_def, h])
  have := cond_isProbabilityMeasure (μ := π) hA₀
  -- After `t` steps, the chain started from `π` conditioned on `A` is outside `A` with
  -- probability at most `t Φ(A)`.
  have hflow : ((κ ^ t) ∘ₘ π[|A]).real Aᶜ ≤ t * κ.bottleneckRatioOf π A := by
    have h := pow_comp_restrict_apply_compl_le hπ.def.le hAm (ae_of_all _ fun _ ↦ prob_le_one) t
    rw [← Measure.compProd_apply_prod hAm hAm.compl] at h
    calc ((κ ^ t) ∘ₘ π[|A]).real Aᶜ = (π.real A)⁻¹ * ((κ ^ t) ∘ₘ π.restrict A).real Aᶜ := by
          simp [cond, measureReal_def]
      _ ≤ (π.real A)⁻¹ * (t * (π ⊗ₘ κ).real (A ×ˢ Aᶜ)) := by
          gcongr
          simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) h
      _ = t * κ.bottleneckRatioOf π A := by
          rw [bottleneckRatioOf_def]
          ring
  have htv := κ.tvDist_pow_comp_div_two_le_tvToStationary (π := π) (t := t) π[|A]
  have hset := abs_measureReal_sub_le_tvDist_div_two (μ := (κ ^ t) ∘ₘ π[|A]) (ν := π)
    (by simp) Aᶜ
  have hc : π.real Aᶜ = 1 - π.real A := probReal_compl_eq_one_sub hAm
  linarith [neg_abs_le ((((κ ^ t) ∘ₘ π[|A])).real Aᶜ - π.real Aᶜ)]

/-- On a finite state space, for an invariant probability measure, the mixing time `t_mix(ε)` is
at least `(1/2 - ε)/Φ⋆`. When `Φ⋆ = 0`, which is also its value when no set has
`0 < π(A) ≤ 1/2`, the left side is `0` and the bound is trivial. -/
theorem ceil_sub_div_bottleneckRatio_le_mixingTime (hπ : κ.Invariant π) (ε : ℝ) :
    (⌈(1 / 2 - ε) / κ.bottleneckRatio π⌉₊ : ℕ∞) ≤ κ.mixingTime π ε := by
  rcases eq_or_ne (κ.mixingTime π ε) ⊤ with h | h
  · simp [h]
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp h
  rw [← ht, Nat.cast_le, Nat.ceil_le]
  have hd : κ.tvToStationary π t ≤ ε := mixingTime_le_iff.mp ht.ge
  by_cases hne : ∃ A, MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2
  swap
  · push Not at hne
    rw [bottleneckRatio_eq_zero_of_forall hne, div_zero]
    exact Nat.cast_nonneg t
  -- Each admissible set `A` gives `1/2 - ε ≤ 1 - t Φ(A) - π(A) + t Φ(A) - 1/2 ≤ t Φ(A)`.
  have key : ∀ A, MeasurableSet A → 0 < π.real A → π.real A ≤ 1 / 2 →
      1 / 2 - ε ≤ t * κ.bottleneckRatioOf π A := fun A _ h₀ h₁ ↦ by
    linarith [one_sub_mul_bottleneckRatioOf_sub_measureReal_le_tvToStationary hπ h₀ t]
  refine div_le_of_le_mul₀ bottleneckRatio_nonneg (Nat.cast_nonneg t) ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht₀
  · obtain ⟨A, hA, h₀, h₁⟩ := hne
    simpa using key A hA h₀ h₁
  · have ht₀' : (0 : ℝ) < t := Nat.cast_pos.mpr ht₀
    rw [← div_le_iff₀' ht₀']
    exact (le_bottleneckRatio_iff hne).2 fun A hA h₀ h₁ ↦ (div_le_iff₀' ht₀').2 (key A hA h₀ h₁)

/-- **A set of small bottleneck ratio slows mixing.** On a finite state space, for an invariant
probability measure `π` and a set `A` with `0 < π(A) ≤ 1/2` whose bottleneck ratio is at most
`b`, the mixing time `t_mix(ε)` is at least `(1/2 - ε)/b`. Unlike
`Kernel.ceil_sub_div_bottleneckRatio_le_mixingTime`, this bound does not go through `Φ⋆`, so it
is not trivial when `Φ⋆ = 0` but `b > 0`. -/
theorem ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le (hπ : κ.Invariant π)
    (h₀ : 0 < π.real A) (h₁ : π.real A ≤ 1 / 2) {b : ℝ} (hb : κ.bottleneckRatioOf π A ≤ b)
    (ε : ℝ) : (⌈(1 / 2 - ε) / b⌉₊ : ℕ∞) ≤ κ.mixingTime π ε := by
  rcases eq_or_ne (κ.mixingTime π ε) ⊤ with h | h
  · simp [h]
  obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp h
  rw [← ht, Nat.cast_le, Nat.ceil_le]
  have hd : κ.tvToStationary π t ≤ ε := mixingTime_le_iff.mp ht.ge
  have hA := one_sub_mul_bottleneckRatioOf_sub_measureReal_le_tvToStationary hπ h₀ t
  have hbt : (t : ℝ) * κ.bottleneckRatioOf π A ≤ t * b :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg t)
  exact div_le_of_le_mul₀ (bottleneckRatioOf_nonneg.trans hb) (Nat.cast_nonneg t) (by linarith)

/-- **Bottlenecks slow mixing.** On a finite state space, for an invariant probability measure,
the mixing time `t_mix(1/4)` is at least `1/(4 Φ⋆)`. When `Φ⋆ = 0`, which is also its value when
no set has `0 < π(A) ≤ 1/2`, the left side is `0` and the bound is trivial. -/
theorem ceil_one_div_four_mul_bottleneckRatio_le_mixingTime (hπ : κ.Invariant π) :
    (⌈1 / (4 * κ.bottleneckRatio π)⌉₊ : ℕ∞) ≤ κ.mixingTime π (1 / 4) := by
  have h := ceil_sub_div_bottleneckRatio_le_mixingTime hπ (1 / 4)
  have he : (1 / 2 - 1 / 4 : ℝ) / κ.bottleneckRatio π = 1 / (4 * κ.bottleneckRatio π) := by
    ring
  rwa [he] at h

end MixingTime

end ProbabilityTheory.Kernel
