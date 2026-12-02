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

## Main declarations

* `Kernel.Invariant.compProd_prod_compl_comm`: for an invariant finite measure of a Markov kernel,
  `Q(A, Aᶜ) = Q(Aᶜ, A)`.
* `Kernel.Invariant.pow_comp_restrict_apply_compl_le`: for an invariant measure of a Markov
  kernel, the chain started from `π` restricted to `A` carries at most `t Q(A, Aᶜ)` outside `A`
  after `t` steps.
* `Kernel.bottleneckRatioOf` and `Kernel.bottleneckRatio`: the bottleneck ratios `Φ(A)` and `Φ⋆`.
* `Kernel.bottleneckRatioOf_le_one`: for a Markov kernel, `Φ(A) ≤ 1`.
* `Kernel.one_sub_mul_bottleneckRatioOf_sub_measureReal_le_tvToStationary`: on a finite state
  space, for an invariant probability measure and `π(A) > 0`, `1 - t Φ(A) - π(A) ≤ d(t)`.
* `Kernel.ceil_sub_div_bottleneckRatio_le_mixingTime` and
  `Kernel.ceil_one_div_four_mul_bottleneckRatio_le_mixingTime`: on a finite state space, for an
  invariant probability measure, `⌈(1/2 - ε)/Φ⋆⌉₊ ≤ t_mix(ε)`, and in particular
  `⌈1/(4 Φ⋆)⌉₊ ≤ t_mix(1/4)`.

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

section Flow

/-- For an invariant finite measure `π` of a Markov kernel `κ`, the edge measure `π ⊗ₘ κ` gives
the transitions out of a measurable set `A` the same mass as the transitions into it. -/
theorem Invariant.compProd_prod_compl_comm [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (hA : MeasurableSet A) :
    (π ⊗ₘ κ) (A ×ˢ Aᶜ) = (π ⊗ₘ κ) (Aᶜ ×ˢ A) := by
  have hout : (π ⊗ₘ κ) (A ×ˢ A) + (π ⊗ₘ κ) (A ×ˢ Aᶜ) = π A := by
    rw [← measure_union (disjoint_prod.2 (.inr disjoint_compl_right)) (hA.prod hA.compl),
      ← prod_union, union_compl_self, Measure.compProd_apply_prod hA .univ]
    simp
  have hin : (π ⊗ₘ κ) (A ×ˢ A) + (π ⊗ₘ κ) (Aᶜ ×ˢ A) = π A := by
    rw [← measure_union (disjoint_prod.2 (.inl disjoint_compl_right)) (hA.compl.prod hA),
      ← union_prod, union_compl_self, univ_prod, ← Measure.snd_apply hA, Measure.snd_compProd,
      hπ.def]
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).1 (hout.trans hin.symm)

/-- For an invariant measure `π` of a Markov kernel `κ` and a measurable set `A`, the chain
started from `π` restricted to `A` carries mass at most `t` times the one-step flow
`∫⁻ x in A, κ x Aᶜ ∂π` outside `A` after `t` steps. -/
theorem Invariant.pow_comp_restrict_apply_compl_le [IsMarkovKernel κ] (hπ : κ.Invariant π)
    (hA : MeasurableSet A) (t : ℕ) :
    ((κ ^ t) ∘ₘ π.restrict A) Aᶜ ≤ t * ∫⁻ x in A, κ x Aᶜ ∂π := by
  induction t with
  | zero => simp [one_def, hA.compl]
  | succ t ih =>
    set ν := (κ ^ t) ∘ₘ π.restrict A
    -- The law at time `t` of the chain started from `π` restricted to `A` is at most `π`.
    have hν : ν ≤ π := by
      calc ν ≤ ν + (κ ^ t) ∘ₘ π.restrict Aᶜ := Measure.le_add_right le_rfl
        _ = π := by
          rw [← Measure.comp_add, Measure.restrict_add_restrict_compl hA, hπ.pow_comp]
    -- Multiplication in the kernel monoid is composition, so `κ ^ (1 + t) = κ ∘ₖ κ ^ t`.
    rw [Nat.add_comm, pow_add, pow_one, ← Measure.comp_assoc,
      Measure.bind_apply hA.compl κ.aemeasurable, ← lintegral_add_compl _ hA]
    calc ∫⁻ x in A, κ x Aᶜ ∂ν + ∫⁻ x in Aᶜ, κ x Aᶜ ∂ν
        ≤ ∫⁻ x in A, κ x Aᶜ ∂π + ∫⁻ _ in Aᶜ, 1 ∂ν :=
          add_le_add (lintegral_mono' (Measure.restrict_mono le_rfl hν) le_rfl)
            (lintegral_mono fun _ ↦ prob_le_one)
      _ ≤ ∫⁻ x in A, κ x Aᶜ ∂π + t * ∫⁻ x in A, κ x Aᶜ ∂π := by
          rw [setLIntegral_one]
          exact add_le_add le_rfl ih
      _ = ((1 + t : ℕ) : ℝ≥0∞) * ∫⁻ x in A, κ x Aᶜ ∂π := by
          push_cast
          ring

end Flow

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

/-- The bottleneck ratio of a chain is nonnegative. -/
theorem bottleneckRatio_nonneg : 0 ≤ κ.bottleneckRatio π :=
  Real.iInf_nonneg fun _ ↦ bottleneckRatioOf_nonneg

/-- The bottleneck ratio of a chain is at most that of each measurable set `A` with
`0 < π(A) ≤ 1/2`. -/
theorem bottleneckRatio_le_bottleneckRatioOf (hA : MeasurableSet A) (h₀ : 0 < π.real A)
    (h₁ : π.real A ≤ 1 / 2) : κ.bottleneckRatio π ≤ κ.bottleneckRatioOf π A := by
  rw [bottleneckRatio_def]
  exact ciInf_le (f := fun B : {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2} ↦
    κ.bottleneckRatioOf π B) ⟨0, forall_mem_range.2 fun _ ↦ bottleneckRatioOf_nonneg⟩
    ⟨A, hA, h₀, h₁⟩

/-- If some measurable set `A` has `0 < π(A) ≤ 1/2`, a lower bound for the bottleneck ratios of
all such sets bounds the bottleneck ratio of the chain. -/
theorem le_bottleneckRatio_iff (h : ∃ A, MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2)
    {r : ℝ} :
    r ≤ κ.bottleneckRatio π ↔ ∀ A, MeasurableSet A → 0 < π.real A → π.real A ≤ 1 / 2 →
      r ≤ κ.bottleneckRatioOf π A := by
  obtain ⟨A, hA⟩ := h
  have : Nonempty {A : Set α // MeasurableSet A ∧ 0 < π.real A ∧ π.real A ≤ 1 / 2} := ⟨⟨A, hA⟩⟩
  rw [bottleneckRatio_def, le_ciInf_iff ⟨0, forall_mem_range.2 fun _ ↦ bottleneckRatioOf_nonneg⟩]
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
    have h := hπ.pow_comp_restrict_apply_compl_le hAm t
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
at least `(1/2 - ε)/Φ⋆`. -/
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
    rw [mul_comm, ← div_le_iff₀ ht₀']
    refine (le_bottleneckRatio_iff hne).2 fun A hA h₀ h₁ ↦ ?_
    rw [div_le_iff₀ ht₀', mul_comm]
    exact key A hA h₀ h₁

/-- **Bottlenecks slow mixing.** On a finite state space, for an invariant probability measure,
the mixing time `t_mix(1/4)` is at least `1/(4 Φ⋆)`. -/
theorem ceil_one_div_four_mul_bottleneckRatio_le_mixingTime (hπ : κ.Invariant π) :
    (⌈1 / (4 * κ.bottleneckRatio π)⌉₊ : ℕ∞) ≤ κ.mixingTime π (1 / 4) := by
  have h := ceil_sub_div_bottleneckRatio_le_mixingTime hπ (1 / 4)
  have he : (1 / 2 - 1 / 4 : ℝ) / κ.bottleneckRatio π = 1 / (4 * κ.bottleneckRatio π) := by
    ring
  rwa [he] at h

end MixingTime

end ProbabilityTheory.Kernel
