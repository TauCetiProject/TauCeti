/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Domination
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Separation distance of a Markov chain

The separation distance of a kernel `κ` from a measure `π`, for the chain started at `x` and run
for `t` steps, is

```text
s_x(t) = sup_y (1 - κ^t(x, {y}) / π {y}),
```

the largest relative deficit of the `t`-step law below `π`. A state with `π {y} = 0` contributes
`1`, through the junk value `a / 0 = 0` of real division, so `s_x(t) = 1` as soon as `π` misses a
state. The `t`-step law always dominates `(1 - s_x(t)) • π` state by state, and when `π` charges
every state `s_x(t)` is the least `s` with this property. This one-sided comparison is what
strong stationary times control: such a time bounds `s_x(t)` by the probability that it has not
yet occurred.

For a Markov kernel and a probability measure `π` on a space with measurable singletons, the
separation distance lies in `[0, 1]` and dominates half of Mathlib's total variation distance
from the `t`-step law to `π`. If `π` is invariant, `s_x` is nonincreasing. The remaining results
assume a finite state space. For an invariant probability measure `π`, `s_x` is submultiplicative,
`s_x(t + u) ≤ s_x(t) · sup_z s_z(u)`. For a chain reversible with respect to a positive `π`, it
is controlled at time `2 t` by the worst-case distance `D(t)` between two starts at time `t`:
`s_x(2 t) ≤ 1 - (1 - D(t))²`.

## Main declarations

* `ProbabilityTheory.Kernel.sepDist`: the separation distance `s_x(t)`.
* `ProbabilityTheory.Kernel.one_sub_sepDist_mul_le`: the `t`-step law dominates
  `(1 - s_x(t)) • π` at every state; `ProbabilityTheory.Kernel.sepDist_le_iff_forall_one_sub_mul_le`
  is the converse when `π` charges every state.
* `ProbabilityTheory.Kernel.tvDist_pow_apply_div_two_le_sepDist`: on a space with measurable
  singletons, half the total variation distance from the `t`-step law to `π` is at most
  `s_x(t)`.
* `ProbabilityTheory.Kernel.ofReal_one_sub_sepDist_smul_le`: on a space with measurable
  singletons, the `t`-step law of a finite kernel dominates the measure `(1 - s_x(t)) • π`.
* `ProbabilityTheory.Kernel.sepDist_antitone`: on such a space, for a finite kernel and an invariant
  measure, `s_x` is nonincreasing.
* `ProbabilityTheory.Kernel.sepDist_add_le`: on a finite state space, for an invariant
  probability measure, `s_x(t + u) ≤ s_x(t) · sup_z s_z(u)`.
* `ProbabilityTheory.Kernel.sepDist_two_mul_le`: on a finite state space, for a reversible chain
  with a positive stationary law, `s_x(2 t) ≤ 1 - (1 - D(t))²`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 6.4: Lemmas 6.16 and 6.17 and
  Exercise 6.4.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- The separation distance `s_x(t) = sup_y (1 - κ^t(x, {y}) / π {y})` of the `t`-step law of
`κ` started at `x` from the measure `π`. A state with `π {y} = 0` contributes `1`. Every term is
at most `1`, so on a nonempty space the supremum is a genuine supremum; on the empty space the
value is `0`. -/
noncomputable def sepDist (κ : Kernel α α) (π : Measure α) (x : α) (t : ℕ) : ℝ :=
  ⨆ y, 1 - ((κ ^ t) x).real {y} / π.real {y}

/-- The supremum formula for the separation distance. -/
theorem sepDist_def (κ : Kernel α α) (π : Measure α) (x : α) (t : ℕ) :
    κ.sepDist π x t = ⨆ y, 1 - ((κ ^ t) x).real {y} / π.real {y} := (rfl)

variable {κ : Kernel α α} {π : Measure α} {x : α} {t u : ℕ}

/-- The separation distance is at most `1`, since every relative deficit is. -/
theorem sepDist_le_one : κ.sepDist π x t ≤ 1 :=
  Real.iSup_le (fun _ ↦ sub_le_self _ (div_nonneg measureReal_nonneg measureReal_nonneg))
    zero_le_one

/-- The relative deficit of the `t`-step law at each state is at most the separation distance. -/
theorem one_sub_div_le_sepDist (y : α) :
    1 - ((κ ^ t) x).real {y} / π.real {y} ≤ κ.sepDist π x t :=
  le_ciSup ⟨1, forall_mem_range.mpr fun _ ↦
    sub_le_self _ (div_nonneg measureReal_nonneg measureReal_nonneg)⟩ y

/-- On a nonempty space, the separation distance is at most `r` exactly when every relative
deficit is. -/
theorem sepDist_le_iff [Nonempty α] {r : ℝ} :
    κ.sepDist π x t ≤ r ↔ ∀ y, 1 - ((κ ^ t) x).real {y} / π.real {y} ≤ r :=
  ⟨fun h y ↦ (one_sub_div_le_sepDist y).trans h, ciSup_le⟩

/-- A state of zero `π`-mass forces the separation distance to be `1`. -/
theorem sepDist_eq_one_of_measureReal_eq_zero {y : α} (hy : π.real {y} = 0) :
    κ.sepDist π x t = 1 :=
  le_antisymm sepDist_le_one <| by
    have h := one_sub_div_le_sepDist (κ := κ) (π := π) (x := x) (t := t) y
    rwa [hy, div_zero, sub_zero] at h

/-- A state of zero real mass for the `t`-step law forces the separation distance to be `1`. -/
theorem sepDist_eq_one_of_measureReal_pow_apply_eq_zero {y : α}
    (hy : ((κ ^ t) x).real {y} = 0) : κ.sepDist π x t = 1 :=
  sepDist_le_one.antisymm <| (one_sub_div_le_sepDist y).trans' (by simp [hy])

/-- The `t`-step law dominates `(1 - s_x(t)) • π` at every state. -/
theorem one_sub_sepDist_mul_le (y : α) :
    (1 - κ.sepDist π x t) * π.real {y} ≤ ((κ ^ t) x).real {y} := by
  rcases eq_or_ne (π.real {y}) 0 with hy | hy
  · rw [hy, mul_zero]
    exact measureReal_nonneg
  · have hpos : 0 < π.real {y} := measureReal_nonneg.lt_of_ne' hy
    have h := one_sub_div_le_sepDist (κ := κ) (π := π) (x := x) (t := t) y
    rwa [sub_le_comm, le_div_iff₀ hpos] at h

/-- When `π` charges every state, the separation distance is at most `r` exactly when the
`t`-step law dominates `(1 - r) • π` at every state; so `s_x(t)` is the least such `r`. -/
theorem sepDist_le_iff_forall_one_sub_mul_le [Nonempty α] (hπ : ∀ y, π.real {y} ≠ 0) {r : ℝ} :
    κ.sepDist π x t ≤ r ↔ ∀ y, (1 - r) * π.real {y} ≤ ((κ ^ t) x).real {y} := by
  rw [sepDist_le_iff]
  refine forall_congr' fun y ↦ ?_
  rw [sub_le_comm, le_div_iff₀ (measureReal_nonneg.lt_of_ne' (hπ y))]

/-- If `κ` is finite, `π` charges every state and `c • π ≤ κ^t(x, ·)`, then `s_x(t) ≤ 1 - c`. -/
theorem sepDist_le_one_sub_toReal_of_smul_le [IsFiniteKernel κ] {c : ENNReal}
    (hπ : ∀ y, π {y} ≠ 0) (h : c • π ≤ (κ ^ t) x) : κ.sepDist π x t ≤ 1 - c.toReal := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa only [ENNReal.toReal_zero, sub_zero] using sepDist_le_one
  have : Nonempty α := ⟨x⟩
  have hπ' (y : α) : π.real {y} ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hπ y, fun hy ↦
    measure_ne_top ((κ ^ t) x) {y} <| top_unique <| by simpa [hy, hc] using h {y}⟩
  refine (sepDist_le_iff_forall_one_sub_mul_le hπ').2 fun y ↦ ?_
  simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top _ _) (h {y})

section MeasurableSingletonClass

variable [MeasurableSingletonClass α]

/-- For a finite kernel on a space with measurable singletons, the `t`-step law dominates the
measure `(1 - s_x(t)) • π`. If `π` or the `t`-step law misses a state, the factor is `0`. -/
theorem ofReal_one_sub_sepDist_smul_le [IsFiniteKernel κ] :
    ENNReal.ofReal (1 - κ.sepDist π x t) • π ≤ (κ ^ t) x := by
  rcases (sepDist_le_one (κ := κ) (π := π) (x := x) (t := t)).eq_or_lt with hs | hs
  · simp only [hs, sub_self, ENNReal.ofReal_zero, zero_smul, Measure.zero_le]
  have h (y : α) : ((κ ^ t) x).real {y} ≠ 0 ∧ π.real {y} ≠ 0 := div_ne_zero_iff.1 fun hy ↦ by
    linarith [one_sub_div_le_sepDist (κ := κ) (π := π) (x := x) (t := t) y]
  -- The `t`-step law is finite and charges every state, so there are only countably many.
  have : Countable α := countable_univ_iff.mp <|
    (Measure.countable_positiveSingletons ((κ ^ t) x)).mono fun y _ ↦
      (Measure.mem_positiveSingletons_iff _ y).2 (ENNReal.toReal_ne_zero.mp (h y).1).1
  exact Measure.ofReal_smul_le_of_forall_mul_measureReal_le
    (fun y ↦ (ENNReal.toReal_ne_zero.mp (h y).2).2) one_sub_sepDist_mul_le

/-- Half the total variation distance from the `t`-step law to `π` is at most the separation
distance, since the `t`-step law dominates the measure `(1 - s_x(t)) • π`. -/
theorem tvDist_pow_apply_div_two_le_sepDist [IsMarkovKernel κ] [IsProbabilityMeasure π] :
    tvDist ((κ ^ t) x) π / 2 ≤ κ.sepDist π x t :=
  tvDist_div_two_le_of_smul_le ofReal_one_sub_sepDist_smul_le

/-- For a finite kernel with an invariant measure, `s_x(t + 1) ≤ s_x(t)`. -/
theorem sepDist_succ_le [IsFiniteKernel κ] (hπ : κ.Invariant π) :
    κ.sepDist π x (t + 1) ≤ κ.sepDist π x t := by
  by_cases! h : ∃ y, π.real {y} = 0
  · exact h.elim fun y hy ↦ by simp only [sepDist_eq_one_of_measureReal_eq_zero hy, le_refl]
  -- The kernel fixes the multiple of `π` below the `t`-step law.
  have hle : ENNReal.ofReal (1 - κ.sepDist π x t) • π ≤ (κ ^ (t + 1)) x := by
    rw [← (hπ.smul _).def, pow_succ', mul_def, comp_apply]
    exact Measure.bind_mono_left κ.aemeasurable ofReal_one_sub_sepDist_smul_le
  simpa [sepDist_le_one] using
    sepDist_le_one_sub_toReal_of_smul_le (fun y ↦ (ENNReal.toReal_ne_zero.1 (h y)).1) hle

/-- For a finite kernel with an invariant measure, the separation distance is nonincreasing. -/
theorem sepDist_antitone [IsFiniteKernel κ] (hπ : κ.Invariant π) (x : α) :
    Antitone (κ.sepDist π x) := antitone_nat_of_succ_le fun _ ↦ sepDist_succ_le hπ

/-- For a Markov kernel and a probability measure, the separation distance is nonnegative. -/
theorem sepDist_nonneg [IsMarkovKernel κ] [IsProbabilityMeasure π] : 0 ≤ κ.sepDist π x t :=
  (div_nonneg tvDist_nonneg zero_le_two).trans tvDist_pow_apply_div_two_le_sepDist

end MeasurableSingletonClass

section Finite

variable [Finite α] [MeasurableSingletonClass α]

omit [Finite α] in
/-- For an invariant finite measure, the masses of the `u`-step rows at a state `y` of positive
`π`-mass, weighted by `π` and normalized by `π {y}`, sum to `1`. -/
private theorem sum_measureReal_mul_pow_apply_div [Fintype α] [IsFiniteKernel κ]
    [IsFiniteMeasure π] (hπ : κ.Invariant π) {y : α} (hy : π.real {y} ≠ 0) (u : ℕ) :
    ∑ z, π.real {z} * (((κ ^ u) z).real {y} / π.real {y}) = 1 := by
  have hinv : π.real {y} = ∑ z, π.real {z} * ((κ ^ u) z).real {y} := by
    conv_lhs => rw [← hπ.pow_comp u]
    rw [Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton y)]
  simp only [← mul_div_assoc, ← Finset.sum_div, ← hinv, div_self hy]

omit [Finite α] in
/-- For an invariant finite measure, splitting `t + u` steps at time `t` writes the relative
deficit at a state `y` of positive `π`-mass as a sum over the state reached at time `t`. -/
private theorem one_sub_pow_add_div_eq_sum [Fintype α] [IsFiniteKernel κ] [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {y : α} (hy : π.real {y} ≠ 0) :
    1 - ((κ ^ (t + u)) x).real {y} / π.real {y} =
      ∑ z, (π.real {z} - ((κ ^ t) x).real {z}) * (((κ ^ u) z).real {y} / π.real {y}) := by
  rw [Nat.add_comm, Kernel.pow_add, Kernel.comp_apply,
    Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton y)]
  simp only [sub_mul, Finset.sum_sub_distrib, sum_measureReal_mul_pow_apply_div hπ hy,
    Finset.sum_div, mul_div_assoc]

/-- **Submultiplicativity of the separation distance.** For an invariant probability measure,
`s_x(t + u) ≤ s_x(t) · sup_z s_z(u)`. -/
theorem sepDist_add_le [IsMarkovKernel κ] [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.sepDist π x (t + u) ≤ κ.sepDist π x t * ⨆ z, κ.sepDist π z u := by
  have := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  have hS : BddAbove (range fun z ↦ κ.sepDist π z u) :=
    ⟨1, forall_mem_range.mpr fun _ ↦ sepDist_le_one⟩
  refine sepDist_le_iff.mpr fun y ↦ ?_
  rcases eq_or_ne (π.real {y}) 0 with hy | hy
  · -- A state outside the support of `π` makes every separation distance equal to `1`.
    have h1 : ⨆ z, κ.sepDist π z u = 1 := by
      simp only [sepDist_eq_one_of_measureReal_eq_zero hy, ciSup_const]
    rw [sepDist_eq_one_of_measureReal_eq_zero hy, h1, one_mul]
    exact (one_sub_div_le_sepDist y).trans sepDist_le_one
  rw [one_sub_pow_add_div_eq_sum hπ hy]
  set S := ⨆ z, κ.sepDist π z u
  have hsum : ∑ z, (π.real {z} - ((κ ^ t) x).real {z}) = 0 := by
    simp [Finset.sum_sub_distrib]
  -- Each `κ^u(z, y) / π {y}` is at least `1 - S`.
  have hc (z : α) : 0 ≤ ((κ ^ u) z).real {y} / π.real {y} - (1 - S) := by
    linarith [one_sub_div_le_sepDist (κ := κ) (π := π) (x := z) (t := u) y, le_ciSup hS z]
  calc ∑ z, (π.real {z} - ((κ ^ t) x).real {z}) * (((κ ^ u) z).real {y} / π.real {y})
      = ∑ z, (π.real {z} - ((κ ^ t) x).real {z}) *
          (((κ ^ u) z).real {y} / π.real {y} - (1 - S)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
    _ ≤ ∑ z, κ.sepDist π x t * (π.real {z} * (((κ ^ u) z).real {y} / π.real {y}) -
          (1 - S) * π.real {z}) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hz := one_sub_sepDist_mul_le (κ := κ) (π := π) (x := x) (t := t) z
        nlinarith [hc z]
    _ = κ.sepDist π x t * S := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_measureReal_mul_pow_apply_div hπ hy,
          ← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
        ring

/-- **Separation distance of a reversible chain.** For a Markov kernel reversible with respect to
a probability measure `π` that charges every state, the separation distance at time `2 t` is
controlled by the worst-case distance `D(t)` between two starts at time `t`:
`s_x(2 t) ≤ 1 - (1 - D(t))²`. -/
theorem sepDist_two_mul_le [IsMarkovKernel κ] [IsProbabilityMeasure π]
    (hrev : κ.IsReversible π) (hpos : ∀ y, π {y} ≠ 0) :
    κ.sepDist π x (2 * t) ≤ 1 - (1 - κ.tvBetweenStarts t) ^ 2 := by
  have := Fintype.ofFinite α
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  have hpos' (z : α) : 0 < π.real {z} :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff).mpr (hpos z))
  -- Detailed balance for the `t`-step kernel, in real form.
  have hdb (z y : α) :
      π.real {z} * ((κ ^ t) z).real {y} = π.real {y} * ((κ ^ t) y).real {z} := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (isReversible_iff_singleton.mp (hrev.pow t) z y)
  refine sepDist_le_iff.mpr fun y ↦ ?_
  -- By reversibility, `κ^(2t)(x, y) / π {y} = ∑ z, κ^t(x, z) κ^t(y, z) / π {z}`.
  have hexp : ((κ ^ (2 * t)) x).real {y} / π.real {y} =
      ∑ z, ((κ ^ t) x).real {z} * ((κ ^ t) y).real {z} / π.real {z} := by
    rw [two_mul, Kernel.pow_add, Kernel.comp_apply,
      Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton y), Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [div_eq_div_iff (hpos' y).ne' (hpos' z).ne']
    linear_combination ((κ ^ t) x).real {z} * hdb z y
  -- The common part `ρ` of the two `t`-step laws has mass at least `1 - D(t)`.
  set ρ := (κ ^ t) x ⊓ (κ ^ t) y
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ inf_le_left
  have hm : 1 - κ.tvBetweenStarts t ≤ ρ.real univ := by
    linarith [probReal_univ (μ := (κ ^ t) x),
      κ.tvDist_pow_apply_div_two_le_tvBetweenStarts (t := t) x y,
      tvDist_eq_two_mul_measureReal_univ_sub_inf (μ := (κ ^ t) x) (ν := (κ ^ t) y) (by simp)]
  -- By Sedrakyan's lemma, the squared mass of `ρ` is at most `κ^(2t)(x, y) / π {y}`.
  have hcs : ρ.real univ ^ 2 ≤
      ∑ z, ((κ ^ t) x).real {z} * ((κ ^ t) y).real {z} / π.real {z} := by
    have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun z ↦ ρ.real {z})
      fun z _ ↦ hpos' z
    simp only [sum_measureReal_singleton, Finset.coe_univ, probReal_univ, div_one] at h
    refine h.trans (Finset.sum_le_sum fun z _ ↦ div_le_div_of_nonneg_right ?_ (hpos' z).le)
    simp only [sq, measureReal_def]
    exact mul_le_mul (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 inf_le_left _))
      (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 inf_le_right _))
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [hexp]
  nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr tvBetweenStarts_le_one) hm 2]

end Finite

end ProbabilityTheory.Kernel
