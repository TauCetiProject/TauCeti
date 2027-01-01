/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniformly random functions between finite types

Under the uniform law on the functions `ι → Ω` between finite types, the values at the points of
`ι` are independent and uniform on `Ω` (`TauCeti.Probability.uniformOn_univ_pi`). This file computes
the probability that such a function is constant on a set of points, which for birthdays
`f : ι → Ω` is the probability that a group of people all share a birthday, and the law of the
indicator that two of them share a birthday.

## Main results

* `TauCeti.Probability.uniformOn_univ_real_setOf_isConstOn`: a uniformly random function into a
  type with `d` points is constant on a finite set `s` with probability `d⁻¹ ^ (#s - 1)`.
* `TauCeti.Probability.hasLaw_indicator_one_setOf_apply_eq_apply`: the indicator that such a
  function takes the same value at two distinct points is a Bernoulli variable with mean `d⁻¹`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Function

namespace TauCeti.Probability

variable {ι Ω : Type*} [Finite ι] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Under the uniform law on the functions from a finite type `ι` to a finite nonempty type `Ω`
with `d` points, a function is constant on a finite set `s` with probability `d⁻¹ ^ (#s - 1)`
(which is `1` for `s = ∅`, by truncated subtraction). For birthdays `f : ι → Ω`, this is the
probability that the people in `s` all share a birthday. -/
theorem uniformOn_univ_real_setOf_isConstOn [Nonempty Ω] (s : Finset ι) :
    (uniformOn (Set.univ : Set (ι → Ω))).real {f | IsConstOn f s} =
      (Fintype.card Ω : ℝ)⁻¹ ^ (#s - 1) := by
  classical
  have := Fintype.ofFinite ι
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  -- the functions constant on `s` with value `c` at `i₀` are those with value `c` on `s`, free
  -- off `s`
  have hfib (c : Ω) : #{f : ι → Ω | IsConstOn f s ∧ f i₀ = c} =
      Fintype.card Ω ^ (Fintype.card ι - #s) := by
    have hset : ({f : ι → Ω | IsConstOn f s ∧ f i₀ = c} : Finset (ι → Ω)) =
        Fintype.piFinset fun i ↦ if i ∈ s then {c} else univ := by
      ext f
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hf, rfl⟩ i
        split_ifs with hi
        · exact mem_singleton.2 (hf hi hi₀)
        · exact mem_univ _
      · intro h
        have h' : ∀ i ∈ s, f i = c := fun i hi ↦ by simpa [hi] using h i
        exact ⟨.of_forall_eq c fun i hi ↦ h' i hi, h' i₀ hi₀⟩
    rw [hset, Fintype.card_piFinset]
    simp [apply_ite, prod_ite, filter_not, card_univ_sdiff]
  have hcard : #{f : ι → Ω | IsConstOn f s} =
      Fintype.card Ω * Fintype.card Ω ^ (Fintype.card ι - #s) := by
    rw [card_eq_sum_card_fiberwise (f := fun f ↦ f i₀) (t := univ) fun _ _ ↦ mem_coe.2 (mem_univ _)]
    simp_rw [filter_filter, hfib, sum_const, card_univ, smul_eq_mul]
  rw [uniformOn_univ_real, ← coe_filter_univ, Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card,
    Fintype.card_fun]
  have hs : #s ≤ Fintype.card ι := card_le_univ s
  have hpos : 1 ≤ #s := card_pos.2 ⟨i₀, hi₀⟩
  have hd : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
  rw [hk, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left]
  push_cast
  rw [inv_pow]
  field_simp
  ring

/-- Under the uniform law on the functions from a finite type `ι` to a finite nonempty type `Ω`
with `d` points, the indicator that a function takes the same value at two distinct points `i` and
`j` is a Bernoulli variable with mean `d⁻¹`. For birthdays `f : ι → Ω`, it is the indicator that
people `i` and `j` share a birthday. -/
theorem hasLaw_indicator_one_setOf_apply_eq_apply [Nonempty Ω] {M : Type*} [Zero M] [One M]
    [MeasurableSpace M] {i j : ι} (hij : i ≠ j) {p : unitInterval}
    (hp : (p : ℝ) = (Fintype.card Ω : ℝ)⁻¹) :
    HasLaw ({f : ι → Ω | f i = f j}.indicator (1 : (ι → Ω) → M)) (bernoulliMeasure 1 0 p)
      (uniformOn Set.univ) := by
  classical
  have := Fintype.ofFinite ι
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (ι → Ω))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hprob : (uniformOn (Set.univ : Set (ι → Ω))).real {f | f i = f j} =
      (Fintype.card Ω : ℝ)⁻¹ := by
    simpa [isConstOn_pair, hij] using uniformOn_univ_real_setOf_isConstOn (Ω := Ω) {i, j}
  convert hasLaw_indicator_one_bernoulliMeasure (M := M)
    (P := uniformOn (Set.univ : Set (ι → Ω))) MeasurableSet.of_discrete.nullMeasurableSet
  exact hp.trans hprob.symm

end TauCeti.Probability
