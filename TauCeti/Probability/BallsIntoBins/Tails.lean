/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BallsIntoBins.Basic
public import TauCeti.Probability.BallsIntoBins.Poissonization
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.MeasureTheory.Measure.Real

/-!
# Finite tails of the largest load

Throw `m` balls independently and uniformly into `n` bins. A bin with at least `k` balls
contains some `k`-subset of the balls. In the opposite direction, if all
loads are below `k`, no bin has load exactly `k`. Poissonization lets us bound the probability
of this last event using independent loads.

The bounds retain the factorial in both tails, which determines the scale of the largest
load when `m = n`. The lower tail argument follows M. Mitzenmacher, *The power of two choices
in randomized load balancing* (1996), Lemmas 2.13–2.14, with the comparison factor from
`TauCeti.Probability.lintegral_load_le_poisson`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

variable {m n : ℕ}

/-- The probability that some bin receives at least `k` balls is bounded by the expected
number of pairs of a bin and a `k`-subset of balls landing in it. -/
theorem uniformOn_real_le_maxLoad_le_choose (hn : 1 ≤ n) (m k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Fin n))).real {ω | k ≤ maxLoad (load 1 ω)} ≤
      n * (m.choose k : ℝ) * (n : ℝ)⁻¹ ^ k := by
  have : NeZero n := ⟨by omega⟩
  let S := (univ : Finset (Fin m)).powersetCard k
  let E (p : Fin n × ↥S) := (p.2.val : Set (Fin m)).pi fun _ ↦ {p.1}
  let μ := uniformOn (Set.univ : Set (Fin m → Fin n))
  have hE (p : Fin n × ↥S) : μ.real (E p) ≤ (n : ℝ)⁻¹ ^ k := by
    have hs := (mem_powersetCard.mp p.2.property).2
    simp only [μ, E, uniformOn_univ_pi (ι := Fin m) (Ω := fun _ ↦ Fin n),
      measureReal_def, Measure.pi_pi_finset, uniformOn_univ]
    simp [hs]
  refine (measureReal_mono (s₂ := ⋃ p, E p) ?_).trans
    ((μ.measureReal_iUnion_fintype_le_card_mul hE).trans ?_)
  · intro ω hω
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty (load (1 : Fin m → ℕ) ω)
    rw [Set.mem_ofPred, maxLoad_def, hi, load_one_apply, Nat.cast_id] at hω
    obtain ⟨s, hs, hk⟩ := le_card_iff_exists_subset_card.mp hω
    refine Set.mem_iUnion.mpr ⟨(i, ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hk⟩⟩), ?_⟩
    exact fun j hj ↦ (mem_filter.mp (hs hj)).2
  · simp [S]

/-- Upper tail of the largest load for `m` independent uniform throws into `n ≥ 1` bins. -/
theorem uniformOn_real_le_maxLoad_le (hn : 1 ≤ n) (m k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Fin n))).real {ω | k ≤ maxLoad (load 1 ω)} ≤
      n * ((m : ℝ) / n) ^ k / k ! := by
  refine (uniformOn_real_le_maxLoad_le_choose hn m k).trans ?_
  calc
    _ ≤ n * ((m : ℝ) ^ k / k !) * (n : ℝ)⁻¹ ^ k := by
      gcongr
      exact Nat.choose_le_pow_div k m
    _ = _ := by
      rw [div_eq_mul_inv (m : ℝ), mul_pow]
      ring

/-- Lower tail of the largest load for `m ≥ 1` independent uniform throws into `n` bins.
For `n = 0` the uniform measure is zero. -/
theorem uniformOn_real_maxLoad_lt_le (hm : 1 ≤ m) (n k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Fin n))).real {ω | maxLoad (load 1 ω) < k} ≤
      exp 1 * √(m : ℝ) * exp (-(n * ((m : ℝ) / n) ^ k * exp (-((m : ℝ) / n)) / k !)) := by
  let s := {x : Fin n → ℕ | maxLoad x < k}
  let ν := poissonMeasure ((m : ℝ≥0) / n)
  have h := lintegral_load_le_poisson hm (s.indicator 1)
  have hs : MeasurableSet s := .of_discrete
  rw [← lintegral_map (f := s.indicator 1) .of_discrete .of_discrete, lintegral_indicator_one hs,
    Measure.map_apply .of_discrete hs, lintegral_indicator_one hs] at h
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsub : s ⊆ Set.univ.pi (fun _ : Fin n ↦ ({k} : Set ℕ)ᶜ) :=
    fun x hx i _ ↦ ((le_maxLoad x i).trans_lt hx).ne
  calc
    _ ≤ (Measure.pi fun _ : Fin n ↦ ν).real (Set.univ.pi fun _ ↦ ({k} : Set ℕ)ᶜ) :=
      measureReal_mono hsub
    _ = (ν.real {k}ᶜ) ^ n := by simp [measureReal_def, Measure.pi_pi]
    _ ≤ exp (-(ν.real {k})) ^ n := by
      apply pow_le_pow_left₀ measureReal_nonneg
      rw [probReal_compl_eq_one_sub (measurableSet_singleton k)]
      exact one_sub_le_exp_neg _
    _ = _ := by
      rw [← Real.exp_natCast_mul, poissonMeasure_real_singleton]
      push_cast
      congr 1
      ring

end TauCeti.Probability
