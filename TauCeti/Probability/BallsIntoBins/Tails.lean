/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BallsIntoBins.Basic
public import TauCeti.Probability.BallsIntoBins.Poissonization
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.MeasureTheory.Constructions.Pi.MissedSet
import TauCeti.Probability.Independence.Basic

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
  let μ := uniformOn (Set.univ : Set (Fin m → Fin n))
  have hc (i : Fin n) (S : Finset (Fin m)) (hs : S.card = k) :
      μ (Set.univ ∩ ⋂ j ∈ S, {ω | ω j = i}) ≤ (n : ℝ≥0∞)⁻¹ ^ k := by
    rw [Set.univ_inter]
    have hpi : (⋂ j ∈ S, {ω : Fin m → Fin n | ω j = i}) =
        (S : Set (Fin m)).pi fun _ ↦ {i} := by
      ext ω
      simp [Set.mem_pi]
    simp only [μ, hpi, uniformOn_univ_pi (ι := Fin m) (Ω := fun _ ↦ Fin n), Measure.pi_pi_finset]
    simp [uniformOn_univ, hs]
  have h := measure_inter_exists_le_card_filter_mem_le (μ := μ) (κ := fun _ : Fin n ↦ Fin m)
    Set.univ (fun i j ↦ {ω | ω j = i}) k hc
  simp only [Set.univ_inter, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at h
  simpa [μ, measureReal_def, load_one_apply, mul_assoc] using
    ENNReal.toReal_mono (by finiteness) h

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
  refine (measureReal_load_preimage_le_poisson hm s).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsub : s ⊆ Set.univ.pi (fun _ : Fin n ↦ ({k} : Set ℕ)ᶜ) :=
    fun x hx i _ ↦ ((le_maxLoad x i).trans_lt hx).ne
  have h := measure_pi_univ_pi_compl_le_exp_neg (ι := Fin n) (m := ν.real {k})
    (μ := ν) (measurableSet_singleton k).nullMeasurableSet ENNReal.ofReal_toReal_le
  calc
    _ ≤ exp (-(n * ν.real {k})) := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (exp_pos _).le, Fintype.card_fin] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans h)
    _ = _ := by
      rw [poissonMeasure_real_singleton]
      push_cast
      congr 1
      ring

end TauCeti.Probability
