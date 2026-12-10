/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law

import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Probability.CurieWeiss.MeanFieldEquation
import TauCeti.Probability.CurieWeiss.ThermodynamicLimit

/-!
# Concentration of the magnetisation of the Curie–Weiss model

At zero field the law of the magnetisation `m_N` of the Curie–Weiss model concentrates
exponentially fast near the two points `±m*(β)`, where `m*(β)` is the spontaneous magnetisation.
For `β ≤ 1` these two points are both `0`.

The upper bound comes from the binomial decomposition of the law: the configurations with
magnetisation in a set `J` have total Boltzmann weight at most `(N + 1) exp (N (ψ - s))` when the
rate function is at least `s` on `J ∩ [-1, 1]`, while the partition function is eventually at
least `exp (N (ψ - δ))` for every `δ > 0`. Unlike the limit of
`TauCeti.CurieWeiss.tendsto_log_measureReal_magnetization_mem_div`, this bound needs no condition
on the interior of `J`. Outside an open set that contains every zero of the rate function in
`[-1, 1]`, the continuous rate function has a positive minimum on the compact set `[-1, 1]`. At
zero field its only zeros there are `±m*(β)`
(`TauCeti.CurieWeiss.rateFunction_zero_middle_eq_zero_iff`).

## Main statements

* `TauCeti.CurieWeiss.eventually_measureReal_magnetization_mem_le_exp`: if the rate function
  `I_{β,h}` is at least `s` on `J ∩ [-1, 1]` and `r < s`, then `P(m_N ∈ J) ≤ exp (-r N)` for all
  large `N`, for every set `J`.
* `TauCeti.CurieWeiss.exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem`: for
  every open set `U` that contains each zero of `I_{β,h}` in `[-1, 1]` there is `c > 0` with
  `P(m_N ∈ U) ≥ 1 - exp (-c N)` for all large `N`. At zero field these zeros are `±m*(β)`.
* `TauCeti.CurieWeiss.exists_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt`:
  for every real `β` and `ε > 0` there is `b > 0` with
  `P(| |m_N| - m*(β) | < ε) ≥ 1 - 2 exp (-b N)` for all large `N`.
* `TauCeti.CurieWeiss.exists_one_sub_two_mul_exp_le_measureReal_abs_magnetization_lt`: for
  `β ≤ 1` and `ε > 0` there is `c > 0` with `P(|m_N| < ε) ≥ 1 - 2 exp (-c N)` for all large `N`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Theorem 2.2, items 1 and 2, p. 59, with the
  proofs on pp. 63-64.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace TauCeti.CurieWeiss

/-- **Exponential upper bound for the law of the magnetisation**: if the rate function
`I_{β,h}` is at least `s` on `J ∩ [-1, 1]` and `r < s`, then for all large `N` the magnetisation
lies in `J` with probability at most `exp (-r N)`. The set `J` is arbitrary. -/
theorem eventually_measureReal_magnetization_mem_le_exp {β h r s : ℝ} {J : Set ℝ} (hrs : r < s)
    (hJ : ∀ m ∈ J ∩ Icc (-1) 1, s ≤ rateFunction β h m) :
    ∀ᶠ N : ℕ in atTop, (curieWeiss N β h).real {x | magnetization x ∈ J} ≤ exp (-(r * N)) := by
  classical
  set δ := (s - r) / 2 with hδ
  have hδ₀ : 0 < δ := by linarith
  have hc : ∀ m ∈ J ∩ Icc (-1) 1, h * m - freeEnergy β m ≤ pressure β h - s := fun m hm ↦ by
    linarith [hJ m hm, rateFunction_def β h m]
  have hZ := eventually_exp_mul_lt_of_tendsto_log_div
    (Eventually.of_forall fun N ↦ partitionFunction_pos N β h)
    ((eventually_gt_atTop 0).mono fun _ ↦ Nat.cast_pos.2) (tendsto_log_partitionFunction_div β h)
    (sub_lt_self (pressure β h) hδ₀)
  filter_upwards [hZ,
    tendsto_natCast_atTop_atTop.eventually (eventually_mul_add_lt_exp_mul hδ₀ 1 1)]
    with N hZN hNδ
  have hW := sum_exp_neg_energy_magnetization_mem_le (N := N) β h hc
  rw [measureReal_magnetization_mem, ← sum_exp_neg_energy_magnetization_mem (N := N) β h J]
  calc (∑ x with magnetization x ∈ J, exp (-energy N β h x)) / partitionFunction N β h
      ≤ exp (δ * N) * exp (N * (pressure β h - s)) / exp ((pressure β h - δ) * N) := by
        gcongr ?_ / ?_
        exact hW.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
    _ = exp (-(r * N)) := by
        rw [← exp_add, ← exp_sub, hδ]
        congr 1
        ring

/-- **Exponential concentration of the magnetisation**: for every open set `U` that contains
every zero of the rate function `I_{β,h}` in `[-1, 1]` there is `c > 0` such that for all large
`N` the magnetisation lies in `U` with probability at least `1 - exp (-c N)`. -/
theorem exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem {β h : ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hzero : ∀ m ∈ Icc (-1) 1, rateFunction β h m = 0 → m ∈ U) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      1 - exp (-(c * N)) ≤ (curieWeiss N β h).real {x | magnetization x ∈ U} := by
  -- the rate function is continuous and positive on the compact set `Uᶜ ∩ [-1, 1]`
  obtain ⟨s, hs, hsU⟩ := (isCompact_Icc.inter_left hU.isClosed_compl).exists_forall_le'
    (continuous_rateFunction β h).continuousOn fun m hm ↦
      (rateFunction_nonneg β h hm.2).lt_of_ne' fun h₀ ↦ hm.1 (hzero m hm.2 h₀)
  refine ⟨s / 2, half_pos hs, ?_⟩
  filter_upwards [eventually_measureReal_magnetization_mem_le_exp (half_lt_self hs) hsU] with N hN
  have hcompl := probReal_compl_eq_one_sub (μ := curieWeiss N β h)
    (s := {x | magnetization x ∈ U}) .of_discrete
  rw [compl_ofPred] at hcompl
  simp only [mem_compl_iff] at hN
  linarith

/-- **Concentration of the magnetisation at `±m*(β)`**: at zero field, for every real `β` and
every `ε > 0` there is `b > 0` such that for all large `N` the absolute magnetisation is within
`ε` of the spontaneous magnetisation `m*(β)` with probability at least `1 - 2 exp (-b N)`. -/
theorem exists_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt (β : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b > 0, ∀ᶠ N : ℕ in atTop,
      1 - 2 * exp (-(b * N)) ≤
        (curieWeiss N β 0).real {x | |(|magnetization x| - spontaneousMagnetization β)| < ε} := by
  have hm := spontaneousMagnetization_nonneg β
  obtain ⟨b, hb, hev⟩ := exists_pos_eventually_one_sub_exp_le_measureReal_magnetization_mem
    (β := β) (U := {m | |(|m| - spontaneousMagnetization β)| < ε}) (isOpen_lt (by fun_prop)
      continuous_const) fun m hm₁ h₀ ↦ by
    rcases (rateFunction_zero_middle_eq_zero_iff hm₁).1 h₀ with rfl | rfl
    · simp [abs_of_nonneg hm, hε]
    · simp [abs_of_nonneg hm, hε]
  refine ⟨b, hb, hev.mono fun N hN ↦ ?_⟩
  simp only [mem_ofPred_eq] at hN
  linarith [exp_pos (-(b * N))]

/-- **Concentration of the magnetisation at `0` for `β ≤ 1`**: at zero field, for every
`ε > 0` there is `c > 0` such that for all large `N` the magnetisation lies in `(-ε, ε)` with
probability at least `1 - 2 exp (-c N)`. The critical point `β = 1` is included. -/
theorem exists_one_sub_two_mul_exp_le_measureReal_abs_magnetization_lt {β : ℝ} (hβ : β ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop,
      1 - 2 * exp (-(c * N)) ≤ (curieWeiss N β 0).real {x | |magnetization x| < ε} := by
  simpa only [spontaneousMagnetization_eq_zero_of_le_one hβ, sub_zero, abs_abs] using
    exists_one_sub_two_mul_exp_le_measureReal_abs_abs_magnetization_sub_lt β hε

end TauCeti.CurieWeiss
