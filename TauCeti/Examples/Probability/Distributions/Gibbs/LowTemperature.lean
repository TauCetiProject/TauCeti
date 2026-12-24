/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.LowTemperature
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Gibbs laws at low temperature on two and three states

Worked examples for the Gibbs laws `π_β = TauCeti.gibbs U β` as the inverse temperature `β`
varies, on two and three states. They show what the general theorems of
`TauCeti.Probability.Distributions.Gibbs.LowTemperature` look like, and why their hypotheses are
needed.

* **Two states.** For the energy `(0, Δ)` on `Bool` (with `true` of energy `0`), the minimiser has
  mass `1 / (1 + exp (-β Δ))`, which increases strictly in `β` when `Δ > 0`, and the total
  variation distance between two Gibbs laws is twice the difference of these masses. Along any
  nondecreasing sequence of inverse temperatures the series of consecutive distances therefore
  telescopes, and its sum is at most `2 (1 - π_(β 0){true})`. At `Δ = 1` and `β = 1` the two
  masses are about `0.731` and `0.269`. (With the sign convention `exp (-β U)`, the masses
  concentrate on the maximisers as `β → -∞`: `TauCeti.tendsto_tvDist_gibbs_uniformOn_atBot`.)
* **Ties.** For the energy `(0, 0, 1)`, the half-distance from `π_β` to the uniform law on the two
  minimisers is `exp (-β) / (2 + exp (-β))`, which is `1/5` at `β = log 2`; the point mass at one
  minimiser is not the limit, its distance to `π_β` tending to `1`.
* **A mass need not be monotone from `β = 0`.** For the energy `(0, 1, 5)`, the mass of the middle
  state is `1/3` at `β = 0` and has derivative `1/3` there, since its energy `1` lies below the
  mean energy `2` of the uniform law; it is about `0.377` at `β = 3/10` and about `0.268` at
  `β = 1`. So it is neither monotone nor antitone on `[0, ∞)`, although it is antitone on a
  half-line `[b, ∞)` (`TauCeti.exists_gibbs_real_singleton_antitoneOn`).
* **Monotonicity of the inverse temperatures is needed for summable variation.** For the energy
  `(0, 1)` and inverse temperatures alternating between `0` and `1`, every distance between
  consecutive Gibbs laws is `2 (1/2 - 1 / (1 + e)) ≈ 0.462`, and the series diverges.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Section 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology

namespace TauCeti.Examples.GibbsLowTemperature

/-! ### Two states -/

/-- The energy `(0, Δ)` on two states: `true` has energy `0` and `false` has energy `Δ`. -/
noncomputable abbrev twoStateEnergy (Δ : ℝ) : Bool → ℝ := fun b ↦ bif b then 0 else Δ

/-- The mass of the state of energy `0` under the two-state Gibbs law. -/
theorem gibbs_twoStateEnergy_real_true (Δ β : ℝ) :
    (gibbs (twoStateEnergy Δ) β).real {true} = 1 / (1 + exp (-(β * Δ))) := by
  simp [gibbs_real_singleton]

/-- The mass of the state of energy `Δ` under the two-state Gibbs law. -/
theorem gibbs_twoStateEnergy_real_false (Δ β : ℝ) :
    (gibbs (twoStateEnergy Δ) β).real {false} = exp (-(β * Δ)) / (1 + exp (-(β * Δ))) := by
  simp [gibbs_real_singleton]

/-- For `Δ > 0`, the mass of the minimiser of the two-state energy is strictly increasing in the
inverse temperature. -/
theorem strictMono_gibbs_twoStateEnergy_real_true {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMono fun β ↦ (gibbs (twoStateEnergy Δ) β).real {true} := by
  intro β β' h
  simp only [gibbs_twoStateEnergy_real_true]
  gcongr

/-- The total variation distance between two two-state Gibbs laws is twice the difference of the
masses of the minimiser. -/
theorem tvDist_gibbs_twoStateEnergy (Δ β β' : ℝ) :
    tvDist (gibbs (twoStateEnergy Δ) β) (gibbs (twoStateEnergy Δ) β') =
      2 * |(gibbs (twoStateEnergy Δ) β).real {true} -
        (gibbs (twoStateEnergy Δ) β').real {true}| :=
  tvDist_eq_two_mul_abs_measureReal_true (by rw [measure_univ, measure_univ])

/-- **The variation of the two-state Gibbs laws telescopes.** For `Δ ≥ 0` and every nondecreasing
sequence `β k` of inverse temperatures, the series of the distances between consecutive Gibbs laws
has sum at most `2 (1 - π_(β 0){true})`. -/
theorem tsum_tvDist_gibbs_twoStateEnergy_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {β : ℕ → ℝ} (hβ : Monotone β) :
    ∑' k, tvDist (gibbs (twoStateEnergy Δ) (β k)) (gibbs (twoStateEnergy Δ) (β (k + 1))) ≤
      2 * (1 - (gibbs (twoStateEnergy Δ) (β 0)).real {true}) := by
  set f : ℝ → ℝ := fun t ↦ (gibbs (twoStateEnergy Δ) t).real {true}
  have hf : Monotone f := gibbs_real_singleton_monotone fun y ↦ by cases y <;> simp [hΔ]
  have hterm (k : ℕ) : tvDist (gibbs (twoStateEnergy Δ) (β k))
      (gibbs (twoStateEnergy Δ) (β (k + 1))) = 2 * (f (β (k + 1)) - f (β k)) := by
    rw [tvDist_gibbs_twoStateEnergy, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (hf (hβ k.le_succ)))]
  refine Real.tsum_le_of_sum_range_le (fun k ↦ tvDist_nonneg) fun n ↦ ?_
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_range_sub fun k ↦ f (β k)]
  gcongr
  exact measureReal_le_one

/-- The two-state masses at `Δ = 1` and `β = 1`: the minimiser has mass about `0.731` and the
other state about `0.269`. -/
theorem gibbs_twoStateEnergy_one_real_bounds :
    0.731 < (gibbs (twoStateEnergy 1) 1).real {true} ∧
      (gibbs (twoStateEnergy 1) 1).real {true} < 0.732 ∧
      0.268 < (gibbs (twoStateEnergy 1) 1).real {false} ∧
      (gibbs (twoStateEnergy 1) 1).real {false} < 0.269 := by
  rw [gibbs_twoStateEnergy_real_true, gibbs_twoStateEnergy_real_false, one_mul]
  have h₁ := exp_neg_one_gt_d9
  have h₂ := exp_neg_one_lt_d9
  have hpos : 0 < 1 + exp (-1) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-! ### Ties between minimisers -/

/-- The energy `(0, 0, 1)` on three states, with two global minimisers. -/
noncomputable abbrev tiedEnergy : Fin 3 → ℝ := ![0, 0, 1]

/-- The energy `(0, 0, 1)` has the two global minimisers `0` and `1`. -/
theorem setOf_forall_tiedEnergy_le :
    {x | ∀ y, tiedEnergy x ≤ tiedEnergy y} = ((({0, 1} : Finset (Fin 3))) : Set (Fin 3)) := by
  ext x
  fin_cases x <;> simp [Fin.forall_fin_succ]

/-- The masses of the Gibbs law of the energy `(0, 0, 1)`. -/
theorem gibbs_tiedEnergy_real_singleton (β : ℝ) :
    (gibbs tiedEnergy β).real {0} = 1 / (2 + exp (-β)) ∧
      (gibbs tiedEnergy β).real {1} = 1 / (2 + exp (-β)) ∧
      (gibbs tiedEnergy β).real {2} = exp (-β) / (2 + exp (-β)) := by
  simp only [gibbs_real_singleton, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The distance to the uniform law on the minimisers, with ties.** For the energy `(0, 0, 1)`,
the half-distance between `π_β` and the uniform law on the two minimisers is
`exp (-β) / (2 + exp (-β))`. -/
theorem tvDist_gibbs_tiedEnergy_uniformOn (β : ℝ) :
    tvDist (gibbs tiedEnergy β) (uniformOn {x | ∀ y, tiedEnergy x ≤ tiedEnergy y}) / 2 =
      exp (-β) / (2 + exp (-β)) := by
  obtain ⟨h₀, h₁, h₂⟩ := gibbs_tiedEnergy_real_singleton β
  have hu (x : Fin 3) : (uniformOn {x | ∀ y, tiedEnergy x ≤ tiedEnergy y}).real {x} =
      if x ∈ ({0, 1} : Finset (Fin 3)) then 1 / 2 else 0 := by
    rw [setOf_forall_tiedEnergy_le, measureReal_def, Finset.uniformOn_coe_finset_apply_singleton]
    split_ifs <;> simp
  have hpos : 0 < 2 + exp (-β) := by positivity
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fin.sum_univ_three, hu, hu, hu, h₀, h₁, h₂]
  have ha : |1 / (2 + exp (-β)) - 1 / 2| = exp (-β) / (2 * (2 + exp (-β))) := by
    rw [show 1 / (2 + exp (-β)) - 1 / 2 = -(exp (-β) / (2 * (2 + exp (-β)))) by
      field_simp; ring, abs_neg, abs_of_pos (by positivity)]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_false, or_true,
    ↓reduceIte, sub_zero, ha, abs_of_pos (div_pos (exp_pos (-β)) hpos)]
  field_simp
  ring

/-- At `β = log 2`, the half-distance between the Gibbs law of the energy `(0, 0, 1)` and the
uniform law on its two minimisers is `1/5`. -/
theorem tvDist_gibbs_tiedEnergy_uniformOn_log_two :
    tvDist (gibbs tiedEnergy (log 2)) (uniformOn {x | ∀ y, tiedEnergy x ≤ tiedEnergy y}) / 2 =
      1 / 5 := by
  rw [tvDist_gibbs_tiedEnergy_uniformOn, exp_neg, exp_log two_pos]
  norm_num

/-- **The point mass at one minimiser is not the limit.** For the energy `(0, 0, 1)`, the
distance between `π_β` and the point mass at the minimiser `0` tends to `1`, not to `0`, as
`β → ∞`. -/
theorem tendsto_tvDist_gibbs_tiedEnergy_dirac_zero :
    Tendsto (fun β ↦ tvDist (gibbs tiedEnergy β) (Measure.dirac 0)) atTop (𝓝 1) := by
  have h (β : ℝ) : tvDist (gibbs tiedEnergy β) (Measure.dirac 0) =
      1 + exp (-β) / (2 + exp (-β)) := by
    obtain ⟨h₀, h₁, h₂⟩ := gibbs_tiedEnergy_real_singleton β
    have hpos : 0 < 2 + exp (-β) := by positivity
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fin.sum_univ_three, h₀, h₁, h₂]
    simp only [Measure.dirac_real_apply, Set.indicator_apply, Set.mem_singleton_iff,
      Fin.reduceEq, ↓reduceIte, Pi.one_apply, sub_zero]
    rw [abs_of_nonpos, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    · field_simp
      ring
    · rw [sub_nonpos, div_le_one hpos]
      linarith [exp_pos (-β)]
  simp_rw [h]
  have hexp : Tendsto (fun β : ℝ ↦ exp (-β)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  simpa using tendsto_const_nhds.add (hexp.div (tendsto_const_nhds.add hexp) (by norm_num))

/-! ### A mass that is not monotone from `β = 0` -/

/-- The energy `(0, 1, 5)` on three states. -/
noncomputable abbrev steepEnergy : Fin 3 → ℝ := ![0, 1, 5]

/-- The mass of the middle state under the Gibbs law of the energy `(0, 1, 5)`. -/
theorem gibbs_steepEnergy_real_one (β : ℝ) :
    (gibbs steepEnergy β).real {1} = exp (-β) / (1 + exp (-β) + exp (-β) ^ 5) := by
  simp only [gibbs_real_singleton, Fin.sum_univ_three]
  simp [← exp_natCast_mul, mul_comm]

/-- At infinite temperature the middle state of the energy `(0, 1, 5)` has mass `1/3`. -/
theorem gibbs_steepEnergy_zero_real_one : (gibbs steepEnergy 0).real {1} = 1 / 3 := by
  rw [gibbs_steepEnergy_real_one]
  norm_num

/-- **The middle mass increases at first.** At `β = 0` the mass of the middle state of the energy
`(0, 1, 5)` has derivative `1/3`, since its energy `1` lies below the mean energy `2` of the
uniform law. -/
theorem hasDerivAt_gibbs_steepEnergy_real_one_zero :
    HasDerivAt (fun β ↦ (gibbs steepEnergy β).real {1}) (1 / 3) 0 := by
  convert hasDerivAt_gibbs_real_singleton steepEnergy 0 1 using 1
  simp only [gibbs_real_singleton, Fin.sum_univ_three]
  norm_num

/-- Bounds for `exp (-3/10)`, from the second-order Taylor bounds of `exp (3/10)`. -/
private theorem exp_neg_three_tenths_bounds :
    0.7401 < exp (-(3 / 10)) ∧ exp (-(3 / 10)) < 0.7435 := by
  have hlo : 1.345 ≤ exp (3 / 10) := by
    have := quadratic_le_exp_of_nonneg (x := 3 / 10) (by norm_num)
    norm_num at this ⊢
    linarith
  have hhi : exp (3 / 10) ≤ 1.351 := by
    have := exp_bound' (x := 3 / 10) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  rw [exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) (exp_pos _)]
    exact hhi.trans_lt (by norm_num)
  · rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) hlo

/-- At `β = 3/10` the mass of the middle state of the energy `(0, 1, 5)` lies between `0.37` and
`0.38` (it is about `0.377`). -/
theorem gibbs_steepEnergy_three_tenths_real_one_bounds :
    0.37 < (gibbs steepEnergy (3 / 10)).real {1} ∧
      (gibbs steepEnergy (3 / 10)).real {1} < 0.38 := by
  rw [gibbs_steepEnergy_real_one]
  obtain ⟨h₁, h₂⟩ := exp_neg_three_tenths_bounds
  set e := exp (-(3 / 10))
  have h₅lo : 0.7401 ^ 5 < e ^ 5 := by gcongr
  have h₅hi : e ^ 5 < 0.7435 ^ 5 := by gcongr
  have hpos : 0 < 1 + e + e ^ 5 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num at h₅lo h₅hi ⊢; linarith
  · rw [div_lt_iff₀ hpos]; norm_num at h₅lo h₅hi ⊢; linarith

/-- At `β = 1` the mass of the middle state of the energy `(0, 1, 5)` lies between `0.267` and
`0.268`. -/
theorem gibbs_steepEnergy_one_real_one_bounds :
    0.267 < (gibbs steepEnergy 1).real {1} ∧ (gibbs steepEnergy 1).real {1} < 0.268 := by
  rw [gibbs_steepEnergy_real_one]
  have h₁ := exp_neg_one_gt_d9
  have h₂ := exp_neg_one_lt_d9
  set e := exp (-1)
  have h₅lo : 0.3678 ^ 5 < e ^ 5 := by gcongr; linarith
  have h₅hi : e ^ 5 < 0.368 ^ 5 := by gcongr; linarith
  have hpos : 0 < 1 + e + e ^ 5 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; norm_num at h₁ h₂ h₅lo h₅hi ⊢; linarith
  · rw [div_lt_iff₀ hpos]; norm_num at h₁ h₂ h₅lo h₅hi ⊢; linarith

/-- **A point mass need not be monotone from `β = 0`.** The mass of the middle state of the energy
`(0, 1, 5)` is neither monotone nor antitone on `[0, ∞)`: it rises from `1/3` at `β = 0` above
`0.37` at `β = 3/10`, and falls below `0.268` at `β = 1`. -/
theorem not_monotoneOn_and_not_antitoneOn_gibbs_steepEnergy_real_one :
    ¬MonotoneOn (fun β ↦ (gibbs steepEnergy β).real {1}) (Ici 0) ∧
      ¬AntitoneOn (fun β ↦ (gibbs steepEnergy β).real {1}) (Ici 0) := by
  obtain ⟨h₁, -⟩ := gibbs_steepEnergy_three_tenths_real_one_bounds
  obtain ⟨-, h₂⟩ := gibbs_steepEnergy_one_real_one_bounds
  have h₀ := gibbs_steepEnergy_zero_real_one
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h (a := 3 / 10) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this h₁ h₂
    linarith
  · have := h (a := 0) (b := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this h₀ h₁
    linarith

/-! ### Alternating inverse temperatures -/

/-- The distance between the Gibbs laws of the energy `(0, 1)` at `β = 0` and `β = 1` is
`2 (1/2 - 1 / (1 + e))`. -/
theorem tvDist_gibbs_twoStateEnergy_one_zero_one :
    tvDist (gibbs (twoStateEnergy 1) 0) (gibbs (twoStateEnergy 1) 1) =
      2 * (1 / 2 - 1 / (1 + exp 1)) := by
  rw [tvDist_gibbs_twoStateEnergy, gibbs_twoStateEnergy_real_true,
    gibbs_twoStateEnergy_real_true]
  have he : 1 < exp 1 := one_lt_exp_iff.2 one_pos
  have hpos : 0 < 1 + exp 1 := by positivity
  have hval : 1 / (1 + exp (-(0 * 1))) - 1 / (1 + exp (-(1 * 1))) =
      -(1 / 2 - 1 / (1 + exp 1)) := by
    rw [zero_mul, neg_zero, exp_zero, one_mul, exp_neg]
    field_simp
    ring
  rw [hval, abs_neg, abs_of_pos]
  rw [sub_pos, div_lt_div_iff_of_pos_left one_pos hpos two_pos]
  linarith

/-- The distance between the Gibbs laws of the energy `(0, 1)` at `β = 0` and `β = 1` is about
`0.462`. -/
theorem tvDist_gibbs_twoStateEnergy_one_zero_one_bounds :
    0.462 < tvDist (gibbs (twoStateEnergy 1) 0) (gibbs (twoStateEnergy 1) 1) ∧
      tvDist (gibbs (twoStateEnergy 1) 0) (gibbs (twoStateEnergy 1) 1) < 0.463 := by
  rw [tvDist_gibbs_twoStateEnergy_one_zero_one]
  have h₁ := exp_one_gt_d9
  have h₂ := exp_one_lt_d9
  have hpos : 0 < 1 + exp 1 := by positivity
  have hlo : 1 / (1 + exp 1) < 0.269 := by rw [div_lt_iff₀ hpos]; linarith
  have hhi : 0.2685 < 1 / (1 + exp 1) := by rw [lt_div_iff₀ hpos]; linarith
  constructor <;> linarith

/-- **Monotonicity of the inverse temperatures is needed for summable variation.** For the energy
`(0, 1)` and inverse temperatures alternating between `0` and `1`, every distance between
consecutive Gibbs laws is the same positive number, so the series of these distances diverges. -/
theorem not_summable_tvDist_gibbs_twoStateEnergy_alternating :
    ¬Summable fun k : ℕ ↦ tvDist (gibbs (twoStateEnergy 1) (if Even k then 0 else 1))
      (gibbs (twoStateEnergy 1) (if Even (k + 1) then 0 else 1)) := by
  set c := tvDist (gibbs (twoStateEnergy 1) 0) (gibbs (twoStateEnergy 1) 1)
  have hc : 0 < c := by
    linarith [tvDist_gibbs_twoStateEnergy_one_zero_one_bounds.1]
  have hterm (k : ℕ) : tvDist (gibbs (twoStateEnergy 1) (if Even k then 0 else 1))
      (gibbs (twoStateEnergy 1) (if Even (k + 1) then 0 else 1)) = c := by
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, c, Nat.even_add_one]
    · simp [Nat.not_even_iff_odd.2 hk, Nat.even_add_one.2 (Nat.not_even_iff_odd.2 hk), c,
        tvDist_comm]
  simp_rw [hterm]
  intro h
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

end TauCeti.Examples.GibbsLowTemperature
