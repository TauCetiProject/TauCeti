/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OptimalStopping.ProphetInequality
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# The prophet inequality on small examples

The prophet inequality `ProbabilityTheory.iIndepFun.prophet_inequality` compares the expected
maximum `m` of independent rewards with the expected reward of the rule that stops at the first
reward above `m / 2`, or at the last reward if there is none.

* *The sharp family.* For the rewards `TauCeti.prophetSharpReward p` the best stopping rule earns
  `1`, and the rule with threshold `m / 2` is a best one, as it stops at once. The expected maximum
  is `2 - p`, which is `3 / 2`, `19 / 10` and `199 / 100` when the second reward is `2`, `10` and
  `100` with the reciprocal probability. So `2` is the least upper bound of the ratios in this
  family, and no member attains it.
* *The sign of the last reward.* If every reward is `-1` the inequality fails, for any number of
  rewards. An earlier reward may be negative: when the first reward is `-1` or `3` with equal
  probability and the second is `1`, the rule earns the whole expected maximum `2`.
* *The threshold.* If the first reward is `2` and the second is `3` with probability `1 / 3` and `0`
  otherwise, then `m = 7 / 3`. The threshold `m` itself passes over the first reward and earns `1`,
  less than `m / 2`, while the threshold `m / 2` earns `2`.

## References

* T. S. Ferguson, *Optimal Stopping and Applications*, Chapter 3, §3.4, pp. 3.9–3.11, for the sharp
  family and for the remark that only the last reward needs to be nonnegative.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Examples

/-- With two rewards, the rule with threshold `t` takes the first reward if it exceeds `t`, and the
second one otherwise. -/
private lemma stoppedValue_hittingBtwn_Ioi_zero_one {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    stoppedValue X
        (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi t) 0 1) : WithTop ℕ)) ω =
      if t < X 0 ω then X 0 ω else X 1 ω := by
  split_ifs with h
  · exact stoppedValue_of_eq_natCast <| congrArg _ <|
      (hittingBtwn_eq_iff_of_mem le_rfl zero_le_one h).2 fun j _ hj ↦ absurd hj j.not_lt_zero
  · refine stoppedValue_of_eq_natCast <| congrArg _ ?_
    rw [← hittingBtwn_succ_of_notMem h, Function.hittingBtwn_of_le le_rfl]

section SharpFamily

-- The best stopping rule for the sharp family earns `1`. This includes the degenerate member
-- `p = 0`, whose second reward is `0`.
example (p : I) :
    IsGreatest {x | ∃ τ : Bool → WithTop ℕ,
      IsStoppingTime (Filtration.natural (prophetSharpReward p) fun _ ↦ .of_discrete) τ ∧
        (∀ ω, τ ω ≤ 1) ∧
        ∫ ω, stoppedValue (prophetSharpReward p) τ ω ∂bernoulliMeasure true false p = x} 1 := by
  refine ⟨⟨fun _ ↦ 0, isStoppingTime_const _ 0, by simp, ?_⟩, ?_⟩
  · simp [funext fun ω ↦ stoppedValue_of_eq (u := prophetSharpReward p) (τ := fun _ ↦ 0) (i := 0)
      (ω := ω) rfl]
  · rintro _ ⟨τ, hτ, hτ1, rfl⟩
    obtain rfl | hp := eq_or_ne p 0
    · have hle (i : ℕ) : prophetSharpReward 0 i false ≤ 1 := by
        match i with
        | 0 | 1 | i + 2 => simp
      simpa [integral_bernoulliMeasure, stoppedValue] using hle _
    · exact (integral_stoppedValue_prophetSharpReward hp hτ hτ1).le

-- The rule of the prophet inequality stops the sharp family at once, and earns `1`.
example (p : I) :
    let μ := bernoulliMeasure true false p
    let X := prophetSharpReward p
    let m := ∫ ω, max (X 0 ω) (X 1 ω) ∂μ
    (∀ ω, Function.hittingBtwn (X · ω) (Set.Ioi (m / 2)) 0 1 = 0) ∧
      ∫ ω, stoppedValue X
        (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi (m / 2)) 0 1) : WithTop ℕ)) ω ∂μ = 1 := by
  intro μ X m
  have hm : m / 2 < 1 := by
    obtain rfl | hp := eq_or_ne p 0
    · norm_num [m, X, μ, integral_bernoulliMeasure]
    · have hp0 : (0 : ℝ) < p := unitInterval.pos_iff_ne_zero.2 hp
      simp only [m, X, μ, integral_max_prophetSharpReward hp]
      linarith
  refine ⟨fun ω ↦ (hittingBtwn_eq_iff_of_mem le_rfl zero_le_one (by simpa [X] using hm)).2
    fun j _ hj ↦ absurd hj j.not_lt_zero, ?_⟩
  simp only [stoppedValue_hittingBtwn_Ioi_zero_one, X, prophetSharpReward_zero, Pi.one_apply, hm,
    ↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- The expected maximum in the sharp family when the second reward is `2`, `10` or `100`. -/
public theorem integral_max_prophetSharpReward_table :
    let m : I → ℝ := fun p ↦
      ∫ ω, max (prophetSharpReward p 0 ω) (prophetSharpReward p 1 ω) ∂bernoulliMeasure true false p
    m ⟨1 / 2, by norm_num, by norm_num⟩ = 3 / 2 ∧
      m ⟨1 / 10, by norm_num, by norm_num⟩ = 19 / 10 ∧
      m ⟨1 / 100, by norm_num, by norm_num⟩ = 199 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · refine (integral_max_prophetSharpReward (Subtype.coe_ne_coe.1 (by norm_num))).trans ?_
      norm_num

-- As every rule earns `1`, the expected maximum is the ratio in the prophet inequality. Over the
-- sharp family its least upper bound is `2`, and no member attains it.
example :
    let m : I → ℝ := fun p ↦
      ∫ ω, max (prophetSharpReward p 0 ω) (prophetSharpReward p 1 ω) ∂bernoulliMeasure true false p
    IsLUB (m '' {0}ᶜ) 2 ∧ 2 ∉ m '' {0}ᶜ := by
  intro m
  have hm {p : I} (hp : p ≠ 0) : m p = 2 - p := integral_max_prophetSharpReward hp
  refine ⟨⟨?_, fun b hb ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    linarith [hm hp, unitInterval.nonneg p]
  · let q : I := ⟨min 1 ε, (lt_min one_pos hε).le, min_le_left _ _⟩
    have hq : q ≠ 0 := unitInterval.pos_iff_ne_zero.1 (lt_min one_pos hε)
    have hqε : (q : ℝ) ≤ ε := min_le_right _ _
    linarith [hm hq, hb ⟨q, hq, rfl⟩]
  · rintro ⟨p, hp, h⟩
    have hp0 : (0 : ℝ) < p := unitInterval.pos_iff_ne_zero.2 hp
    linarith [hm hp]

end SharpFamily

-- The last reward must be nonnegative: if all rewards are `-1`, every rule earns `-1`, which is
-- less than half the expected maximum `-1`.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ) :
    let X : ℕ → Ω → ℝ := fun _ _ ↦ -1
    let m := ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X ω ∂μ
    iIndepFun (fun i : Fin (n + 1) ↦ X i) μ ∧ (∀ i, Integrable (X i) μ) ∧
      ¬ m ≤ 2 * ∫ ω, stoppedValue X
        (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi (m / 2)) 0 n) : WithTop ℕ)) ω ∂μ := by
  intro X m
  have hm : m = -1 := by simp [m, X]
  refine ⟨Probability.iIndepFun_of_ae_eq_const_outside_subsingleton Set.subsingleton_empty
    fun _ _ ↦ ⟨-1, ae_of_all _ fun _ ↦ rfl⟩, fun _ ↦ integrable_const _, ?_⟩
  simp only [hm, X, stoppedValue, integral_const, probReal_univ, smul_eq_mul]
  norm_num

section TwoRewards

-- Only the last reward needs to be nonnegative: the first reward here is `3` or `-1` on a fair
-- coin. The expected maximum is `2`, and the rule with threshold `1` earns all of it.
example :
    let μ : Measure Bool := bernoulliMeasure true false half
    let X : ℕ → Bool → ℝ := fun i ω ↦ if i = 0 then if ω then 3 else -1 else 1
    let m := ∫ ω, max (X 0 ω) (X 1 ω) ∂μ
    iIndepFun (fun i : Fin 2 ↦ X i) μ ∧ m = 2 ∧ ∫ ω, stoppedValue X
      (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi (m / 2)) 0 1) : WithTop ℕ)) ω ∂μ = 2 := by
  intro μ X m
  have hm : m = 2 := by
    simp only [m, μ, integral_bernoulliMeasure, coe_half]
    norm_num [X]
  refine ⟨Probability.iIndepFun_of_ae_eq_const_outside_subsingleton (s := {0})
    Set.subsingleton_singleton fun i hi ↦ ⟨1, ae_of_all _ fun ω ↦ ?_⟩, hm, ?_⟩
  · fin_cases i <;> simp_all [X]
  simp_rw [stoppedValue_hittingBtwn_Ioi_zero_one, hm, μ, integral_bernoulliMeasure, coe_half]
  norm_num [X]

-- The expected maximum is too high a threshold: here it is `7 / 3`, and as a threshold it earns
-- `1`, less than `7 / 6`. Half of it earns `2`.
example :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩
    let X : ℕ → Bool → ℝ := fun i ω ↦ if i = 0 then 2 else if ω then 3 else 0
    let m := ∫ ω, max (X 0 ω) (X 1 ω) ∂μ
    let reward : ℝ → ℝ := fun t ↦ ∫ ω, stoppedValue X
      (fun ω ↦ (↑(Function.hittingBtwn (X · ω) (Set.Ioi t) 0 1) : WithTop ℕ)) ω ∂μ
    iIndepFun (fun i : Fin 2 ↦ X i) μ ∧ m = 7 / 3 ∧ reward m = 1 ∧ reward (m / 2) = 2 := by
  intro μ X m reward
  have hm : m = 7 / 3 := by
    simp only [m, μ, integral_bernoulliMeasure]
    norm_num [X]
  refine ⟨Probability.iIndepFun_of_ae_eq_const_outside_subsingleton (s := {1})
    Set.subsingleton_singleton fun i hi ↦ ⟨2, ae_of_all _ fun ω ↦ ?_⟩, hm, ?_, ?_⟩
  · fin_cases i <;> simp_all [X]
  all_goals
    simp_rw [reward, stoppedValue_hittingBtwn_Ioi_zero_one, hm, μ, integral_bernoulliMeasure]
    norm_num [X]

end TwoRewards

end TauCeti.Examples
