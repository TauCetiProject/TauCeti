/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Bernoulli.Positive
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.Bernoulli.KummerCongruence
import TauCeti.NumberTheory.Bernoulli.PadicIntegral
import TauCeti.NumberTheory.Bernoulli.Values

/-!
# Checks for the congruences between Bernoulli numbers

* The positive Bernoulli numbers `b_5 = 5/66` and `b_6 = 691/2730`. The second one comes from
  `B_12`, not from `B_6 = 1/42`.
* `B_10 / 10 - B_2 / 2 = -5/66` is divisible by `5`, as `10 ≡ 2` modulo `4`. Here `5` divides the
  index `10`. Likewise `B_14 / 14 = B_2 / 2`, where `5` divides `14 + 1`.
* `B_4 / 4 = -1/120` is not integral at `5`: the condition that `p - 1` does not divide the index is
  necessary.
* `B_22 / 22 - B_2 / 2` is not divisible by `25`, although `22 ≡ 2` modulo `5 (5 - 1)`. So the Euler
  factors cannot be omitted for the index `2` in the congruence modulo `5 ^ 2`.
* The prime `7` divides no numerator of `B_{2k} / k`, and the prime `37` divides that of
  `B_32 / 16`.
-/

public section

namespace TauCeti.Examples.Bernoulli

local instance factPrimeFive : Fact (Nat.Prime 5) :=
  ⟨Nat.prime_five⟩

/-- `b_5 = 5/66`. -/
theorem positiveBernoulli_five : positiveBernoulli 5 = 5 / 66 := by
  norm_num [positiveBernoulli_def]

/-- `b_6 = 691/2730`. -/
theorem positiveBernoulli_six : positiveBernoulli 6 = 691 / 2730 := by
  norm_num [positiveBernoulli_def]

/-- `B_10 / 10` and `B_2 / 2` are congruent modulo `5`. -/
theorem norm_bernoulli_ten_div_sub_le :
    ‖((bernoulli 10 / (10 : ℕ) - bernoulli 2 / (2 : ℕ) : ℚ) : ℚ_[5])‖ ≤ 5⁻¹ := by
  simpa using norm_bernoulli_div_sub_le (p := 5) (m := 10) (n := 2) (N := 0) (by norm_num)
    (by decide) (by norm_num) (by norm_num)

/-- The difference in the previous congruence is `-5/66`. -/
theorem bernoulli_ten_div_sub : bernoulli 10 / 10 - bernoulli 2 / 2 = -5 / 66 := by
  norm_num

/-- `B_14 / 14 = B_2 / 2`. -/
theorem bernoulli_fourteen_div : bernoulli 14 / 14 = bernoulli 2 / 2 := by
  norm_num

/-- `B_4 / 4` is not integral at `5`. -/
theorem padicValRat_bernoulli_four_div : padicValRat 5 (bernoulli 4 / (4 : ℕ)) = -1 := by
  rw [padicValRat_bernoulli_two_mul_div (k := 2) two_ne_zero (by norm_num) (by norm_num),
    multiplicity_eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- `B_22 / 22` and `B_2 / 2` are not congruent modulo `25`, although `22 ≡ 2` modulo `20`. -/
theorem not_dvd_num_bernoulli_twentyTwo_div_sub :
    ¬ (25 : ℤ) ∣ (bernoulli 22 / 22 - bernoulli 2 / 2).num := by
  norm_num

/-- The prime `7` divides no numerator of `B_{2k} / k`. -/
theorem not_seven_dvd_num_bernoulli_two_mul_div {k : ℕ} (hk : k ≠ 0) :
    ¬ (7 : ℤ) ∣ (bernoulli (2 * k) / k).num := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine forall_not_dvd_num_bernoulli_two_mul_div_iff (p := 7).2 (fun n hn h2 h4 ↦ ?_) k hk
  obtain rfl | rfl : n = 2 ∨ n = 4 := by
    obtain ⟨m, rfl⟩ := hn
    omega
  all_goals norm_num

/-- The prime `37` divides the numerator of `B_32 / 16`. -/
theorem thirtySeven_dvd_num_bernoulli_thirtyTwo_div :
    (37 : ℤ) ∣ (bernoulli 32 / 16).num := by
  norm_num

end TauCeti.Examples.Bernoulli
