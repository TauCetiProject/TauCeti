/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Hedge
public import TauCeti.GameTheory.Regret.Matching.Plus
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Examples of Hedge and regret matching

The plays and regrets of Hedge, regret matching and regret matching+ on small explicit payoff
sequences, computed exactly or up to a constant factor. They test the conventions of the
algorithms, the hypothesis `0 < η` in the regret bound of Hedge, and the order in `T` of the regret
bounds.

* **One action always pays `1` and the other `0`.** At a positive learning rate the regret of Hedge
  is bounded in `T` (`TauCeti.regret_hedge_const_one_zero_le`), because the probability
  of the worse action at time `t` is at most `exp (-η t)`. At a learning rate `η ≤ 0` the regret is
  at least `T / 2`
  (`TauCeti.div_two_le_regret_hedge_const_one_zero`). Regret matching and regret matching+ play the
  better action in every round after the first
  (`TauCeti.regretMatching_play_const_one_zero_succ`,
  `TauCeti.regretMatchingPlus_play_const_one_zero_succ`), and the regret of regret matching stays
  `1 / 2`.
* **The two actions pay `1` in turn.** After the payoffs `(1, 0)` and `(0, 1)`, regret matching
  plays `(1 / 2, 1 / 2)` and regret matching+ plays `(1 / 3, 2 / 3)`
  (`TauCeti.regretMatching_play_two_of_switch`, `TauCeti.regretMatchingPlus_play_two_of_switch`):
  the clipping of regret matching+ changes the play.
* **Rock-paper-scissors against a cycling opponent** (`TauCeti.rockPaperScissorsCycle`). Every
  action has cumulative payoff `0` after each full cycle, so the regret is what the learner loses.
  At a fixed positive learning rate the regret of Hedge grows linearly in the number of cycles
  (`TauCeti.regret_hedge_rockPaperScissorsCycle`,
  `TauCeti.exists_mul_le_regret_hedge_rockPaperScissorsCycle`), so a sublinear bound needs a
  learning rate that depends on `T`, as in `TauCeti.regret_hedge_le_sqrt`. The regret of regret
  matching after `m` cycles lies between `√m` and `6 √m`
  (`TauCeti.regret_regretMatching_rockPaperScissorsCycle_mem_Icc`), so the order `√T` of its
  general bound `TauCeti.regret_regretMatching_play_le` is attained.
-/

public section

open Finset Matrix

namespace TauCeti

/-- When some action has positive regret, regret matching ignores the actions of negative regret. -/
example : regretMatchingStrategy ![3, -1, 1] = ![3 / 4, 0, 1 / 4] := by
  ext a
  fin_cases a <;> norm_num [Fin.sum_univ_three]

/-! ### One action that always pays more -/

/-- Against the constant payoffs `(1, 0)`, Hedge plays the worse action at time `t` with probability
`1 / (1 + exp (η t))`. -/
theorem hedge_play_const_one_zero_apply_one (η : ℝ) (t : ℕ) :
    (hedge η).play (fun _ ↦ ![1, 0]) t 1 = (1 + Real.exp (η * t))⁻¹ := by
  simp [Fin.sum_univ_two, add_comm]

/-- Against the constant payoffs `(1, 0)`, the regret of Hedge against the better action is the
total probability `∑ t < T, 1 / (1 + exp (η t))` it gives to the worse one. -/
theorem regret_hedge_const_one_zero (η : ℝ) (T : ℕ) :
    regret ((hedge η).play fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0]) T 0 =
      ∑ t ∈ range T, (1 + Real.exp (η * t))⁻¹ := by
  rw [regret_def]
  refine sum_congr rfl fun t _ ↦ ?_
  have h := (mem_simplex_iff.1 (hedge_play_mem_simplex η (fun _ ↦ ![(1 : ℝ), 0]) t)).2
  rw [Fin.sum_univ_two, hedge_play_const_one_zero_apply_one] at h
  simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
  linarith

/-- Against the constant payoffs `(1, 0)`, the regret of Hedge at a learning rate `η > 0` is at most
`1 / (1 - exp (-η))`, whatever the number of rounds. -/
theorem regret_hedge_const_one_zero_le {η : ℝ} (hη : 0 < η) (T : ℕ) :
    regret ((hedge η).play fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0]) T 0 ≤ (1 - Real.exp (-η))⁻¹ := by
  rw [regret_hedge_const_one_zero]
  have hlt : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hη)
  calc ∑ t ∈ range T, (1 + Real.exp (η * t))⁻¹
      ≤ ∑ t ∈ range T, Real.exp (-η) ^ t := sum_le_sum fun t _ ↦ by
        rw [← Real.exp_natCast_mul, mul_neg, Real.exp_neg, mul_comm (t : ℝ)]
        exact inv_anti₀ (Real.exp_pos _) (by linarith)
    _ ≤ ∑' t, Real.exp (-η) ^ t :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).sum_le_tsum _
          fun t _ ↦ pow_nonneg (Real.exp_pos _).le t
    _ = (1 - Real.exp (-η))⁻¹ := tsum_geometric_of_lt_one (Real.exp_pos _).le hlt

/-- Against the constant payoffs `(1, 0)`, the regret of Hedge at a learning rate `η ≤ 0` is at
least `T / 2`. So `TauCeti.regret_hedge_le` needs a positive learning rate, and the weights
`exp (-η S)` of the convention for losses are wrong for payoffs `S`. -/
theorem div_two_le_regret_hedge_const_one_zero {η : ℝ} (hη : η ≤ 0) (T : ℕ) :
    (T / 2 : ℝ) ≤ regret ((hedge η).play fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0]) T 0 := by
  rw [regret_hedge_const_one_zero, div_eq_mul_inv]
  suffices ∑ _t ∈ range T, (2 : ℝ)⁻¹ ≤ ∑ t ∈ range T, (1 + Real.exp (η * t))⁻¹ by simpa
  refine sum_le_sum fun t _ ↦ ?_
  have h : Real.exp (η * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hη t.cast_nonneg)
  exact inv_anti₀ (by positivity) (by linarith)

/-- The case of two actions in `TauCeti.regretMatchingStrategy_eq_single`, in vector notation. -/
private theorem regretMatchingStrategy_vecCons_of_pos_of_nonpos {x y : ℝ} (hx : 0 < x)
    (hy : y ≤ 0) : regretMatchingStrategy ![x, y] = ![1, 0] := by
  rw [regretMatchingStrategy_eq_single (a := 0) hx (by simpa [Fin.forall_fin_two] using hy)]
  ext a
  fin_cases a <;> simp

/-- After the first payoffs `(1, 0)`, the cumulative regret of regret matching is `(1 / 2, -1 / 2)`,
whatever the later payoffs. -/
private theorem regretMatchingRegret_one_of_apply_zero {u : ℕ → Fin 2 → ℝ} (h0 : u 0 = ![1, 0]) :
    regretMatchingRegret u 1 = ![1 / 2, -1 / 2] := by
  ext a
  fin_cases a <;> norm_num [regretMatchingRegret_succ _ 0, h0, dotProduct, Fin.sum_univ_two]

/-- After the first payoffs `(1, 0)`, the state of regret matching+ is `(1 / 2, 0)`, whatever the
later payoffs. -/
private theorem regretMatchingPlusState_one_of_apply_zero {u : ℕ → Fin 2 → ℝ}
    (h0 : u 0 = ![1, 0]) : regretMatchingPlusState u 1 = ![1 / 2, 0] := by
  ext a
  fin_cases a <;> norm_num [regretMatchingPlusState_succ _ 0, h0, dotProduct, Fin.sum_univ_two]

/-- Against the constant payoffs `(1, 0)`, the cumulative regret of regret matching after `T + 1`
rounds is `(1 / 2, -1 / 2 - T)`. -/
theorem regretMatchingRegret_const_one_zero_succ (T : ℕ) :
    regretMatchingRegret (fun _ ↦ ![1, 0]) (T + 1) = ![1 / 2, (-1 / 2 - T : ℝ)] := by
  induction T with
  | zero => simpa using regretMatchingRegret_one_of_apply_zero (u := fun _ ↦ ![1, 0]) rfl
  | succ T ih =>
    ext a
    rw [regretMatchingRegret_succ, ih, regretMatchingStrategy_vecCons_of_pos_of_nonpos (by simp)
      (by linarith [T.cast_nonneg (α := ℝ)])]
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_two]
    ring

/-- Against the constant payoffs `(1, 0)`, regret matching plays the better action in every round
after the first. -/
theorem regretMatching_play_const_one_zero_succ (t : ℕ) :
    regretMatching.play (fun _ ↦ ![1, 0]) (t + 1) = ![1, 0] := by
  rw [regretMatching_play, regretMatchingRegret_const_one_zero_succ,
    regretMatchingStrategy_vecCons_of_pos_of_nonpos (by simp)
      (by linarith [t.cast_nonneg (α := ℝ)])]

/-- Against the constant payoffs `(1, 0)`, the regret of regret matching against the better action
is `1 / 2` after any positive number of rounds: it is all incurred in the first round. -/
theorem regret_regretMatching_const_one_zero_succ (T : ℕ) :
    regret (regretMatching.play fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0]) (T + 1) 0 = 1 / 2 := by
  simp only [funext (regretMatching_play _), regret_eq_regretMatchingRegret,
    regretMatchingRegret_const_one_zero_succ, cons_val_zero]

/-- Against the constant payoffs `(1, 0)`, the state of regret matching+ is `(1 / 2, 0)` after any
positive number of rounds. -/
theorem regretMatchingPlusState_const_one_zero_succ (T : ℕ) :
    regretMatchingPlusState (fun _ ↦ ![1, 0]) (T + 1) = ![1 / 2, 0] := by
  induction T with
  | zero => exact regretMatchingPlusState_one_of_apply_zero rfl
  | succ T ih =>
    ext a
    fin_cases a <;>
      norm_num [regretMatchingPlusState_succ _ (T + 1), ih, dotProduct, Fin.sum_univ_two]

/-- Against the constant payoffs `(1, 0)`, regret matching+ plays the better action in every round
after the first. -/
theorem regretMatchingPlus_play_const_one_zero_succ (t : ℕ) :
    regretMatchingPlus.play (fun _ ↦ ![1, 0]) (t + 1) = ![1, 0] := by
  rw [regretMatchingPlus_play, regretMatchingPlusState_const_one_zero_succ,
    regretMatchingStrategy_vecCons_of_pos_of_nonpos (by simp) le_rfl]

/-! ### Two rounds with opposite payoffs -/

section Switch

variable {u : ℕ → Fin 2 → ℝ}

/-- After the payoffs `(1, 0)` and `(0, 1)`, the cumulative regret of regret matching is
`(1 / 2, 1 / 2)`. -/
theorem regretMatchingRegret_two_of_switch (h0 : u 0 = ![1, 0]) (h1 : u 1 = ![0, 1]) :
    regretMatchingRegret u 2 = ![1 / 2, 1 / 2] := by
  ext a
  fin_cases a <;> norm_num [regretMatchingRegret_succ _ 1,
    regretMatchingRegret_one_of_apply_zero h0, h1, dotProduct, Fin.sum_univ_two]

/-- After the payoffs `(1, 0)` and `(0, 1)`, the state of regret matching+ is `(1 / 2, 1)`: the
negative regret `-1 / 2` of the second action after the first round has been clipped to `0`. -/
theorem regretMatchingPlusState_two_of_switch (h0 : u 0 = ![1, 0]) (h1 : u 1 = ![0, 1]) :
    regretMatchingPlusState u 2 = ![1 / 2, 1] := by
  ext a
  fin_cases a <;> norm_num [regretMatchingPlusState_succ _ 1,
    regretMatchingPlusState_one_of_apply_zero h0, h1, dotProduct, Fin.sum_univ_two]

/-- After the payoffs `(1, 0)` and `(0, 1)`, regret matching plays both actions equally. -/
theorem regretMatching_play_two_of_switch (h0 : u 0 = ![1, 0]) (h1 : u 1 = ![0, 1]) :
    regretMatching.play u 2 = ![1 / 2, 1 / 2] := by
  rw [regretMatching_play, regretMatchingRegret_two_of_switch h0 h1]
  ext a
  fin_cases a <;> norm_num [Fin.sum_univ_two]

/-- After the payoffs `(1, 0)` and `(0, 1)`, regret matching+ plays `(1 / 3, 2 / 3)`, unlike regret
matching. -/
theorem regretMatchingPlus_play_two_of_switch (h0 : u 0 = ![1, 0]) (h1 : u 1 = ![0, 1]) :
    regretMatchingPlus.play u 2 = ![1 / 3, 2 / 3] := by
  rw [regretMatchingPlus_play, regretMatchingPlusState_two_of_switch h0 h1]
  ext a
  fin_cases a <;> norm_num [Fin.sum_univ_two]

end Switch

/-! ### Rock-paper-scissors against a cycling opponent -/

/-- The payoffs of rock, paper and scissors, in this order, against an opponent who plays rock,
paper, scissors, rock, and so on. A win pays `1`, a loss `-1` and a tie `0`. -/
noncomputable def rockPaperScissorsCycle (t : ℕ) : Fin 3 → ℝ :=
  !![0, -1, 1; 1, 0, -1; -1, 1, 0] *ᵥ Pi.single (Fin.ofNat 3 t) 1

/-- The payoff vector at time `t` is that of the matrix game of rock-paper-scissors against the
pure strategy `t % 3` of the column player. -/
theorem rockPaperScissorsCycle_def (t : ℕ) :
    rockPaperScissorsCycle t =
      !![0, -1, 1; 1, 0, -1; -1, 1, 0] *ᵥ Pi.single (Fin.ofNat 3 t) 1 :=
  (rfl)

/-- The payoffs of a round in which the opponent plays rock. -/
@[simp]
theorem rockPaperScissorsCycle_three_mul (m : ℕ) :
    rockPaperScissorsCycle (3 * m) = ![0, 1, -1] := by
  have h : Fin.ofNat 3 (3 * m) = 0 := by ext; simp
  rw [rockPaperScissorsCycle, h]
  ext a
  fin_cases a <;> simp

/-- The payoffs of a round in which the opponent plays paper. -/
@[simp]
theorem rockPaperScissorsCycle_three_mul_add_one (m : ℕ) :
    rockPaperScissorsCycle (3 * m + 1) = ![-1, 0, 1] := by
  have h : Fin.ofNat 3 (3 * m + 1) = 1 := by ext; simp
  rw [rockPaperScissorsCycle, h]
  ext a
  fin_cases a <;> simp

/-- The payoffs of a round in which the opponent plays scissors. -/
@[simp]
theorem rockPaperScissorsCycle_three_mul_add_two (m : ℕ) :
    rockPaperScissorsCycle (3 * m + 2) = ![1, -1, 0] := by
  have h : Fin.ofNat 3 (3 * m + 2) = 2 := by ext; simp
  rw [rockPaperScissorsCycle, h]
  ext a
  fin_cases a <;> simp

/-- The payoffs of the first round, in which the opponent plays rock. -/
@[simp]
theorem rockPaperScissorsCycle_zero : rockPaperScissorsCycle 0 = ![0, 1, -1] :=
  rockPaperScissorsCycle_three_mul 0

/-- The payoffs of the second round, in which the opponent plays paper. -/
@[simp]
theorem rockPaperScissorsCycle_one : rockPaperScissorsCycle 1 = ![-1, 0, 1] :=
  rockPaperScissorsCycle_three_mul_add_one 0

/-- The payoffs of the third round, in which the opponent plays scissors. -/
@[simp]
theorem rockPaperScissorsCycle_two : rockPaperScissorsCycle 2 = ![1, -1, 0] :=
  rockPaperScissorsCycle_three_mul_add_two 0

/-- The payoffs of rock-paper-scissors against a cycling opponent have range `2`. -/
theorem hasRange_rockPaperScissorsCycle : HasRange rockPaperScissorsCycle 2 := by
  refine hasRange_iff.2 fun t a b ↦ ?_
  simp only [rockPaperScissorsCycle, mulVec_single_one, col_apply]
  generalize Fin.ofNat 3 t = j
  fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num

/-- After `m` full cycles of the opponent, every action has cumulative payoff `0`. -/
@[simp]
theorem sum_range_three_mul_rockPaperScissorsCycle (m : ℕ) (a : Fin 3) :
    ∑ t ∈ range (3 * m), rockPaperScissorsCycle t a = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add_one, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    fin_cases a <;> simp

/-- After `m` full cycles of the opponent, the regret of Hedge with learning rate `η` against every
action is `m * (1 + exp η - 2 * exp (-η)) / (1 + exp η + exp (-η))`. For `η > 0` this is positive
when `0 < m`: within each cycle Hedge follows the payoffs of the previous rounds, which the
opponent's next move punishes. -/
theorem regret_hedge_rockPaperScissorsCycle (η : ℝ) (m : ℕ) (a : Fin 3) :
    regret ((hedge η).play rockPaperScissorsCycle) rockPaperScissorsCycle (3 * m) a =
      m * ((1 + Real.exp η - 2 * Real.exp (-η)) / (1 + Real.exp η + Real.exp (-η))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hZ : 1 + Real.exp η + Real.exp (-η) ≠ 0 := by positivity
    have hZ₁ : Real.exp (-η) + Real.exp η + 1 ≠ 0 := by positivity
    rw [mul_add_one, regret_succ, regret_succ, regret_succ, ih]
    fin_cases a <;>
    · simp [dotProduct, Fin.sum_univ_three, sum_range_succ]
      field_simp
      ring

/-- At a fixed learning rate `η > 0`, the regret of Hedge in rock-paper-scissors against a cycling
opponent grows at least linearly in the number of cycles. -/
theorem exists_mul_le_regret_hedge_rockPaperScissorsCycle {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ (m : ℕ) (a : Fin 3),
      c * m ≤ regret ((hedge η).play rockPaperScissorsCycle) rockPaperScissorsCycle (3 * m) a := by
  have h1 : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hη)
  have h2 : 1 < Real.exp η := Real.one_lt_exp_iff.2 hη
  exact ⟨(1 + Real.exp η - 2 * Real.exp (-η)) / (1 + Real.exp η + Real.exp (-η)),
    div_pos (by linarith) (by positivity),
    fun m a ↦ by rw [regret_hedge_rockPaperScissorsCycle, mul_comm]⟩

/-- One round of regret matching with three actions, from the positive parts `x'`, `y'`, `z'` of the
cumulative regrets and the expected payoff `w` of the round. -/
private theorem regretMatchingRegret_succ_vecCons {u : ℕ → Fin 3 → ℝ} {t : ℕ}
    {x y z p q r x' y' z' w : ℝ} (hR : regretMatchingRegret u t = ![x, y, z])
    (hu : u t = ![p, q, r]) (hx : max x 0 = x') (hy : max y 0 = y') (hz : max z 0 = z')
    (hs : 0 < x' + y' + z') (hw : x' * p + y' * q + z' * r = w * (x' + y' + z')) :
    regretMatchingRegret u (t + 1) = ![x + (p - w), y + (q - w), z + (r - w)] := by
  have hsum : ∑ a, max (![x, y, z] a) 0 = x' + y' + z' := by
    simp [Fin.sum_univ_three, hx, hy, hz]
  have hdot : regretMatchingStrategy ![x, y, z] ⬝ᵥ ![p, q, r] = w := by
    simp only [dotProduct, regretMatchingStrategy_apply_of_pos _ (hsum ▸ hs), hsum,
      div_mul_eq_mul_div, ← sum_div]
    rw [div_eq_iff hs.ne', ← hw]
    simp [Fin.sum_univ_three, hx, hy, hz]
  ext a
  rw [regretMatchingRegret_succ, hR, hu, hdot]
  fin_cases a <;> simp

/-- After the first cycle, regret matching has regret `1` against every action. -/
private theorem regretMatchingRegret_rockPaperScissorsCycle_three :
    regretMatchingRegret rockPaperScissorsCycle 3 = ![1, 1, 1] := by
  have h1 : regretMatchingRegret rockPaperScissorsCycle 1 = ![0, 1, -1] := by
    ext a
    rw [regretMatchingRegret_succ, rockPaperScissorsCycle_zero]
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_three]
  have h2 := regretMatchingRegret_succ_vecCons h1 rockPaperScissorsCycle_one
    (x' := 0) (y' := 1) (z' := 0) (w := 0) (by simp) (by simp) (by simp) (by simp) (by simp)
  have h3 := regretMatchingRegret_succ_vecCons h2 rockPaperScissorsCycle_two
    (x' := 0) (y' := 1) (z' := 0) (w := -1) (by simp) (by simp) (by simp) (by simp) (by simp)
  simpa using h3

/-- If regret matching has the same regret `c ≥ 1` against every action at the start of a cycle,
then it again has the same regret against every action at its end, larger by about `1 / c`. -/
private theorem regretMatchingRegret_rockPaperScissorsCycle_three_mul_succ {m : ℕ} {c d : ℝ}
    (hc : 1 ≤ c) (h : regretMatchingRegret rockPaperScissorsCycle (3 * m) = ![c, c, c])
    (hd : d = c + 1 / (3 * c) + 2 * c / (3 * c ^ 2 + 1)) :
    regretMatchingRegret rockPaperScissorsCycle (3 * (m + 1)) = ![d, d, d] := by
  have hc0 : 0 < c := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = 1 / (3 * c) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ by positivity
  have hec : 3 * c * e = 1 := by rw [he]; field_simp
  have h1 := regretMatchingRegret_succ_vecCons h (rockPaperScissorsCycle_three_mul m) (w := 0)
    (max_eq_left hc0.le) (max_eq_left hc0.le) (max_eq_left hc0.le) (by linarith) (by ring)
  have h2 := regretMatchingRegret_succ_vecCons h1 (rockPaperScissorsCycle_three_mul_add_one m)
    (w := -e) (max_eq_left (by linarith)) (max_eq_left (by linarith)) (max_eq_left (by linarith))
    (by linarith) (by linarith)
  have h3 := regretMatchingRegret_succ_vecCons h2 (rockPaperScissorsCycle_three_mul_add_two m)
    (w := -(2 * c / (3 * c ^ 2 + 1))) (max_eq_left (by linarith)) (max_eq_left (by linarith))
    (max_eq_left (by linarith)) (by linarith) (by rw [he]; field_simp; ring)
  rw [← he] at hd
  rw [mul_add_one, h3]
  ext a
  fin_cases a <;> simp [hd] <;> ring

/-- After `m + 1` cycles, the common regret `c` of regret matching against the three actions
satisfies `c ^ 2 ≥ m + 1`, since a cycle increases it by at least `1 / (2 * c)`. -/
private theorem exists_regretMatchingRegret_rockPaperScissorsCycle_three_mul (m : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ √(m + 1) ≤ c ∧
      regretMatchingRegret rockPaperScissorsCycle (3 * (m + 1)) = ![c, c, c] := by
  induction m with
  | zero => exact ⟨1, le_rfl, by simp, regretMatchingRegret_rockPaperScissorsCycle_three⟩
  | succ m ih =>
    obtain ⟨c, hc, hmc, h⟩ := ih
    have hc0 : 0 < c := by linarith
    have hstep : 1 / (2 * c) ≤ 2 * c / (3 * c ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hd : 0 < 1 / (3 * c) := by positivity
    have hd' : 0 < 1 / (2 * c) := by positivity
    refine ⟨_, by linarith, ?_, regretMatchingRegret_rockPaperScissorsCycle_three_mul_succ hc h rfl⟩
    have hm : (m : ℝ) + 1 ≤ c ^ 2 := (Real.sqrt_le_left hc0.le).1 hmc
    have hsq : c * (1 / (2 * c)) = 1 / 2 := by field_simp
    push_cast
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    calc (m : ℝ) + 1 + 1 ≤ (c + 1 / (2 * c)) ^ 2 := by nlinarith [sq_nonneg (1 / (2 * c))]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- After `m` full cycles of the opponent, that is `T = 3 * m` rounds, the regret of regret matching
in rock-paper-scissors against every action lies between `√m` and `6 √m`. The upper bound is the
general bound `Δ √(n T)` for `n = 3` actions and payoffs of range `Δ = 2`, whose order is therefore
attained. -/
theorem regret_regretMatching_rockPaperScissorsCycle_mem_Icc (m : ℕ) (a : Fin 3) :
    regret (regretMatching.play rockPaperScissorsCycle) rockPaperScissorsCycle (3 * m) a ∈
      Set.Icc √m (6 * √m) := by
  constructor
  · simp only [funext (regretMatching_play _), regret_eq_regretMatchingRegret]
    cases m with
    | zero => simp
    | succ m =>
      obtain ⟨c, -, hc, h⟩ := exists_regretMatchingRegret_rockPaperScissorsCycle_three_mul m
      rw [h, Nat.cast_succ]
      fin_cases a <;> exact hc
  · refine (regret_regretMatching_play_le _ hasRange_rockPaperScissorsCycle _ a).trans_eq ?_
    have h : ((Fintype.card (Fin 3) : ℝ) * (3 * m : ℕ)) = 3 ^ 2 * m := by
      push_cast [Fintype.card_fin]
      ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring

end TauCeti
