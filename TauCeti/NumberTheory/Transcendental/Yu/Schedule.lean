/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Yu.ValuationBound

import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.Data.Nat.Interval
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Yu's Proposition 2.1 on the geometric schedule

`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin` proves `p ^ (-U) < ‖Ψ‖`, where
`Ψ = ∏ j, σ(β_j) ^ b_j - 1`, from the height, Kummer-degree, root-of-unity and norm hypotheses,
the parameter inequalities `L_n < q ^ J₀`, the cross-term bound `A`, `1 ≤ Ξ`,
`p ^ (-θ) ≤ Ξ ‖b_n‖`, `c₀ > 1` and the bounds `lcm(1, …, L₋₁ + 1) ≤ Θ`, `e ≤ Θ`, together with
stage-dependent hypotheses: cross-term bounds `A_J` of the stages, decreasing orders, a counting
inequality at the last stage, an equation deficit at stage `0`, and two real inequalities required
separately at every stage `J < J₀` of Yu's induction, for arbitrary grids `N'_J` and orders `T_J`.
In Yu's main inductive argument the grid of stage `J` is `1 ≤ s ≤ q ^ J S` and the order is
`q ^ (-J) T` (Yu 1990, §2.4, the main inductive argument and Lemma 2.3). This file takes exactly
this schedule, `N'_J = q ^ J S + 1` and `T_J = ⌊T / q ^ J⌋`, keeps the stage-independent hypotheses,
takes `A_J = A / q ^ J`, proves that the orders decrease, and replaces the remaining
stage-dependent hypotheses by inequalities that no longer depend on `J`:

* **Derivative and grid counts.** The order drop satisfies
  `(1 - 1 / q) T / q ^ J ≤ T_J + 1 - T_{J+1} ≤ T / q ^ J + 1`, and the number `g_J` of
  `1 ≤ s ≤ q ^ J S` prime to `q` is `q ^ J S - ⌊q ^ J S / q⌋ ≥ (1 - 1 / q) q ^ J S`. So the product
  `(T_J + 1 - T_{J+1}) g_J`, which controls the `θ`-gain of the extrapolation, is at least
  `(1 - 1 / q)² S T` at every stage. The factorial gain `(q - 1)(T_J + 1 - T_{J+1}) ⌊N'_J / q⌋`
  is at least `(1 - 1 / q)² S T - (q - 1)(T + 1)`, so the total gain is at least
  `(1 - 1 / q)² (θ + 1 / (p - 1)) S T` up to a term absorbed by the logarithmic cost.
* **Logarithmic terms.** Since `J / q ^ J ≤ 1 / q`, the terms `q ^ (-J) T log (q ^ J X)` of the
  stages are at most `T (log X + log q / q)`, as in Yu's proof of (2.45).
* **The arithmetic exponent.** The exponent `Z_J` of the stage `J` is at most one exponent `Z`:
  `q ^ (J + 1) ≤ q ^ J₀`, `N'_{J+1} / q ^ (J + 1) ≤ S + 1`, the stage-`J` cross terms are bounded
  by `A / q ^ J`, `(1 + x / t) ^ t` increases with `t`
  (`TauCeti.one_add_div_pow_le_one_add_div_pow`), and
  `(N'_{J+1} / q) ⌊L_j / q ^ J⌋ ≤ (S + 1 / q) L_j` in the height terms.

The counting inequality at the last stage becomes
`(L₋₁ + 1)(L₀ + 1) < (1 - 1 / q) S (T - ∑_{j < n} L_j)`, which follows from Yu's (2.46) and
(2.47); the equation deficit at stage `0` is Yu's (2.32) with `(1 - 1 / q) S` replaced by the exact
count `S - ⌊S / q⌋`.

## Main results

* `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule`: the conclusion
  `ord_p Ψ < U` of Yu's Proposition 2.1 on the geometric schedule. Its hypotheses are those of
  `TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin` that do not depend on the
  stage (the height, Kummer-degree, root-of-unity and norm hypotheses, `L_n < q ^ J₀`, the
  cross-term bound `A`, `1 ≤ Ξ`, `p ^ (-θ) ≤ Ξ ‖b_n‖`, `c₀ > 1` and the bounds on `Θ`), and, in
  place of the stage-dependent ones, four inequalities: the counting inequality, the initial
  equation deficit and two stage-independent inequalities between real parameters. Deriving these
  four inequalities from Yu's parameter choice (2.26)–(2.31) under the conditions (2.27)–(2.29) is
  not done here.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.1,
  Proposition 2.1 and (2.32)–(2.47), and §2.4, the main inductive argument and (2.80)–(2.87).
-/

public section

open Finset NumberField IntermediateField
open scoped Nat

namespace TauCeti.Yu

/-- `⌊m / q ^ J⌋ ≤ m / q ^ J`. -/
private theorem natCast_div_pow_le (m q J : ℕ) : ((m / q ^ J : ℕ) : ℝ) ≤ m / (q : ℝ) ^ J := by
  simpa using Nat.cast_div_le (α := ℝ) (m := m) (n := q ^ J)

/-- `J T / q ^ J ≤ T / q` for `q ≥ 2`. -/
private theorem natCast_mul_div_pow_le {q : ℕ} (hq : 1 < q) (T J : ℕ) :
    (J : ℝ) * (T / (q : ℝ) ^ J) ≤ T / q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans hq)
  have h : ((q * J : ℕ) : ℝ) ≤ ((q ^ J : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_pow hq.ne' J
  push_cast at h
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hq0]
  nlinarith [(T.cast_nonneg : (0 : ℝ) ≤ T)]

/-- The derivative count `T_J + 1 - T_{J+1}` of the passage from stage `J` to stage `J + 1`, for
the orders `T_J = ⌊T / q ^ J⌋`, lies between `(1 - 1 / q) T / q ^ J` and `T / q ^ J + 1`. -/
private theorem natCast_div_pow_add_one_sub_bounds {q : ℕ} (hq : 1 < q) (T J : ℕ) :
    (1 - 1 / (q : ℝ)) * (T / (q : ℝ) ^ J) ≤ ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) ∧
      ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) ≤ T / (q : ℝ) ^ J + 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hle : T / q ^ (J + 1) ≤ T / q ^ J + 1 :=
    (Nat.div_le_div_left (Nat.pow_le_pow_right hq0 J.le_succ) (pow_pos hq0 J)).trans
      (Nat.le_succ _)
  rw [Nat.cast_sub hle]
  push_cast
  have h1 := Nat.cast_div_cast_lt_cast_div_add_one (α := ℝ) T (q ^ J)
  rw [Nat.cast_pow] at h1
  have h2 : ((T / q ^ (J + 1) : ℕ) : ℝ) ≤ (T / (q : ℝ) ^ J) / q := by
    rw [div_div, ← pow_succ]
    exact natCast_div_pow_le T q (J + 1)
  have h3 := natCast_div_pow_le T q J
  have h4 : (1 - 1 / (q : ℝ)) * (T / (q : ℝ) ^ J) = T / (q : ℝ) ^ J - (T / (q : ℝ) ^ J) / q := by
    ring
  constructor
  · linarith
  · linarith [((T / q ^ (J + 1) : ℕ).cast_nonneg : (0 : ℝ) ≤ _)]

/-- Yu's logarithmic count: the `p`-adic digit count `Nat.log p m` of `m = ⌊(q ^ J S + 1) / q⌋`
satisfies `Nat.log p m · log p ≤ J log q + log (S + 1)`. -/
private theorem natLog_mul_log_le {p q : ℕ} (hp : 1 < p) (hq : 0 < q) (S J : ℕ) :
    (Nat.log p ((q ^ J * S + 1) / q) : ℝ) * Real.log p ≤ J * Real.log q + Real.log (S + 1) := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hm := Real.natLog_le_logb ((q ^ J * S + 1) / q) p
  rw [Real.logb, le_div_iff₀ hlogp] at hm
  refine hm.trans ?_
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hS : (1 : ℝ) ≤ S + 1 := by linarith [(S.cast_nonneg : (0 : ℝ) ≤ S)]
  have hpos : (1 : ℝ) ≤ (q : ℝ) ^ J * (S + 1) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) hS
  rw [show (J : ℝ) * Real.log q + Real.log (S + 1) = Real.log ((q : ℝ) ^ J * (S + 1)) by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]]
  rcases Nat.eq_zero_or_pos ((q ^ J * S + 1) / q) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg hpos
  · refine Real.log_le_log (by exact_mod_cast h) ?_
    have h' : (q ^ J * S + 1) / q ≤ q ^ J * (S + 1) :=
      (Nat.div_le_self _ _).trans (by nlinarith [Nat.one_le_pow J q hq])
    exact_mod_cast h'

variable {p : ℕ}

/-- **The gains of a stage.** For the grid `N'_J = q ^ J S + 1` with `g_J` points prime to `q` and
the derivative count `X_J = T_J + 1 - T_{J+1}` of the orders `T_J = ⌊T / q ^ J⌋`, the `θ`-gain
satisfies `X_J g_J ≥ (1 - 1 / q)² S T` and the factorial gain satisfies
`(q - 1) X_J ⌊N'_J / q⌋ ≥ (1 - 1 / q)² S T - (q - 1)(T + 1)`. -/
private theorem le_stage_gain {q : ℕ} (hq : 1 < q) (S T J : ℕ) :
    (1 - 1 / (q : ℝ)) ^ 2 * S * T ≤ ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) *
        #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) ∧
      (1 - 1 / (q : ℝ)) ^ 2 * S * T - ((q : ℝ) - 1) * (T + 1) ≤
        ((q : ℝ) - 1) * ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) *
          (((q ^ J * S + 1) / q : ℕ) : ℝ) := by
  set X : ℝ := ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ)
  set m : ℝ := (((q ^ J * S + 1) / q : ℕ) : ℝ)
  set τ : ℝ := T / (q : ℝ) ^ J
  set G : ℝ := (1 - 1 / (q : ℝ)) * ((q : ℝ) ^ J * S)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans hq)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  obtain ⟨hX₁, hX₂⟩ := natCast_div_pow_add_one_sub_bounds hq T J
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hτT : τ ≤ T := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hq1)
  have hs : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq1
  have hG0 : 0 ≤ G := by positivity
  have hST : (1 - 1 / (q : ℝ)) ^ 2 * S * T = ((1 - 1 / (q : ℝ)) * τ) * G := by
    simp only [τ, G]
    field_simp
  refine ⟨hST.trans_le (mul_le_mul hX₁ ?_ hG0 hX0), ?_⟩
  · have h := Nat.one_sub_one_div_mul_le_card_range_add_one_filter_not_dvd (α := ℝ) (q ^ J * S) q
    rwa [Nat.cast_mul, Nat.cast_pow] at h
  -- `(q - 1) m ≥ G - (q - 1)`, since `N'_J / q < m + 1`.
  have hm : G - ((q : ℝ) - 1) ≤ ((q : ℝ) - 1) * m := by
    have h := Nat.cast_div_cast_lt_cast_div_add_one (α := ℝ) (q ^ J * S + 1) q
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at h
    change _ < m + 1 at h
    have hG : G = ((q : ℝ) - 1) * (((q : ℝ) ^ J * S + 1) / q) - ((q : ℝ) - 1) / q := by
      simp only [G]
      field_simp
      ring
    have h1q : ((q : ℝ) - 1) / q ≥ 0 := div_nonneg (by linarith) hq0.le
    have h' := mul_le_mul_of_nonneg_left h.le (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)
    rw [hG]
    linarith
  have h1 := mul_le_mul_of_nonneg_right hX₁ hG0
  have h2 := mul_le_mul_of_nonneg_left hm hX0
  have h3 : X * ((q : ℝ) - 1) ≤ (T + 1) * ((q : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right (hX₂.trans (by linarith)) (by linarith)
  rw [hST]
  nlinarith

/-- **The cost of a stage.** For the derivative count `X_J = T_J + 1 - T_{J+1}` of the orders
`T_J = ⌊T / q ^ J⌋` and the digit count `ℓ_J = Nat.log p ⌊(q ^ J S + 1) / q⌋`, at a stage `J < J₀`,
`X_J (ℓ_J + 1) log p ≤ (T + 1)(log (S + 1) + log p) + (T / q + J₀) log q`. -/
private theorem stage_cost_le (hp : 1 < p) {q : ℕ} (hq : 1 < q) (S T : ℕ) {J J₀ : ℕ}
    (hJ : J < J₀) :
    ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) *
        ((Nat.log p ((q ^ J * S + 1) / q) + 1) * Real.log p) ≤
      (T + 1) * (Real.log (S + 1) + Real.log p) + (T / q + J₀) * Real.log q := by
  set τ : ℝ := T / (q : ℝ) ^ J
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hlogS : 0 ≤ Real.log (S + 1) := Real.log_nonneg (by linarith [(S.cast_nonneg : (0 : ℝ) ≤ S)])
  have hX₂ := (natCast_div_pow_add_one_sub_bounds hq T J).2
  have hτT : τ ≤ T := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hq1)
  have hJτ : (J : ℝ) * τ ≤ T / q := natCast_mul_div_pow_le hq T J
  have hJJ₀ : (J : ℝ) ≤ J₀ := by exact_mod_cast hJ.le
  have hℓ := natLog_mul_log_le hp (zero_lt_one.trans hq) S J
  calc _ ≤ (τ + 1) * (J * Real.log q + (Real.log (S + 1) + Real.log p)) := by
        refine mul_le_mul hX₂ ?_ (by positivity) (by positivity)
        nlinarith
    _ = (J * τ) * Real.log q + τ * (Real.log (S + 1) + Real.log p) + J * Real.log q +
          (Real.log (S + 1) + Real.log p) := by ring
    _ ≤ (T / q) * Real.log q + T * (Real.log (S + 1) + Real.log p) + J₀ * Real.log q +
          (Real.log (S + 1) + Real.log p) := by gcongr
    _ = _ := by ring

/-- **The first stage exponent.** For the grids `N'_J = q ^ J S + 1` and the orders
`T_J = ⌊T / q ^ J⌋`, the exponent `E_J` of the first analytic term of stage `J` (see
`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin`), multiplied by `log p`, is at
most
`(a - (1 - 1 / q)² (θ + 1 / (p - 1)) S T) log p`
`  + (q - 1)((T + 1)(log (S + 1) + (1 + 1 / (p - 1)) log p) + (T / q + J₀) log q)`
for every stage `J < J₀`, where `a` stands for `(L₀ + 1)(L₋₁ + 1)(θ + 1 / (p - 1))`. Both the
`θ`-gain `θ g_J` and the factorial gain `(q - 1) ⌊N'_J / q⌋ / (p - 1)` are kept. -/
private theorem stage_first_exponent_le {θ a : ℝ} (hθ : 0 ≤ θ) (hp : 1 < p) {q : ℕ} (hq : 1 < q)
    (S T : ℕ) {J J₀ : ℕ} (hJ : J < J₀) :
    (a - ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ) *
        (θ * #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) -
          ((q : ℝ) - 1) * (Nat.log p ((q ^ J * S + 1) / q) + 1 -
            (((q ^ J * S + 1) / q : ℕ) : ℝ) / ((p : ℝ) - 1)))) * Real.log p ≤
      (a - (1 - 1 / (q : ℝ)) ^ 2 * (θ + 1 / ((p : ℝ) - 1)) * S * T) * Real.log p +
        ((q : ℝ) - 1) *
          ((T + 1) * (Real.log (S + 1) + (1 + 1 / ((p : ℝ) - 1)) * Real.log p) +
            (T / q + J₀) * Real.log q) := by
  set X : ℝ := ((T / q ^ J + 1 - T / q ^ (J + 1) : ℕ) : ℝ)
  set g : ℝ := (#((range (q ^ J * S + 1)).filter (¬q ∣ ·)) : ℝ)
  set ℓ : ℝ := (Nat.log p ((q ^ J * S + 1) / q) : ℝ)
  set m : ℝ := (((q ^ J * S + 1) / q : ℕ) : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hlogp' : 0 ≤ Real.log p / ((p : ℝ) - 1) := div_nonneg hlogp.le (by linarith)
  obtain ⟨hgain, hfact⟩ := le_stage_gain hq S T J
  have hgain' := mul_le_mul_of_nonneg_right hgain (mul_nonneg hθ hlogp.le)
  have hcost' := mul_le_mul_of_nonneg_left (stage_cost_le hp hq S T hJ)
    (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)
  have hfact' := mul_le_mul_of_nonneg_right hfact hlogp'
  have hL : (a - X * (θ * g - ((q : ℝ) - 1) * (ℓ + 1 - m / ((p : ℝ) - 1)))) * Real.log p =
      a * Real.log p - X * g * (θ * Real.log p) + ((q : ℝ) - 1) * (X * ((ℓ + 1) * Real.log p)) -
        ((q : ℝ) - 1) * X * m * (Real.log p / ((p : ℝ) - 1)) := by ring
  have hR : (a - (1 - 1 / (q : ℝ)) ^ 2 * (θ + 1 / ((p : ℝ) - 1)) * S * T) * Real.log p +
      ((q : ℝ) - 1) * ((T + 1) * (Real.log (S + 1) + (1 + 1 / ((p : ℝ) - 1)) * Real.log p) +
        (T / q + J₀) * Real.log q) =
      a * Real.log p - (1 - 1 / (q : ℝ)) ^ 2 * S * T * (θ * Real.log p) +
        ((q : ℝ) - 1) * ((T + 1) * (Real.log (S + 1) + Real.log p) + (T / q + J₀) * Real.log q) -
        ((1 - 1 / (q : ℝ)) ^ 2 * S * T - ((q : ℝ) - 1) * (T + 1)) *
          (Real.log p / ((p : ℝ) - 1)) := by ring
  rw [hL, hR]
  linarith

/-- **The logarithmic term of a stage.** For the order `T_J = ⌊T / q ^ J⌋` and the grid
`N'_J = q ^ J S + 1`, `T_J log ((L₋₁ + 1) Ξ N'_J) ≤ T (log ((L₋₁ + 1) Ξ (S + 1)) + log q / q)`. -/
private theorem stage_log_term_le {Ξ : ℝ} (hΞ : 1 ≤ Ξ) {q : ℕ} (hq : 1 < q) (L₁ S T J : ℕ) :
    ((T / q ^ J : ℕ) : ℝ) * Real.log ((L₁ + 1) * Ξ * max ((q ^ J * S + 1 : ℕ) : ℝ) 1) ≤
      T * (Real.log ((L₁ + 1) * Ξ * (S + 1)) + Real.log q / q) := by
  set τ : ℝ := T / (q : ℝ) ^ J
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqJ1 : (1 : ℝ) ≤ (q : ℝ) ^ J := one_le_pow₀ hq1
  have hτ0 : 0 ≤ τ := by positivity
  have hτT : τ ≤ T := div_le_self T.cast_nonneg hqJ1
  have hTJ : ((T / q ^ J : ℕ) : ℝ) ≤ τ := natCast_div_pow_le T q J
  have hL : (1 : ℝ) ≤ (L₁ + 1) * Ξ :=
    one_le_mul_of_one_le_of_one_le (by linarith [(L₁.cast_nonneg : (0 : ℝ) ≤ L₁)]) hΞ
  have hN : max ((q ^ J * S + 1 : ℕ) : ℝ) 1 = (q : ℝ) ^ J * S + 1 := by
    push_cast
    exact max_eq_left (by nlinarith)
  -- `log ((L₋₁ + 1) Ξ (q ^ J S + 1)) ≤ log ((L₋₁ + 1) Ξ (S + 1)) + J log q`.
  have hlog : Real.log ((L₁ + 1) * Ξ * max ((q ^ J * S + 1 : ℕ) : ℝ) 1) ≤
      Real.log ((L₁ + 1) * Ξ * (S + 1)) + J * Real.log q := by
    rw [hN, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : (q : ℝ) ^ J * S + 1 ≤ (S + 1) * (q : ℝ) ^ J := by nlinarith
    calc (L₁ + 1) * Ξ * ((q : ℝ) ^ J * S + 1) ≤ (L₁ + 1) * Ξ * ((S + 1) * (q : ℝ) ^ J) := by
          gcongr
      _ = _ := by ring
  have hlog0 : 0 ≤ Real.log ((L₁ + 1) * Ξ * max ((q ^ J * S + 1 : ℕ) : ℝ) 1) := by
    rw [hN]
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hL (by nlinarith))
  have hX₀ : 0 ≤ Real.log ((L₁ + 1) * Ξ * (S + 1)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hL (by linarith))
  have hJτ : (J : ℝ) * τ ≤ T / q := natCast_mul_div_pow_le hq T J
  calc ((T / q ^ J : ℕ) : ℝ) * Real.log ((L₁ + 1) * Ξ * max ((q ^ J * S + 1 : ℕ) : ℝ) 1)
      ≤ τ * (Real.log ((L₁ + 1) * Ξ * (S + 1)) + J * Real.log q) :=
        mul_le_mul hTJ hlog hlog0 hτ0
    _ = τ * Real.log ((L₁ + 1) * Ξ * (S + 1)) + (J * τ) * Real.log q := by ring
    _ ≤ T * Real.log ((L₁ + 1) * Ξ * (S + 1)) + (T / q) * Real.log q := by gcongr
    _ = _ := by ring

/-- **The factorial and radius term of a stage.** For the order `T_J = ⌊T / q ^ J⌋` and the grid
`N'_J = q ^ J S + 1` with `g_J` points prime to `q`, at a stage `J < J₀`,
`(T_J + 1)(θ max(g_J, 1) + (N'_J - 1) / (p - 1)) log p`
`  ≤ (T + q ^ J₀)(S + 1)(θ + 1 / (p - 1)) log p`. -/
private theorem stage_radius_term_le {θ : ℝ} (hθ : 0 ≤ θ) (hp : 1 < p) {q : ℕ} (hq : 1 < q)
    (S T : ℕ) {J J₀ : ℕ} (hJ : J < J₀) :
    (((T / q ^ J : ℕ) : ℝ) + 1) *
        (θ * (max #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) 1 : ℕ) +
          ((q ^ J * S + 1 - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log p ≤
      (T + q ^ J₀) * (S + 1) * (θ + 1 / ((p : ℝ) - 1)) * Real.log p := by
  set τ : ℝ := T / (q : ℝ) ^ J
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hqJ1 : (1 : ℝ) ≤ (q : ℝ) ^ J := one_le_pow₀ hq1
  have hτT : τ ≤ T := div_le_self T.cast_nonneg hqJ1
  have hTJ : ((T / q ^ J : ℕ) : ℝ) ≤ τ := natCast_div_pow_le T q J
  have hp' : 0 ≤ 1 / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  have hg : ((max #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) 1 : ℕ) : ℝ) ≤
      (q : ℝ) ^ J * S + 1 := by
    have : max #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) 1 ≤ q ^ J * S + 1 :=
      max_le ((card_filter_le _ _).trans (card_range _).le) (Nat.le_add_left _ _)
    exact_mod_cast this
  have hN' : ((q ^ J * S + 1 - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ J * S + 1 := by
    rw [Nat.add_sub_cancel]
    push_cast
    linarith
  have hinner : θ * (max #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) 1 : ℕ) +
      ((q ^ J * S + 1 - 1 : ℕ) : ℝ) / ((p : ℝ) - 1) ≤
        ((q : ℝ) ^ J * S + 1) * (θ + 1 / ((p : ℝ) - 1)) := by
    rw [div_eq_mul_one_div _ ((p : ℝ) - 1), mul_add, mul_comm _ θ]
    exact add_le_add (mul_le_mul_of_nonneg_left hg hθ) (mul_le_mul_of_nonneg_right hN' hp')
  -- `(T_J + 1)(q ^ J S + 1) ≤ (T + q ^ J)(S + 1)`, since `T_J q ^ J ≤ T`.
  have houter : (((T / q ^ J : ℕ) : ℝ) + 1) * ((q : ℝ) ^ J * S + 1) ≤
      (T + q ^ J₀) * (S + 1) := by
    have hpow : (q : ℝ) ^ J ≤ (q : ℝ) ^ J₀ := pow_le_pow_right₀ hq1 hJ.le
    have hτq : τ * (q : ℝ) ^ J = T := div_mul_cancel₀ _ (by positivity)
    calc (((T / q ^ J : ℕ) : ℝ) + 1) * ((q : ℝ) ^ J * S + 1) ≤
          (τ + 1) * ((q : ℝ) ^ J * S + 1) := by
          gcongr
      _ = T * S + τ + (q : ℝ) ^ J * S + 1 := by rw [← hτq]; ring
      _ ≤ T * S + T + (q : ℝ) ^ J₀ * S + (q : ℝ) ^ J₀ := by
          gcongr
          exact hqJ1.trans hpow
      _ = _ := by ring
  calc _ ≤ (((T / q ^ J : ℕ) : ℝ) + 1) * (((q : ℝ) ^ J * S + 1) * (θ + 1 / ((p : ℝ) - 1))) *
        Real.log p := by gcongr
    _ = ((((T / q ^ J : ℕ) : ℝ) + 1) * ((q : ℝ) ^ J * S + 1)) * (θ + 1 / ((p : ℝ) - 1)) *
        Real.log p := by ring
    _ ≤ _ := by gcongr

/-- **The second stage exponent.** For the grids `N'_J = q ^ J S + 1` and the orders
`T_J = ⌊T / q ^ J⌋`, the terms of the second stage inequality of
`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin` that depend on the stage are at
most `T (log ((L₋₁ + 1) Ξ (S + 1)) + log q / q) + (T + q ^ J₀)(S + 1)(θ + 1 / (p - 1)) log p` for
every stage `J < J₀`; the remaining terms `r ≤ r'`, `c` and `ξ` are carried along. -/
private theorem stage_second_exponent_le {θ Ξ r r' c ξ : ℝ} (hθ : 0 ≤ θ) (hΞ : 1 ≤ Ξ)
    (hp : 1 < p) {q : ℕ} (hq : 1 < q) (L₁ S T : ℕ) {J J₀ : ℕ} (hJ : J < J₀) (hr : r ≤ r') :
    r + c + ((T / q ^ J : ℕ) : ℝ) * Real.log ((L₁ + 1) * Ξ * max ((q ^ J * S + 1 : ℕ) : ℝ) 1) +
        ξ + (((T / q ^ J : ℕ) : ℝ) + 1) *
          (θ * (max #((range (q ^ J * S + 1)).filter (¬q ∣ ·)) 1 : ℕ) +
            ((q ^ J * S + 1 - 1 : ℕ) : ℝ) / ((p : ℝ) - 1)) * Real.log p ≤
      r' + c + T * (Real.log ((L₁ + 1) * Ξ * (S + 1)) + Real.log q / q) + ξ +
        (T + q ^ J₀) * (S + 1) * (θ + 1 / ((p : ℝ) - 1)) * Real.log p := by
  have h₁ := stage_log_term_le hΞ hq L₁ S T J
  have h₂ := stage_radius_term_le hθ hp hq S T hJ
  linarith

/-- **The counting inequality at the last stage.** For the grid `N'_{J₀} = q ^ J₀ S + 1` and the
order `T_{J₀} = ⌊T / q ^ J₀⌋`, the real inequality
`(L₋₁ + 1)(L₀ + 1) < (1 - 1 / q) S (T - ∑ j, L_j)` implies the counting inequality
`(L₋₁ + 1)(L₀ + 1) < (T_{J₀} + 1 - ∑ j, ⌊L_j / q ^ J₀⌋) g_{J₀}`. -/
private theorem mul_lt_sub_mul_card_of_lt {ι : Type*} [Fintype ι] {q : ℕ} (hq : 1 < q)
    {L₁ L₀ S T : ℕ} (L : ι → ℕ) (J₀ : ℕ)
    (h : ((L₁ + 1) * (L₀ + 1) : ℝ) < (1 - 1 / (q : ℝ)) * S * (T - ∑ j, (L j : ℝ))) :
    (L₁ + 1) * (L₀ + 1) <
      (T / q ^ J₀ + 1 - ∑ j, L j / q ^ J₀) * #((range (q ^ J₀ * S + 1)).filter (¬q ∣ ·)) := by
  have hqJ : (0 : ℝ) < (q : ℝ) ^ J₀ := by positivity
  have hs : 0 ≤ (1 - 1 / (q : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast hq.le
  have hL : (0 : ℝ) < (L₁ + 1) * (L₀ + 1) := by positivity
  -- The real difference `T - ∑ j, L_j` is positive.
  have hdiff : 0 < (T : ℝ) - ∑ j, (L j : ℝ) := by
    by_contra! h'
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs S.cast_nonneg) h'
    linarith
  have hsum : ((∑ j, L j / q ^ J₀ : ℕ) : ℝ) ≤ (∑ j, (L j : ℝ)) / q ^ J₀ := by
    push_cast
    rw [sum_div]
    exact sum_le_sum fun j _ ↦ natCast_div_pow_le (L j) q J₀
  have hT₀ := Nat.cast_div_cast_lt_cast_div_add_one (α := ℝ) T (q ^ J₀)
  rw [Nat.cast_pow] at hT₀
  -- So the natural subtraction `T_{J₀} + 1 - ∑ j, ⌊L_j / q ^ J₀⌋` does not truncate.
  have hle : ∑ j, L j / q ^ J₀ ≤ T / q ^ J₀ + 1 := by
    have : ((∑ j, L j / q ^ J₀ : ℕ) : ℝ) < ((T / q ^ J₀ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact hsum.trans_lt (lt_trans (div_lt_div_of_pos_right (by linarith) hqJ) hT₀)
    exact_mod_cast this.le
  have hD : ((T : ℝ) - ∑ j, (L j : ℝ)) / q ^ J₀ ≤
      ((T / q ^ J₀ + 1 - ∑ j, L j / q ^ J₀ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    push_cast at hsum
    linarith
  have key : (1 - 1 / (q : ℝ)) * S * (T - ∑ j, (L j : ℝ)) ≤
      ((T / q ^ J₀ + 1 - ∑ j, L j / q ^ J₀ : ℕ) : ℝ) *
        #((range (q ^ J₀ * S + 1)).filter (¬q ∣ ·)) := by
    calc (1 - 1 / (q : ℝ)) * S * (T - ∑ j, (L j : ℝ)) =
          (((T : ℝ) - ∑ j, (L j : ℝ)) / q ^ J₀) * ((1 - 1 / (q : ℝ)) * ((q : ℝ) ^ J₀ * S)) := by
          field_simp
      _ ≤ _ := mul_le_mul hD (by
            have h := Nat.one_sub_one_div_mul_le_card_range_add_one_filter_not_dvd (α := ℝ)
              (q ^ J₀ * S) q
            rwa [Nat.cast_mul, Nat.cast_pow] at h) (by positivity) (Nat.cast_nonneg _)
  have : (((L₁ + 1) * (L₀ + 1) : ℕ) : ℝ) < ((T / q ^ J₀ + 1 - ∑ j, L j / q ^ J₀ : ℕ) : ℝ) *
      #((range (q ^ J₀ * S + 1)).filter (¬q ∣ ·)) := by
    push_cast
    exact h.trans_le key
  exact_mod_cast this

/-- **The height terms of a stage.** For the grid `N'_{J+1} = q ^ (J + 1) S + 1` and nonnegative
heights `h_j`, `(N'_{J+1} / q) k ∑ j, ⌊L_j / q ^ J⌋ h_j ≤ (S + 1 / q) k ∑ j, L_j h_j`. -/
private theorem stage_height_le {ι : Type*} [Fintype ι] (k : ℕ) {q : ℕ} (hq : 1 < q) (S : ℕ)
    (L : ι → ℕ) (h : ι → ℝ) (hh : ∀ j, 0 ≤ h j) (J : ℕ) :
    ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q * (k : ℝ) * ∑ j, ((L j / q ^ J : ℕ) : ℝ) * h j ≤
      ((S : ℝ) + 1 / q) * (k : ℝ) * ∑ j, (L j : ℝ) * h j := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  simp only [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hf := natCast_div_pow_le (L j) q J
  have hterm : ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q * ((L j / q ^ J : ℕ) : ℝ) ≤
      ((S : ℝ) + 1 / q) * L j := by
    calc ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q * ((L j / q ^ J : ℕ) : ℝ)
        ≤ ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q * (L j / (q : ℝ) ^ J) := by gcongr
      _ = S * L j + L j / (q : ℝ) ^ (J + 1) := by
        push_cast
        field_simp
        ring
      _ ≤ S * L j + L j / q := by
        gcongr
        exact le_self_pow₀ hqR (Nat.succ_ne_zero J)
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_right hterm (mul_nonneg (Nat.cast_nonneg k) (hh j))
  linarith

/-- **The arithmetic exponent of a stage.** For the grids `N'_J = q ^ J S + 1`, the orders
`T_J = ⌊T / q ^ J⌋` and the cross-term bounds `A / q ^ J`, the arithmetic exponent `Z_J` of the
stage `J < J₀` (see `TauCeti.Yu.exists_exp_neg_le_mul_norm_prod_zpow_sub_one_of_finrank_adjoin`)
is at most the stage-independent exponent obtained by replacing `q ^ (J + 1)` with `q ^ J₀`,
`N'_{J+1} / q ^ (J + 1)` with `S + 1`, the factor `e ^ T_{J+1} (1 + (n - 1) A / q ^ J / T_{J+1})`
`^ T_{J+1}` with its value `e ^ T' (1 + (n - 1) A / T') ^ T'` at `T' = ⌊T / q⌋`, and
`(N'_{J+1} / q) ⌊L_j / q ^ J⌋` with `(S + 1 / q) L_j`. Here `N`, `M₁`, `k`, `P` and `H₀` stand
for the degree, the number of indices, `p ^ κ`, the coefficient bound and the height terms that
do not depend on the stage. -/
private theorem arithmetic_exponent_le {ι : Type*} [Fintype ι] (N M₁ k : ℕ) {P P' A H₀ : ℝ}
    (hPP : P = P') (hP : 0 ≤ P') (hnA : 0 ≤ Fintype.card ι * A) {q : ℕ} (hq : 1 < q)
    (L₁ L₀ S T : ℕ) {J J₀ : ℕ} (hJ : J < J₀) (L : Option ι → ℕ) (h : Option ι → ℝ)
    (hh : ∀ j, 0 ≤ h j) :
    (N : ℝ) * Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) *
        (M₁ : ℝ) * P *
        ((Real.exp 1 * (2 + ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^
            ((L₁ + 1) * (L₀ + 1)) *
          (Real.exp ((T / q ^ (J + 1) : ℕ) : ℝ) *
            (1 + Fintype.card ι * (A / (q : ℝ) ^ J) / ((T / q ^ (J + 1) : ℕ) : ℝ)) ^
              (T / q ^ (J + 1)))))) +
      (((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q * (k : ℝ) * ∑ j, ((L j / q ^ J : ℕ) : ℝ) * h j + H₀) ≤
    (N : ℝ) * Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ J₀) ^ ((L₁ + 1) * (L₀ + 1)) *
        (M₁ : ℝ) * P' *
        ((Real.exp 1 * (2 + ((S : ℝ) + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          (Real.exp (T / q : ℕ) * (1 + Fintype.card ι * A / (T / q : ℕ)) ^ (T / q))))) +
      (((S : ℝ) + 1 / q) * (k : ℝ) * ∑ j, (L j : ℝ) * h j + H₀) := by
  subst hPP
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqJ : (0 : ℝ) < (q : ℝ) ^ (J + 1) := by positivity
  -- The polynomial factors.
  have hS : ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q ^ (J + 1) ≤ S + 1 := by
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ hqJ.ne']
    gcongr
    exact div_le_one_of_le₀ (one_le_pow₀ hqR) hqJ.le
  have hTq : T / q ^ (J + 1) ≤ T / q :=
    Nat.div_le_div_left (by simpa using Nat.pow_le_pow_right hq0 (Nat.succ_le_succ J.zero_le))
      hq0
  have hx0 : 0 ≤ Fintype.card ι * (A / (q : ℝ) ^ J) := by
    rw [mul_div_assoc']
    exact div_nonneg hnA (by positivity)
  have hpow : (1 + Fintype.card ι * (A / (q : ℝ) ^ J) / ((T / q ^ (J + 1) : ℕ) : ℝ)) ^
      (T / q ^ (J + 1)) ≤ (1 + Fintype.card ι * A / (T / q : ℕ)) ^ (T / q) := by
    have hx : Fintype.card ι * (A / (q : ℝ) ^ J) ≤ Fintype.card ι * A := by
      rw [mul_div_assoc']
      exact div_le_self hnA (one_le_pow₀ hqR)
    exact (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hx0 (Nat.cast_nonneg _)))
      (add_le_add le_rfl (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _))) _).trans
        (one_add_div_pow_le_one_add_div_pow hnA hTq)
  have hprod : (L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ (J + 1)) ^ ((L₁ + 1) * (L₀ + 1)) * (M₁ : ℝ) * P *
        ((Real.exp 1 * (2 + ((q ^ (J + 1) * S + 1 : ℕ) : ℝ) / q ^ (J + 1) / (L₁ + 1))) ^
            ((L₁ + 1) * (L₀ + 1)) *
          (Real.exp ((T / q ^ (J + 1) : ℕ) : ℝ) *
            (1 + Fintype.card ι * (A / (q : ℝ) ^ J) / ((T / q ^ (J + 1) : ℕ) : ℝ)) ^
              (T / q ^ (J + 1)))) ≤
      (L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ J₀) ^ ((L₁ + 1) * (L₀ + 1)) * (M₁ : ℝ) * P *
        ((Real.exp 1 * (2 + ((S : ℝ) + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
          (Real.exp (T / q : ℕ) * (1 + Fintype.card ι * A / (T / q : ℕ)) ^ (T / q))) := by
    gcongr
    exact hJ
  have hH := stage_height_le k hq S L h hh J
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log
    (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl hprod)) (Nat.cast_nonneg _))
    (add_le_add hH le_rfl)

variable [Fact p.Prime] {ι D : Type*} [Fintype ι] [Fintype D] {K : Type*} [NormedField K]
  [NormedAlgebra ℚ_[p] K]

/-- **Yu's Proposition 2.1 on the geometric schedule.** Under the hypotheses of
`TauCeti.Yu.rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin`, take the grids
`N'_J = q ^ J S + 1` and the orders `T_J = ⌊T / q ^ J⌋` at the stages `J < J₀`, and write
`θ = theta p e`, `n - 1` for the number of indices `j : ι`. Suppose the counting inequality
`(L₋₁ + 1)(L₀ + 1) < (1 - 1 / q) S (T - ∑ j : ι, L_j)` and the equation deficit
`c₀ G₀ (S - ⌊S / q⌋) binom(T + n, n) ≤ (L₋₁ + 1)(L₀ + 1) ∏ j, (L_j + 1 - G₀)` for the constant
`c₀ > 1` of the hypothesis `hc₀`. Let `P = X₀ ^ (1 / (c₀ - 1))` be Yu's coefficient bound, where

`X₀ = [E : ℚ](L₋₁ + 1)(L₀ + 1) ∏ j, (L_j + 1) Θ ^ T (e (2 + S / (L₋₁ + 1))) ^ ((L₋₁ + 1)(L₀ + 1))`
`  (1 + (n - 1) A / T) ^ T exp(∑ j, (p ^ κ S L_j + M) V_j)`

is the bound of `TauCeti.Yu.exists_auxiliaryCoefficients` for the grid and order of stage `0`,
and let

`Z = [F : ℚ] log max(1, (L₋₁ + 1)! ^ (L₀ + 1) (q ^ J₀) ^ ((L₋₁ + 1)(L₀ + 1))`
`  [E : ℚ](L₋₁ + 1)(L₀ + 1) ∏ j, (L_j + 1) P (e (2 + (S + 1) / (L₋₁ + 1))) ^ ((L₋₁ + 1)(L₀ + 1))`
`  e ^ T' (1 + (n - 1) A / T') ^ T')`
`  + (S + 1 / q) p ^ κ ∑ j, L_j h(β_j) + (max_d e₀(d)) h(δ) + M ∑ j, h(β_j)`

with `T' = ⌊T / q⌋`, which bounds the arithmetic exponent of every stage. Here `h` is
`Height.logHeight₁` in `F`, the logarithmic height relative to `F`, which is `[F : ℚ]` times the
absolute logarithmic height bounded by `V` in `hV`. If

`log C + ((L₀ + 1)(L₋₁ + 1) - (1 - 1 / q)² S T)(θ + 1 / (p - 1)) log p`
`  + (q - 1)((T + 1)(log (S + 1) + (1 + 1 / (p - 1)) log p) + (T / q + J₀) log q) < -ρ Z`

and

`ρ Z + log C + T (log ((L₋₁ + 1) Ξ (S + 1)) + log q / q) + log Ξ`
`  + (T + q ^ J₀)(S + 1)(θ + 1 / (p - 1)) log p < U log p`,

then `p ^ (-U) < ‖∏ j, σ(β_j) ^ b_j - 1‖`, that is, `ord_p Ψ < U` for the valuation normalized by
`ord_p p = 1`. Every inequality assumed is independent of the stage. -/
theorem rpow_neg_lt_norm_prod_zpow_sub_one_of_geometric_schedule
    [CompleteSpace K]
    {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    [Algebra E K] (σ : F →+* K) (hσE : ∀ z, σ (algebraMap E F z) = algebraMap E K z)
    (w : FinitePlace F) {ρ : ℝ}
    (hσ : ∀ z, w z ^ ρ ≤ ‖σ z‖) {δ : E} (hδ : IsOfFinOrder δ)
    (β : Option ι → E) {V : Option ι → ℝ} (hV : ∀ j, absLogHeight₁ (β j) ≤ V j)
    (e₀ : D → ℕ) (k : D → Option ι → ℕ) {M : ℕ} (hk : ∀ d j, k d j ≤ M)
    (hD : Fintype.card D = Module.finrank ℚ E)
    (hξ : LinearIndependent ℚ fun d ↦ algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))
    {C : ℝ} (hCξ : ∀ d, ‖σ (algebraMap E F (δ ^ e₀ d * ∏ j, β j ^ k d j))‖ ≤ C)
    {ζ : F} {a G₀ G₁ q : ℕ}
    (hG₀ : 0 < G₀) (hG₁ : G₁ ∣ G₀) (hζG : ζ ^ G₀ = algebraMap E F δ ^ a)
    {e : ℕ} (he : 0 < e) {G : ℕ} (hζ : ζ ^ G = 1) (r r' : Option ι → ℕ)
    (hr : ∀ j, r j ≡ p ^ kappa p e * r' j [MOD G])
    (hβζ : ∀ j, ‖σ (algebraMap E F (β j)) * σ ζ ^ r' j - 1‖ ≤ (p : ℝ) ^ (-(e : ℝ)⁻¹))
    (hq : p.Coprime q) (hqp : q.Prime) {γ : Option ι → F} (hγ : ∀ j, ‖σ (γ j) - 1‖ < 1)
    (hγq : ∀ j, γ j ^ q = algebraMap E F (β j) ^ p ^ kappa p e * ζ ^ r j)
    {y : Option ι → F} {ε : F} (hγy : ∀ j, γ j = y j * ε ^ r j) (hG₁q : G₁.Coprime q)
    {x : Option ι → K} (hx : ∀ j, algebraMap E K (β j) = x j ^ q)
    (hy : ∀ j, σ (y j) = x j ^ p ^ kappa p e)
    {u : ℕ} {ζq : E} (hζq : IsPrimitiveRoot ζq (q ^ u)) (hu2 : q = 2 → u ≠ 1)
    {x₀ : K} {k₀ : ℕ} {d₀ : E} (hx₀ : algebraMap E K (ζq ^ k₀ * d₀ ^ q) = x₀ ^ q)
    (hdeg : Module.finrank E (adjoin E (insert x₀ (Set.range x))) =
      q ^ (Fintype.card ι + 2))
    {m : ℕ} (hε : (σ ε ^ G₁) ^ q ^ m = algebraMap E K ζq)
    {b : Option ι → ℤ} (hb : (b none : K) ≠ 0)
    (hb_le : ∀ j : ι, ‖(b (some j) : K)‖ ≤ ‖(b none : K)‖)
    (L₁ L₀ : ℕ) (L : Option ι → ℕ) {A : ℝ}
    (hA : ∀ j : ι, |(b none : ℝ)| * L (some j) + |(b (some j) : ℝ)| * L none ≤ A)
    {J₀ : ℕ} (hJ₀ : L none < q ^ J₀)
    {Ξ : ℝ} (hΞ : 1 ≤ Ξ) (hΞb : (p : ℝ) ^ (-theta p e) ≤ Ξ * ‖(b none : K)‖) (S T : ℕ)
    (hcount : ((L₁ + 1) * (L₀ + 1) : ℝ) < (1 - 1 / (q : ℝ)) * S * (T - ∑ j : ι, (L (some j) : ℝ)))
    {c₀ : ℝ} (hc₀ : 1 < c₀)
    (hdeficit : c₀ * G₀ * ((S - S / q : ℕ) : ℝ) *
      (T + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ))
    {Θ : ℝ} (hΘ : (Nat.lcmUpto (L₁ + 1) : ℝ) ≤ Θ) (hΘe : Real.exp 1 ≤ Θ) :
    let P := ((((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) *
      (Θ ^ T * (Real.exp 1 * (2 + (S : ℝ) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
        (1 + Fintype.card ι * A / T) ^ T)) *
      Real.exp (∑ j, ((p ^ kappa p e * S * L j + M : ℕ) : ℝ) * V j)) ^ (c₀ - 1)⁻¹
    let Z : ℝ := Module.finrank ℚ F *
        Real.log (max 1 ((L₁ + 1)! ^ (L₀ + 1) * ((q : ℝ) ^ J₀) ^ ((L₁ + 1) * (L₀ + 1)) *
          ((Module.finrank ℚ E * ((L₁ + 1) * (L₀ + 1) * ∏ j, (L j + 1)) : ℕ) : ℝ) * P *
          ((Real.exp 1 * (2 + ((S : ℝ) + 1) / (L₁ + 1))) ^ ((L₁ + 1) * (L₀ + 1)) *
            (Real.exp (T / q : ℕ) * (1 + Fintype.card ι * A / (T / q : ℕ)) ^ (T / q))))) +
      (((S : ℝ) + 1 / q) * ((p ^ kappa p e : ℕ) : ℝ) * ∑ j, (L j : ℝ) *
          Height.logHeight₁ (algebraMap E F (β j)) +
        ∑ o : Option (Option ι), ((o.elim (univ.sup e₀) (fun _ ↦ M) : ℕ) : ℝ) *
          Height.logHeight₁ (o.elim (algebraMap E F δ) (algebraMap E F ∘ β)))
    Real.log C + ((L₀ + 1) * (L₁ + 1) * (theta p e + 1 / ((p : ℝ) - 1)) -
        (1 - 1 / (q : ℝ)) ^ 2 * (theta p e + 1 / ((p : ℝ) - 1)) * S * T) * Real.log p +
      ((q : ℝ) - 1) * ((T + 1) * (Real.log (S + 1) + (1 + 1 / ((p : ℝ) - 1)) * Real.log p) +
        (T / q + J₀) * Real.log q) <
        -(ρ * Z) →
    ∀ {U : ℝ}, ρ * Z + Real.log C + T * (Real.log ((L₁ + 1) * Ξ * (S + 1)) + Real.log q / q) +
        Real.log Ξ + (T + q ^ J₀) * (S + 1) * (theta p e + 1 / ((p : ℝ) - 1)) * Real.log p <
          U * Real.log p →
    (p : ℝ) ^ (-U) < ‖∏ j, σ (algebraMap E F (β j)) ^ b j - 1‖ := by
  intro P Z hfirst U hU
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq1 : 1 < q := hqp.one_lt
  have hq0 : 0 < q := hqp.pos
  have hρ : 0 < ρ := w.pos_of_forall_rpow_le_norm σ hσ
  have hθ : 0 ≤ theta p e := (theta_pos he).le
  have hnA := card_mul_nonneg hA
  have hP : 0 ≤ P := by
    have := (Real.exp_pos 1).le.trans hΘe
    positivity
  -- The cross terms of stage `J` are bounded by `A / q ^ J`.
  have hA' : ∀ J < J₀, ∀ j : ι, |(b none : ℝ)| * (L (some j) / q ^ J : ℕ) +
      |(b (some j) : ℝ)| * (L none / q ^ J : ℕ) ≤ A / (q : ℝ) ^ J := by
    intro J _ j
    have hdiv (l : ℕ) : ((l / q ^ J : ℕ) : ℝ) * (q : ℝ) ^ J ≤ l :=
      (le_div_iff₀ (by positivity)).1 (natCast_div_pow_le l q J)
    rw [le_div_iff₀ (by positivity), add_mul, mul_assoc, mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hdiv _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hdiv _) (abs_nonneg _))).trans (hA j)
  -- The orders decrease.
  have hT : ∀ J < J₀, T / q ^ (J + 1) ≤ T / q ^ J := fun J _ ↦
    Nat.div_le_div_left (Nat.pow_le_pow_right hq0 J.le_succ) (pow_pos hq0 J)
  have hcount' := mul_lt_sub_mul_card_of_lt hq1 (fun j ↦ L (some j)) J₀ hcount
  -- The initial equation deficit.
  have hdeficit' : c₀ * G₀ * #((range (q ^ 0 * S + 1)).filter (¬q ∣ ·)) *
      (T / q ^ 0 + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) ≤
        (L₁ + 1) * (L₀ + 1) * ∏ j, ((L j + 1 - G₀ : ℕ) : ℝ) := by
    have hcard := Nat.range_add_one_filter_not_dvd_card_add_div S q
    rw [pow_zero, one_mul, Nat.div_one, show #((range (S + 1)).filter (¬q ∣ ·)) = S - S / q by
      omega]
    exact hdeficit
  refine rpow_neg_lt_norm_prod_zpow_sub_one_of_finrank_adjoin σ hσE w hσ hδ β hV e₀ k hk hD hξ
    hCξ hG₀ hG₁ hζG he hζ r r' hr hβζ hq hqp hγ hγq hγy hG₁q hx hy hζq hu2 hx₀ hdeg hε hb hb_le
    L₁ L₀ L hA hJ₀ (fun J ↦ A / (q : ℝ) ^ J) hA' hΞ hΞb (fun J ↦ q ^ J * S + 1)
    (fun J ↦ T / q ^ J) hT hcount' hc₀ hdeficit' hΘ hΘe ?_ ?_
  -- Both stage inequalities follow from the uniform ones, with `Z_J ≤ Z` at every stage.
  · intro J hJ
    simp only [Z] at hfirst
    refine lt_of_le_of_lt ?_ (hfirst.trans_le (neg_le_neg (mul_le_mul_of_nonneg_left
      (arithmetic_exponent_le _ _ _ ?_ hP hnA hq1 L₁ L₀ S T hJ L _
        fun _ ↦ Height.zero_le_logHeight₁ _) hρ.le)))
    · rw [add_assoc]
      exact add_le_add le_rfl (stage_first_exponent_le hθ hp1 hq1 S T hJ)
    · simp only [P, pow_zero, one_mul, Nat.add_sub_cancel, Nat.div_one]
  · intro J hJ
    simp only [Z] at hU
    refine (stage_second_exponent_le hθ hΞ hp1 hq1 L₁ S T hJ (mul_le_mul_of_nonneg_left
      (arithmetic_exponent_le _ _ _ ?_ hP hnA hq1 L₁ L₀ S T hJ L _
        fun _ ↦ Height.zero_le_logHeight₁ _) hρ.le)).trans_lt hU
    simp only [P, pow_zero, one_mul, Nat.add_sub_cancel, Nat.div_one]

end TauCeti.Yu
