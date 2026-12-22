/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.Online.Regret
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Normed.Module.RademacherSum.SimpleRandomWalk
import Mathlib.Algebra.Order.Module.Basic

/-!
# A lower bound on the regret of online linear optimization

No deterministic strategy for online linear optimization has regret `o(√T)` uniformly over the
loss sequences: for any two points `v`, `w` of a real inner product space, any `L ≥ 0` and any
strategy `A`, which plays `A t (g 0, …, g (t - 1))` at round `t` after seeing the gradients of the
earlier rounds, some gradients `g t` of norm at most `L` force regret at least
`L ‖v - w‖ √(T / 8)` on the linear losses `⟪g t, ·⟫` against `v` or against `w`. Online gradient
descent has regret at most `L ‖v - w‖ √T` on the segment from `w` to `v`
(`TauCeti.OnlineConvexOptimization.regret_ogd_le_mul_sqrt`), so the order `√T` is optimal.

The gradients are random signs times the fixed vector `(L / ‖v - w‖) • (v - w)`. The play of round
`t` depends only on the signs of the earlier rounds, so its loss averages to `0` over the sign of
round `t`. The larger of the regrets against `v` and against `w` is their mean, which therefore
averages to `0`, plus `(L ‖v - w‖ / 2) |S|`, where `S` is the sum of the `T` signs. Khintchine's
inequality with equal coefficients, `√(T / 2) ≤ 𝔼 |S|`
(`TauCeti.sqrt_card_div_two_le_expect_abs_sum_units`), bounds the average of the larger regret
below, and some sign vector attains at least the average.

## Main results

* `TauCeti.OnlineConvexOptimization.exists_regret_ge_abs_inner_mul_expect`: for any vector `a`,
  gradients equal to `a` or `-a` force regret at least `|⟪a, v - w⟫| / 2` times the average of
  `|∑ i, εᵢ|` over the signs of the `T` rounds.
* `TauCeti.OnlineConvexOptimization.exists_regret_ge`: the lower bound `L ‖v - w‖ √(T / 8)`.

## References

* F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213, Theorem 5.1.
* E. Hazan, *Introduction to online convex optimization*, 2nd ed., MIT Press, 2022, Theorem 3.2.
-/

public section

open Finset
open scoped BigOperators RealInnerProductSpace

namespace TauCeti.OnlineConvexOptimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradients `ε t • a` of the rounds `t < T`, and `0` afterwards. -/
private noncomputable def signGrad {T : ℕ} (a : E) (ε : Fin T → ℤˣ) (t : ℕ) : E :=
  if h : t < T then ((ε ⟨t, h⟩ : ℤ) : ℝ) • a else 0

private theorem regret_signGrad (A : (t : ℕ) → (Fin t → E) → E) {T : ℕ} (a : E)
    (ε : Fin T → ℤˣ) (u : E) :
    regret (fun t y ↦ ⟪signGrad a ε t, y⟫) (fun t ↦ A t fun s ↦ signGrad a ε s) T u =
      ∑ i : Fin T, ((ε i : ℤ) : ℝ) * (⟪a, A i fun s ↦ signGrad a ε s⟫ - ⟪a, u⟫) := by
  rw [regret_def, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [signGrad, real_inner_smul_left, mul_sub]

/-- Flipping the sign of round `i` does not change the gradients of earlier rounds. -/
private theorem signGrad_mulSingle_of_lt {T : ℕ} (a : E) (ε : Fin T → ℤˣ) (i : Fin T) {s : ℕ}
    (hs : s < i) : signGrad a (Pi.mulSingle i (-1) * ε) s = signGrad a ε s := by
  have hsT : s < T := hs.trans i.isLt
  have hne : (⟨s, hsT⟩ : Fin T) ≠ i := fun h ↦ by simp [← h] at hs
  simp [signGrad, hsT, hne]

/-- The gradients of the signs have norm at most `‖a‖`. -/
private theorem norm_signGrad_le {T : ℕ} (a : E) (ε : Fin T → ℤˣ) (t : ℕ) :
    ‖signGrad a ε t‖ ≤ ‖a‖ := by
  unfold signGrad
  split_ifs with ht
  · rcases Int.units_eq_one_or (ε ⟨t, ht⟩) with h | h <;> simp [h]
  · simp

/-- Averaged over the signs, the regret on the gradients of the signs against the better of `v`
and `w` is `⟪a, v - w⟫ / 2` times the average of `|∑ i, εᵢ|`, when `⟪a, v - w⟫ ≥ 0`. -/
private theorem expect_max_regret_signGrad (A : (t : ℕ) → (Fin t → E) → E) {T : ℕ} {a v w : E}
    (hav : 0 ≤ ⟪a, v - w⟫) :
    𝔼 ε : Fin T → ℤˣ,
        max (regret (fun t y ↦ ⟪signGrad a ε t, y⟫) (fun t ↦ A t fun s ↦ signGrad a ε s) T v)
          (regret (fun t y ↦ ⟪signGrad a ε t, y⟫) (fun t ↦ A t fun s ↦ signGrad a ε s) T w) =
      ⟪a, v - w⟫ / 2 * 𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| := by
  set R : (Fin T → ℤˣ) → E → ℝ := fun ε u ↦
    regret (fun t y ↦ ⟪signGrad a ε t, y⟫) (fun t ↦ A t fun s ↦ signGrad a ε s) T u with hR
  -- The larger regret is the mean of the two regrets plus half their difference
  -- `⟪a, v - w⟫ ∑ i, εᵢ`.
  have hmax (ε : Fin T → ℤˣ) : max (R ε v) (R ε w) =
      (R ε v + R ε w) / 2 + ⟪a, v - w⟫ / 2 * |∑ i, ((ε i : ℤ) : ℝ)| := by
    have hdiff : R ε w - R ε v = ⟪a, v - w⟫ * ∑ i, ((ε i : ℤ) : ℝ) := by
      simp only [hR, regret_signGrad, ← sum_sub_distrib, mul_sum, inner_sub_right]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ, hdiff, abs_mul, abs_of_nonneg hav, smul_eq_mul]
    ring
  -- The mean of the two regrets averages to `0`: the play of round `i` does not depend on `ε i`.
  have hsum : 𝔼 ε : Fin T → ℤˣ, (R ε v + R ε w) = 0 := by
    simp only [hR, regret_signGrad, ← sum_add_distrib, ← mul_add]
    rw [expect_sum_comm]
    refine sum_eq_zero fun i _ ↦ expect_units_apply_mul_eq_zero i fun ε ↦ ?_
    rw [congrArg (A i) (funext fun s ↦ signGrad_mulSingle_of_lt a ε i s.isLt)]
  refine (expect_congr rfl fun ε _ ↦ hmax ε).trans ?_
  rw [expect_add_distrib, ← expect_div, hsum, ← mul_expect]
  ring

/-- Let `v`, `w` be points of a real inner product space, `a` a vector, and `A` a deterministic
strategy, which plays `A t (g 0, …, g (t - 1))` at round `t`. For every `T` there are gradients
`g t` of norm at most `‖a‖`, equal to `a` or `-a` in the rounds `t < T`, and a comparator
`u ∈ {v, w}` such that the regret of `A` on the linear losses `⟪g t, ·⟫` against `u` after `T`
rounds is at least `|⟪a, v - w⟫| / 2` times the average of `|ε₀ + ⋯ + ε_{T-1}|` over the `2 ^ T`
sign vectors. -/
theorem exists_regret_ge_abs_inner_mul_expect (a v w : E) (A : (t : ℕ) → (Fin t → E) → E)
    (T : ℕ) :
    ∃ g : ℕ → E, (∀ t, ‖g t‖ ≤ ‖a‖) ∧ (∀ t < T, g t = a ∨ g t = -a) ∧ ∃ u ∈ ({v, w} : Set E),
      |⟪a, v - w⟫| / 2 * 𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| ≤
        regret (fun t y ↦ ⟪g t, y⟫) (fun t ↦ A t fun s ↦ g s) T u := by
  -- Replacing `a` by `-a` if necessary, `⟪a, v - w⟫` is nonnegative.
  obtain ⟨b, hb, hba, hbv⟩ : ∃ b : E, ‖b‖ = ‖a‖ ∧ (b = a ∨ b = -a) ∧
      ⟪b, v - w⟫ = |⟪a, v - w⟫| := by
    rcases le_total 0 ⟪a, v - w⟫ with h | h
    · exact ⟨a, rfl, .inl rfl, (abs_of_nonneg h).symm⟩
    · exact ⟨-a, norm_neg a, .inr rfl, by rw [inner_neg_left, abs_of_nonpos h]⟩
  -- Some sign vector attains at least the average of the larger regret.
  obtain ⟨ε, -, hε⟩ := exists_le_of_le_expect univ_nonempty
    (expect_max_regret_signGrad (T := T) A (hbv ▸ abs_nonneg _)).ge
  rw [hbv] at hε
  refine ⟨signGrad b ε, fun t ↦ hb ▸ norm_signGrad_le b ε t, fun t ht ↦ ?_, ?_⟩
  · rcases Int.units_eq_one_or (ε ⟨t, ht⟩) with h | h <;> rcases hba with rfl | rfl <;>
      simp [signGrad, ht, h]
  rcases le_max_iff.1 hε with h | h
  · exact ⟨v, by simp, h⟩
  · exact ⟨w, by simp, h⟩

/-- **The lower bound for online linear optimization.** Let `v`, `w` be points of a real inner
product space, `L ≥ 0`, and `A` a deterministic strategy, which plays `A t (g 0, …, g (t - 1))` at
round `t`. For every `T` there are gradients `g t` of norm at most `L` and a comparator
`u ∈ {v, w}` such that the regret of `A` on the linear losses `⟪g t, ·⟫` against `u` after `T`
rounds is at least `L ‖v - w‖ √(T / 8)`. -/
theorem exists_regret_ge (v w : E) {L : ℝ} (hL : 0 ≤ L) (A : (t : ℕ) → (Fin t → E) → E)
    (T : ℕ) :
    ∃ g : ℕ → E, (∀ t, ‖g t‖ ≤ L) ∧ ∃ u ∈ ({v, w} : Set E),
      L * ‖v - w‖ * √(T / 8 : ℝ) ≤ regret (fun t y ↦ ⟪g t, y⟫) (fun t ↦ A t fun s ↦ g s) T u := by
  rcases eq_or_ne v w with rfl | hvw
  · exact ⟨0, fun _ ↦ by simpa using hL, v, by simp, by simp [regret_def]⟩
  have hd : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  -- The gradients are random signs times `a`, of norm `L` and pointing from `w` to `v`.
  set a : E := (L / ‖v - w‖) • (v - w) with ha
  have hna : ‖a‖ = L := by
    rw [ha, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  have hav : ⟪a, v - w⟫ = L * ‖v - w‖ := by
    rw [ha, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hsqrt : √(T / 8 : ℝ) ≤ √(T / 2 : ℝ) / 2 := by
    rw [Real.sqrt_le_iff, div_pow, Real.sq_sqrt (by positivity)]
    constructor <;> [positivity; linarith]
  have hS := sqrt_card_div_two_le_expect_abs_sum_units (ι := Fin T)
  rw [Fintype.card_fin] at hS
  obtain ⟨g, hg, -, u, hu, h⟩ := exists_regret_ge_abs_inner_mul_expect a v w A T
  refine ⟨g, fun t ↦ hna ▸ hg t, u, hu, le_trans ?_ h⟩
  rw [hav, abs_of_nonneg (by positivity)]
  calc L * ‖v - w‖ * √(T / 8 : ℝ) ≤ L * ‖v - w‖ * (√(T / 2 : ℝ) / 2) := by gcongr
    _ = L * ‖v - w‖ / 2 * √(T / 2 : ℝ) := by ring
    _ ≤ _ := by gcongr

end TauCeti.OnlineConvexOptimization
