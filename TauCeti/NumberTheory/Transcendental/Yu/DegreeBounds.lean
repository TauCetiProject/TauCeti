/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.Count

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree box of Yu's auxiliary function

For positive height bounds `V j`, Yu chooses
`L j = ⌊Y / (c₁ c₂ n p ^ κ S V j)⌋`. The definition `TauCeti.Yu.auxiliaryDegrees`
uses `C = c₁ c₂`, `k = p ^ κ` and `n = Fintype.card ι`.

The weighted sum satisfies `k S ∑ j, L j V j ≤ Y / C`, the height budget (2.34).
The product `∏ j, (L j + 1 - G₀)` controls the number of degree vectors retained in the
congruence-class estimate for the auxiliary coefficients. If
`h G₀ C n k S V j ≤ Y` for every `j`, its lower bound loses at most the factor
`(1 - 1 / h) ^ n`. This is the degree-box factor in the proof of the equation deficit
(2.32); there `h` is Yu's `h₂`, and the reciprocal loss is `1 + ε₁`.
Combining this with `TauCeti.prod_sub_le_mul_card_filter_sum_mul_modEq` bounds the
number of exponent vectors satisfying any solvable linear congruence.

The statements include zero budgets and empty index types. They concern the degree box only;
the grid, derivative order and the other factors of the equation deficit are separate.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113,
  §2.1, (2.26), and §2.2, (2.31), (2.32), (2.34).
-/

public section

open Finset

namespace TauCeti.Yu

variable {ι : Type*} [Fintype ι]

/-- The degrees in Yu's auxiliary box, with `C = c₁ c₂` and `k = p ^ κ`. -/
noncomputable def auxiliaryDegrees (Y C : ℝ) (k S : ℕ) (V : ι → ℝ) (j : ι) : ℕ :=
  ⌊Y / (C * Fintype.card ι * k * S * V j)⌋₊

/-- The defining formula for the degrees in Yu's auxiliary box. -/
theorem auxiliaryDegrees_def (Y C : ℝ) (k S : ℕ) (V : ι → ℝ) (j : ι) :
    auxiliaryDegrees Y C k S V j = ⌊Y / (C * Fintype.card ι * k * S * V j)⌋₊ := (rfl)

/-- Each degree is at most its nonnegative unrounded value. -/
theorem cast_auxiliaryDegrees_le {Y C : ℝ} {k S : ℕ} {V : ι → ℝ} (j : ι)
    (h : 0 ≤ Y / (C * Fintype.card ι * k * S * V j)) :
    (auxiliaryDegrees Y C k S V j : ℝ) ≤ Y / (C * Fintype.card ι * k * S * V j) := by
  rw [auxiliaryDegrees_def]
  exact Nat.floor_le h

/-- A natural number is at most a degree exactly when it is at most its nonnegative
unrounded value. -/
theorem le_auxiliaryDegrees_iff {Y C : ℝ} {k S : ℕ} {V : ι → ℝ} (j : ι)
    (h : 0 ≤ Y / (C * Fintype.card ι * k * S * V j)) (G : ℕ) :
    G ≤ auxiliaryDegrees Y C k S V j ↔ (G : ℝ) ≤ Y / (C * Fintype.card ι * k * S * V j) := by
  rw [auxiliaryDegrees_def]
  exact Nat.le_floor_iff h

/-- The unrounded value is strictly below the degree plus one, even for negative budgets. -/
theorem lt_auxiliaryDegrees_add_one (Y C : ℝ) (k S : ℕ) (V : ι → ℝ) (j : ι) :
    Y / (C * Fintype.card ι * k * S * V j) < (auxiliaryDegrees Y C k S V j : ℝ) + 1 := by
  rw [auxiliaryDegrees_def]
  exact Nat.lt_floor_add_one _

/-- Each weighted degree uses at most one coordinate's share of the height budget.
Nonpositive weights contribute zero. -/
theorem auxiliaryDegrees_mul_le {Y C : ℝ} {k S : ℕ} {V : ι → ℝ} (hY : 0 ≤ Y)
    (hB : 0 ≤ C * Fintype.card ι * k * S) (j : ι) :
    (auxiliaryDegrees Y C k S V j : ℝ) * V j ≤
      Y / (C * Fintype.card ι * k * S) := by
  rcases hB.eq_or_lt with hB | hB
  · simp [auxiliaryDegrees_def, ← hB]
  rcases le_or_gt (V j) 0 with hj | hj
  · have hdiv : Y / (C * Fintype.card ι * k * S * V j) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hY (mul_nonpos_of_nonneg_of_nonpos hB.le hj)
    simp [auxiliaryDegrees_def, Nat.floor_of_nonpos hdiv, div_nonneg hY hB.le]
  calc
    _ ≤ Y / (C * Fintype.card ι * k * S * V j) * V j :=
      mul_le_mul_of_nonneg_right (cast_auxiliaryDegrees_le j (by positivity)) hj.le
    _ = _ := by rw [div_mul_eq_div_div, div_mul_cancel₀ _ hj.ne']

/-- Yu's height budget (2.34) for the rounded degree box. Nonpositive weights contribute zero. -/
theorem mul_sum_auxiliaryDegrees_mul_le {Y C : ℝ} (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (k S : ℕ) (V : ι → ℝ) :
    (k : ℝ) * S * ∑ j, (auxiliaryDegrees Y C k S V j : ℝ) * V j ≤ Y / C := by
  rcases hC.eq_or_lt with rfl | hC
  · simp [auxiliaryDegrees_def]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using div_nonneg hY hC.le
  by_cases hk : k = 0
  · simp [hk, div_nonneg hY hC.le]
  by_cases hS : S = 0
  · simp [hS, div_nonneg hY hC.le]
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hB : 0 < C * Fintype.card ι * k * S := by positivity
  calc
    _ ≤ (k : ℝ) * S * ∑ _ : ι, Y / (C * Fintype.card ι * k * S) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ ↦ auxiliaryDegrees_mul_le hY hB.le j) (by positivity)
    _ = Y / C := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      field_simp

/-- The loss from imposing the congruence restriction on one side of Yu's degree box. -/
private theorem auxiliaryDegrees_sub_lower_bound {Y C h : ℝ} {k S : ℕ}
    {V : ι → ℝ} (j : ι) (hB : 0 < C * Fintype.card ι * k * S * V j)
    (hh : 1 ≤ h) (G : ℕ) (hG : h * G * (C * Fintype.card ι * k * S) * V j ≤ Y) :
    (1 - 1 / h) * (Y / (C * Fintype.card ι * k * S)) / V j ≤
      ((auxiliaryDegrees Y C k S V j + 1 - G : ℕ) : ℝ) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hGx : h * G ≤ Y / (C * Fintype.card ι * k * S * V j) :=
    (le_div_iff₀ hB).2 (by simpa [mul_assoc] using hG)
  have hGle : (G : ℝ) ≤ Y / (C * Fintype.card ι * k * S * V j) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg G) hh).trans hGx
  have hGnat : G ≤ auxiliaryDegrees Y C k S V j :=
    (le_auxiliaryDegrees_iff j ((Nat.cast_nonneg G).trans hGle) G).2 hGle
  rw [Nat.cast_sub (hGnat.trans (Nat.le_succ _))]
  simp only [Nat.cast_succ]
  have hround := lt_auxiliaryDegrees_add_one Y C k S V j
  have hloss : (G : ℝ) ≤ (Y / (C * Fintype.card ι * k * S * V j)) / h :=
    (le_div_iff₀ hh0).2 (by simpa [mul_comm] using hGx)
  have heq : (1 - 1 / h) * (Y / (C * Fintype.card ι * k * S)) / V j =
      Y / (C * Fintype.card ι * k * S * V j) -
        (Y / (C * Fintype.card ι * k * S * V j)) / h := by ring
  rw [heq]
  exact (sub_le_sub_left hloss _).trans (by linarith)

/-- If `C` and all `V j` are nonnegative, `1 ≤ h` and
`h * G * (C * n * k * S) * V j ≤ Y` for every `j`, then `(1 - 1 / h) ^ n` times
the unrounded volume `∏ j, Y / (C * n * k * S * V j)` is a lower bound for
`∏ j, (L j + 1 - G)`, with subtraction in `ℕ`, `L = auxiliaryDegrees Y C k S V`
and `n = Fintype.card ι`. -/
theorem pow_mul_pow_div_prod_le_prod_auxiliaryDegrees_sub {Y C h : ℝ}
    (hC : 0 ≤ C) (k S : ℕ) {V : ι → ℝ} (hV : ∀ j, 0 ≤ V j)
    (hh : 1 ≤ h) (G : ℕ)
    (hG : ∀ j, h * G * (C * Fintype.card ι * k * S) * V j ≤ Y) :
    (1 - 1 / h) ^ Fintype.card ι * (Y / (C * Fintype.card ι * k * S)) ^ Fintype.card ι /
        ∏ j, V j ≤ ∏ j, ((auxiliaryDegrees Y C k S V j + 1 - G : ℕ) : ℝ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨j₀⟩ := hι
  have : Nonempty ι := ⟨j₀⟩
  have : 0 < h := zero_lt_one.trans_le hh
  have hV₀ := hV j₀
  have hY : 0 ≤ Y := (by positivity :
    0 ≤ h * G * (C * Fintype.card ι * k * S) * V j₀).trans (hG j₀)
  have hn : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hnonneg : 0 ≤ ∏ j, ((auxiliaryDegrees Y C k S V j + 1 - G : ℕ) : ℝ) :=
    prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_cases hV0 : ∃ j, V j = 0
  · obtain ⟨j, hj⟩ := hV0
    have : ∏ i, V i = 0 := prod_eq_zero (mem_univ j) hj
    simp only [this, div_zero]
    exact hnonneg
  have hVpos (j : ι) : 0 < V j :=
    lt_of_le_of_ne (hV j) (Ne.symm fun hj ↦ hV0 ⟨j, hj⟩)
  rcases hC.eq_or_lt with rfl | hC
  · simp only [zero_mul, div_zero, zero_pow hn, mul_zero, zero_div]
    exact hnonneg
  by_cases hk : k = 0
  · simpa only [hk, Nat.cast_zero, mul_zero, zero_mul, div_zero, zero_pow hn, zero_div]
      using hnonneg
  by_cases hS : S = 0
  · simpa only [hS, Nat.cast_zero, mul_zero, div_zero, zero_pow hn, zero_div] using hnonneg
  have hp := prod_le_prod₀ (s := univ)
    (f := fun j ↦ (1 - 1 / h) * (Y / (C * Fintype.card ι * k * S)) / V j)
    (g := fun j ↦ ((auxiliaryDegrees Y C k S V j + 1 - G : ℕ) : ℝ))
    (fun j _ ↦ div_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hh))
      (by positivity)) (hV j))
    (fun j _ ↦ auxiliaryDegrees_sub_lower_bound j
      (by have := hVpos j; positivity) hh G (hG j))
  simpa only [prod_div_distrib, prod_const, card_univ, mul_pow] using hp

/-- If `C` and all `V j` are nonnegative, `1 ≤ h`, `0 < G` and
`h * G * (C * n * k * S) * V j ≤ Y` for every `j`, then every solvable linear congruence
class modulo `G` in the rounded degree box has at least `(1 - 1 / h) ^ n / G` times
the unrounded volume `∏ j, Y / (C * n * k * S * V j)` elements, with `n = Fintype.card ι`.
For Yu's auxiliary system the residue is zero. -/
theorem pow_mul_pow_div_prod_le_mul_card_filter_sum_mul_modEq [DecidableEq ι] {Y C h : ℝ}
    (hC : 0 ≤ C) (k S : ℕ) {V : ι → ℝ} (hV : ∀ j, 0 ≤ V j) (hh : 1 ≤ h)
    {G : ℕ} (hG : 0 < G)
    (hside : ∀ j, h * G * (C * Fintype.card ι * k * S) * V j ≤ Y)
    (r : ι → ℤ) {c : ℤ} (hc : ∃ μ : ι → ℤ, ∑ j, r j * μ j ≡ c [ZMOD G]) :
    (1 - 1 / h) ^ Fintype.card ι * (Y / (C * Fintype.card ι * k * S)) ^ Fintype.card ι /
        ∏ j, V j ≤
      G * #{x ∈ Fintype.piFinset fun j ↦ range (auxiliaryDegrees Y C k S V j + 1) |
        ∑ j, r j * x j ≡ c [ZMOD G]} := by
  refine (pow_mul_pow_div_prod_le_prod_auxiliaryDegrees_sub hC k S hV hh G hside).trans ?_
  exact_mod_cast prod_sub_le_mul_card_filter_sum_mul_modEq hG r hc
    (auxiliaryDegrees Y C k S V)

end TauCeti.Yu
