/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Bernoulli.Subset
import TauCeti.Combinatorics.Enumerative.FixedSizeSampling
import TauCeti.Probability.McDiarmid.Independent

/-!
# Concentration of sampling without replacement

A uniformly random `s`-subset of a finite set `P` concentrates like an independent sample: if at
most `η · #P` elements of `P` lie in `E`, then for `γ ≥ 0` few `s`-subsets meet `E` in at least
`(η + γ) s` elements. Precisely, for `n = #P`, at most `(n + 1) exp (-2 γ² s² / n) C(n, s)` of the
`s`-subsets do. When `s = n / r` with `r ∣ n`, the exponent is `-2 γ² n / r²`.

The bound comes from independent sampling of `P` at rate `s / n`
(`TauCeti/Probability/Distributions/Bernoulli/Subset.lean`). Changing one coordinate changes the
number of selected elements of `E` by at most one, so Tau Ceti's bounded-differences inequality
bounds the probability that the count exceeds its mean `p · #(P ∩ E)` by `t` by `exp (-2 t² / n)`.
At rate `s / n` the mean size of the sample is `s`, a mode of the binomial law, and conditioning on
size `s` costs the factor `n + 1`
(`TauCeti.card_filter_powersetCard_le_mul_sum_pow_mul_pow`).

## Main definitions

* `Finset.countIn P E x`: the number of selected elements of `E`.

## Main results

* `Finset.integral_countIn`: the mean count is `#(P ∩ E) · p`.
* `Finset.bernoulliPi_real_setOf_integral_add_le_countIn_le`: the count exceeds its mean by `t` with
  probability at most `exp (-2 t² / #P)`.
* `TauCeti.card_filter_powersetCard_le_mul_exp_mul_choose`: sampling without replacement, for every
  sample size.
* `TauCeti.card_filter_powersetCard_div_le_mul_exp_mul_choose`: the same for the sample size
  `#P / r`, with `r ∣ #P`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The number of selected elements of `E`, as a sum over the coordinates. -/
noncomputable def countIn (P E : Finset α) (x : P → Bool) : ℝ :=
  ∑ i : P, if x i = true ∧ (i : α) ∈ E then 1 else 0

/-- The count, unfolded. -/
theorem countIn_def (P E : Finset α) (x : P → Bool) :
    countIn P E x = ∑ i : P, if x i = true ∧ (i : α) ∈ E then 1 else 0 :=
  (rfl)

/-- The count is the number of selected elements of `E`. -/
theorem countIn_eq_card (P E : Finset α) (x : P → Bool) :
    countIn P E x = #(selected P x ∩ E) := by
  have h (i : P) : (x i = true ∧ (i : α) ∈ E) ↔ (i : α) ∈ selected P x ∩ E := by simp
  simp only [countIn_def, h]
  rw [sum_coe_sort P fun a => if a ∈ selected P x ∩ E then (1 : ℝ) else 0, sum_ite_mem,
    inter_eq_right.2 (inter_subset_left.trans (selected_subset P x))]
  simp

/-- Changing one coordinate changes the count by at most one. -/
theorem abs_countIn_sub_le (P E : Finset α) (i : P) (x x' : P → Bool)
    (h : ∀ l, l ≠ i → x l = x' l) : |countIn P E x - countIn P E x'| ≤ 1 := by
  rw [countIn_def, countIn_def, ← sum_sub_distrib,
    sum_eq_single i (fun j _ hj => by rw [h j hj, sub_self])
    (fun hi => absurd (mem_univ i) hi)]
  split_ifs <;> norm_num

/-- The mean count is `p` times the number of elements of `P` in `E`. -/
theorem integral_countIn (P E : Finset α) (p : I) :
    ∫ x, countIn P E x ∂bernoulliPi P p = #(P ∩ E) * p := by
  simp only [countIn_def]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  have hi (i : P) : ∫ x, (if x i = true ∧ (i : α) ∈ E then (1 : ℝ) else 0) ∂bernoulliPi P p =
      if (i : α) ∈ E then (p : ℝ) else 0 := by
    split_ifs with hE
    · simp only [hE, and_true]
      rw [← bernoulliPi_real_setOf_apply_eq_true P p i, ← integral_indicator_one]
      · congr 1; ext x; simp [Set.indicator]
      · exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    · simp [hE]
  simp only [hi]
  rw [sum_coe_sort P fun a => if a ∈ E then (p : ℝ) else 0, sum_ite_mem, sum_const, nsmul_eq_mul]

/-- **Concentration of the count.** Under independent sampling of `P` at rate `p`, the number of
selected elements of `E` exceeds its mean by `t ≥ 0` with probability at most `exp (-2 t² / #P)`. -/
theorem bernoulliPi_real_setOf_integral_add_le_countIn_le (P E : Finset α) (p : I) {t : ℝ}
    (ht : 0 ≤ t) :
    (bernoulliPi P p).real {x | (∫ y, countIn P E y ∂bernoulliPi P p) + t ≤ countIn P E x} ≤
      Real.exp (-2 * t ^ 2 / #P) := by
  simp only [bernoulliPi_def]
  have h := (iIndepFun_pi (μ := fun _ : P => Ber(true, false, p)) (X := fun _ => id)
    fun _ => aemeasurable_id).measureReal_sub_integral_ge_le_of_bounded_differences
    (fun i => (measurable_pi_apply i).aemeasurable) (countIn P E) (measurable_of_countable _)
    (fun _ => 1) (fun i x x' h => by simpa using abs_countIn_sub_le P E i x x' h) ht
  simpa [le_sub_iff_add_le'] using h

end Finset

namespace TauCeti

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Sampling without replacement.** For `n = #P`, a set `E` with at most `η n` elements in `P`,
and `γ ≥ 0`, at most `(n + 1) exp (-2 γ² s² / n) C(n, s)` of the `s`-subsets of `P` meet `E` in at
least `(η + γ) s` elements. -/
theorem card_filter_powersetCard_le_mul_exp_mul_choose {P E : Finset α} (s : ℕ) {η γ : ℝ}
    (hγ : 0 ≤ γ) (hEη : (#(P ∩ E) : ℝ) ≤ η * #P) :
    (#((P.powersetCard s).filter fun S => (η + γ) * s ≤ #(S ∩ E)) : ℝ) ≤
      (#P + 1) * Real.exp (-2 * γ ^ 2 * s ^ 2 / #P) * (#P).choose s := by
  -- above `#P` there are no `s`-subsets
  rcases lt_or_ge #P s with hsn | hsn
  · simp [powersetCard_eq_empty.2 hsn, Nat.choose_eq_zero_of_lt hsn]
  have hsn' : (s : ℝ) ≤ #P := by exact_mod_cast hsn
  -- sample at rate `s / #P`, whose mean size is `s`
  set p : I := ⟨s / #P, by positivity, div_le_one_of_le₀ hsn' (by positivity)⟩
  have hs : (#P : ℝ) * p = s :=
    mul_div_cancel_of_imp' fun h => le_antisymm (h ▸ hsn') (by positivity)
  set Q : Finset α → Prop := fun S => (η + γ) * s ≤ #(S ∩ E)
  -- the integral mean `s` is a mode: `(#P + 1) p = s + p ∈ [s, s + 1]`
  have hmode : ((#P : ℝ) + 1) * p ∈ Set.Icc (s : ℝ) (s + 1) := by
    rw [add_one_mul, hs]
    exact ⟨le_add_of_nonneg_right p.property.1, by gcongr; exact p.property.2⟩
  have hcmp := card_filter_powersetCard_le_mul_sum_pow_mul_pow hmode Q
  rw [← bernoulliPi_real_setOf] at hcmp
  -- the mean count is `#(P ∩ E) · p ≤ η s`, so the event needs a deviation of at least `γ s`
  have hmean : (#(P ∩ E) : ℝ) * p ≤ η * s := by
    rw [← hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hEη p.property.1
  have hsub : {x | Q (selected P x)} ⊆
      {x | (∫ y, countIn P E y ∂bernoulliPi P p) + γ * s ≤ countIn P E x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Q] at hx ⊢
    rw [integral_countIn, countIn_eq_card]
    linarith
  have htail := (measureReal_mono hsub).trans
    (bernoulliPi_real_setOf_integral_add_le_countIn_le P E p (by positivity : 0 ≤ γ * s))
  calc (#((P.powersetCard s).filter Q) : ℝ)
      ≤ (#P + 1) * (#P).choose s * (bernoulliPi P p).real {x | Q (selected P x)} := hcmp
    _ ≤ (#P + 1) * (#P).choose s * Real.exp (-2 * (γ * s) ^ 2 / #P) := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc]; ring

/-- **Sampling a fraction `1 / r` without replacement.** For `n = #P`, `r ∣ n`, `s = n / r`, a set
`E` with at most `η n` elements in `P`, and `γ ≥ 0`, at most `(n + 1) exp (-2 γ² n / r²) C(n, s)` of
the `s`-subsets of `P` meet `E` in at least `(η + γ) s` elements. -/
theorem card_filter_powersetCard_div_le_mul_exp_mul_choose {P E : Finset α} {r : ℕ} (hrn : r ∣ #P)
    {η γ : ℝ} (hγ : 0 ≤ γ) (hEη : (#(P ∩ E) : ℝ) ≤ η * #P) :
    (#((P.powersetCard (#P / r)).filter fun S => (η + γ) * (#P / r : ℕ) ≤ #(S ∩ E)) : ℝ) ≤
      (#P + 1) * Real.exp (-2 * γ ^ 2 * #P / r ^ 2) * (#P).choose (#P / r) := by
  have h : -2 * γ ^ 2 * ((#P / r : ℕ) : ℝ) ^ 2 / #P = -2 * γ ^ 2 * #P / r ^ 2 := by
    rw [Nat.cast_div_charZero hrn]
    rcases eq_or_ne (#P : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  exact h ▸ card_filter_powersetCard_le_mul_exp_mul_choose (#P / r) hγ hEη

end TauCeti
