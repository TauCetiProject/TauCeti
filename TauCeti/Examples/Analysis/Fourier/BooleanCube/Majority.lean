/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Arrow
import TauCeti.Data.ZMod.Two

/-!
# Majority of three bits

The majority function on the cube `Fin 3 → ZMod 2` is `1` when at most one entry of `x` is `1`
and `-1` otherwise. It is a sign-valued function that is balanced, symmetric under the
coordinates and not a coordinate function up to sign, and this file computes its
Fourier-analytic quantities.

* *Walsh expansion.* `majority = (walsh {0} + walsh {1} + walsh {2} - walsh univ) / 2`: the
  coefficients are `1/2` at the singletons, `-1/2` at the whole set and `0` elsewhere
  (`walshCoeff_majority`).
* *Influences.* Each influence is `1/2`, the total influence is `3/2` and the variance is `1`.
  The ratio `r = 3/2` gives the bound `(9 / r²) · 9^(-r) = 4/27` of the edge-isoperimetric form
  of the Kahn–Kalai–Linial theorem, below the influences `1/2`
  (`nine_div_sq_mul_rpow_neg_majority`).
* *Noise stability.* `(3/4) ρ + (1/4) ρ³`, which is `13/32` at `ρ = 1/2` and `-7/27` at
  `ρ = -1/3`. For `0 < ρ < 1` it is less than `ρ`, the value attained exactly by the coordinate
  functions and their negatives among balanced sign-valued functions
  (`noiseStability_majority_lt`).
* *Kalai's formula and Arrow's theorem.* The rule that decides each of three pairwise contests by
  majority vote of three voters gives a rational outcome on `17/18` of the profiles
  (`card_filter_naeProfiles_majority_div`). Its weight `3/4` on the singletons makes the bound
  `7/9 + (2/9) · 3/4 = 17/18` on that fraction an equality. The remaining profiles include the
  cyclic one, the Condorcet paradox, so majority does not satisfy the hypothesis of Arrow's theorem
  (`exists_mem_naeProfiles_majority_eq`).

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386), Chapters 1 and 2, in particular Section 2.5 for Kalai's formula, and
  Section 9.6 for the Kahn–Kalai–Linial theorem.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti.Examples.BooleanCube

/-- The majority of three bits as a sign: `1` when at most one entry of `x` is `1`, and `-1`
otherwise. -/
noncomputable def majority (x : Fin 3 → ZMod 2) : ℝ :=
  if #{i | x i = 1} ≤ 1 then 1 else -1

lemma majority_def (x : Fin 3 → ZMod 2) :
    majority x = if #{i | x i = 1} ≤ 1 then 1 else -1 := (rfl)

@[simp] lemma majority_eq_one_iff {x : Fin 3 → ZMod 2} :
    majority x = 1 ↔ #{i | x i = 1} ≤ 1 := by
  rw [majority_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

@[simp] lemma majority_eq_neg_one_iff {x : Fin 3 → ZMod 2} :
    majority x = -1 ↔ 1 < #{i | x i = 1} := by
  rw [majority_def, ← not_le]
  split_ifs with h
  · exact iff_of_false (by norm_num) (not_not_intro h)
  · exact iff_of_true rfl h

lemma majority_eq_one_or_eq_neg_one (x : Fin 3 → ZMod 2) :
    majority x = 1 ∨ majority x = -1 := by
  rw [majority_def]
  split_ifs <;> simp

/-- The Walsh expansion of majority: `(walsh {0} + walsh {1} + walsh {2} - walsh univ) / 2`. -/
theorem majority_eq_sum_walsh (x : Fin 3 → ZMod 2) :
    majority x = (walsh {0} x + walsh {1} x + walsh {2} x - walsh univ x) / 2 := by
  rcases ZMod.eq_zero_or_eq_one (x 0) with h0 | h0 <;>
    rcases ZMod.eq_zero_or_eq_one (x 1) with h1 | h1 <;>
    rcases ZMod.eq_zero_or_eq_one (x 2) with h2 | h2 <;>
    simp only [majority_def, walsh_def, Fin.prod_univ_three, prod_singleton, card_filter,
      Fin.sum_univ_three, h0, h1, h2, ZMod.val_one] <;> norm_num

/-- The Walsh coefficients of majority are `1/2` at the singletons, `-1/2` at the whole set and
`0` elsewhere. -/
@[simp] theorem walshCoeff_majority (S : Finset (Fin 3)) :
    walshCoeff majority S = if #S = 1 then 1 / 2 else if #S = 3 then -1 / 2 else 0 := by
  have h : majority = (1 / 2 : ℝ) • (walsh {0} + walsh {1} + walsh {2} - walsh univ) := by
    ext x
    rw [majority_eq_sum_walsh]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h, walshCoeff_smul]
  simp only [walshCoeff_add, walshCoeff_sub, walshCoeff_walsh]
  rcases (by decide : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨
      S = {0, 2} ∨ S = {1, 2} ∨ S = univ) S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num (config := {decide := true})

/-- Majority is balanced: its mean is `0`. -/
@[simp] theorem expect_majority : 𝔼 x, majority x = 0 := by
  rw [← walshCoeff_empty, walshCoeff_majority]
  simp

/-- The variance of majority is `1`, since it is sign-valued with mean `0`. -/
@[simp] theorem variance_majority : variance majority = 1 := by
  rw [variance_eq_one_sub_sq_expect majority_eq_one_or_eq_neg_one, expect_majority]
  norm_num

/-- Each coordinate has influence `1/2` on majority: the sets containing it with nonzero
coefficient are the singleton and the whole set. -/
@[simp] theorem influence_majority (i : Fin 3) : influence i majority = 1 / 2 := by
  rw [influence_eq_sum_sq_walshCoeff, sum_eq_add {i} univ]
  · norm_num [walshCoeff_majority]
  · intro h
    simpa using congrArg card h
  · intro S hS hne
    simp only [mem_filter, mem_univ, true_and] at hS
    have h1 : #S ≠ 1 := fun h ↦ hne.1 <| by
      obtain ⟨a, rfl⟩ := card_eq_one.1 h
      simp_all
    have h3 : #S ≠ 3 := fun h ↦ hne.2 (eq_univ_of_card S (by simpa using h))
    simp [walshCoeff_majority, h1, h3]
  · simp
  · simp

/-- The total influence of majority is `3/2`, the sum of the three influences `1/2`. -/
@[simp] theorem totalInfluence_majority : totalInfluence majority = 3 / 2 := by
  rw [totalInfluence_eq_sum_card_mul_sq]
  simp_rw [walshCoeff_majority]
  rw [← powerset_univ, sum_powerset_apply_card
    (fun k ↦ (k : ℝ) * (if k = 1 then 1 / 2 else if k = 3 then -1 / 2 else 0) ^ 2)]
  norm_num [sum_range_succ]

/-- The noise stability of majority is `(3/4) ρ + (1/4) ρ³`. -/
@[simp] theorem noiseStability_majority (ρ : ℝ) :
    noiseStability ρ majority = 3 / 4 * ρ + 1 / 4 * ρ ^ 3 := by
  rw [noiseStability_eq_sum]
  simp_rw [walshCoeff_majority]
  rw [← powerset_univ, sum_powerset_apply_card
    (fun k ↦ ρ ^ k * (if k = 1 then 1 / 2 else if k = 3 then -1 / 2 else 0) ^ 2)]
  -- `norm_num` evaluates the binomial coefficients and the cases, leaving the polynomial identity
  -- `3 * (ρ * (1 / 4)) + ρ ^ 3 * (1 / 4) = 3 / 4 * ρ + 1 / 4 * ρ ^ 3` for `ring`.
  norm_num [sum_range_succ]
  ring

/-- For `0 < ρ < 1`, majority is strictly less stable than a coordinate function, whose noise
stability is `ρ`. -/
theorem noiseStability_majority_lt {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    noiseStability ρ majority < ρ := by
  rw [noiseStability_majority]
  nlinarith [pow_pos h₀ 2, mul_pos h₀ (sub_pos.2 h₁)]

/-- The bound `(9 / r²) · 9^(-r)` of the edge-isoperimetric Kahn–Kalai–Linial theorem, with
`r = totalInfluence majority / variance majority = 3/2`, is `4/27`. -/
theorem nine_div_sq_mul_rpow_neg_majority :
    9 / (totalInfluence majority / variance majority) ^ 2 *
      (9 : ℝ) ^ (-(totalInfluence majority / variance majority)) = 4 / 27 := by
  rw [totalInfluence_majority, variance_majority, Real.rpow_neg (by norm_num),
    show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The weight of majority on the singletons is `3/4`. -/
theorem sum_sq_walshCoeff_singleton_majority : ∑ i, walshCoeff majority {i} ^ 2 = 3 / 4 := by
  norm_num [walshCoeff_majority]

/-- **Kalai's formula for majority.** The majority rule gives a rational outcome on `17/18` of
the profiles of three voters. -/
theorem card_filter_naeProfiles_majority_div :
    (#{p ∈ naeProfiles (Fin 3) |
        ¬(majority p.1 = majority p.2.1 ∧ majority p.2.1 = majority p.2.2)} : ℝ) /
      #(naeProfiles (Fin 3)) = 17 / 18 := by
  rw [card_filter_naeProfiles_div majority_eq_one_or_eq_neg_one, noiseStability_majority]
  norm_num

/-- **The Condorcet paradox.** Majority gives an irrational outcome on some profile of three
voters: on the profile of the three cyclic rankings, whose pairwise comparisons are
`x = (1, 0, 1)`, `y = (1, 1, 0)` and `z = (0, 1, 1)`, the three values of majority are all `-1`. -/
theorem exists_mem_naeProfiles_majority_eq :
    ∃ p ∈ naeProfiles (Fin 3), majority p.1 = majority p.2.1 ∧ majority p.2.1 = majority p.2.2 := by
  refine ⟨(![1, 0, 1], ![1, 1, 0], ![0, 1, 1]), by rw [mem_naeProfiles]; decide, ?_⟩
  have h₁ : majority ![1, 0, 1] = -1 := by
    rw [majority_def, ite_eq_right (by decide)]
  have h₂ : majority ![1, 1, 0] = -1 := by
    rw [majority_def, ite_eq_right (by decide)]
  have h₃ : majority ![0, 1, 1] = -1 := by
    rw [majority_def, ite_eq_right (by decide)]
  exact ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩

end TauCeti.Examples.BooleanCube
