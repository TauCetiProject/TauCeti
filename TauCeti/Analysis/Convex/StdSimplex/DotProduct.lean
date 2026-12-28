/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Data.Fintype.Lattice
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Analysis.Convex.Combination
import TauCeti.Data.Matrix.DotProduct

/-!
# Expected values over the probability simplex

For a point `p` of the probability simplex `TauCeti.simplex ι`, a mixed strategy over `ι`, the dot
product `p ⬝ᵥ v` is the expected value of `v` under `p`. It lies between any lower and upper
bounds of the values, so when any two values differ by at most `Δ`, each value is within `Δ` of
the expected value.

Read as payoffs, a bound holds for every mixed strategy exactly when it holds for every pure
strategy, and if no pure strategy beats `p` by more than `δ`, then for `η > 0` the actions beaten
by at least `η` carry mass at most `δ / η`. Deleting a set of actions from `p` and renormalising
moves the expectation of values in `[l, u]`, with `l ≤ 0 ≤ u`, by at most `u - l` times the
deleted mass. Hence it widens the gap between two rows of a matrix with entries in `[l, u]` by at
most `2 (u - l)` times the deleted mass.

## Main results

* `TauCeti.le_dotProduct_of_mem_simplex`, `TauCeti.dotProduct_le_of_mem_simplex`: an expected
  value lies between any lower and upper bounds of the values.
* `TauCeti.dotProduct_le_sum_of_mem_simplex`: for nonnegative values, the expected value is at
  most the sum of the values.
* `TauCeti.abs_sub_dotProduct_le`: if any two values differ by at most `Δ`, each value differs
  from the expected value by at most `Δ`.
* `TauCeti.forall_mem_simplex_dotProduct_le_iff`: an upper bound holds for all mixed strategies
  exactly when it holds for all pure ones.
* `TauCeti.dotProduct_le_dotProduct_add_of_forall_pos`: if no action beats any action played
  by `p` by more than `ε`, no mixed strategy beats `p` by more than `ε`.
* `TauCeti.le_add_of_forall_pos_of_abs_sub_le`: if each payoff changes by at most `ε / 2`,
  actions of positive weight that were best responses remain within `ε` of optimal.
* `TauCeti.dotProduct_eq_of_forall_pos`: on a finite action set, two mixed strategies that
  play only best responses earn the same payoff.
* `TauCeti.abs_dotProduct_sub_dotProduct_le_of_mem_simplex`: on a finite action set, changing
  payoffs by at most `δ` on a mixed strategy's support changes its expectation by at most `δ`.
* `TauCeti.mul_sum_le_of_forall_le_dotProduct_add`: if no pure strategy beats `p` by more than
  `δ`, then `η` times the mass of the actions beaten by at least `η` is at most `δ`;
  `TauCeti.le_of_forall_le_dotProduct` is the case `δ = 0` for single actions.
* `TauCeti.abs_dotProduct_normalizeWeights_indicator_compl_sub_le`: deleting the actions of `S`
  and renormalising moves an expectation of values in `[l, u]`, with `l ≤ 0 ≤ u`, by at most
  `(u - l)` times the deleted mass.
* `TauCeti.mulVec_normalizeWeights_indicator_compl_le`: the same deletion widens the gap between
  two rows of a matrix with entries in `[l, u]` by at most `2 (u - l)` times the deleted mass.
* `TauCeti.mulVec_apply_mem_Icc_of_mem_simplex`: averaging a row of a matrix against a mixed
  strategy keeps the interval bounds of its entries.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*}

/-- The expected value under a mixed strategy is at least any lower bound of the values. -/
theorem le_dotProduct_of_mem_simplex [Fintype ι] {p v : ι → ℝ} {c : ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, c ≤ v i) : c ≤ p ⬝ᵥ v := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [dotProduct]
  calc c = ∑ i, p i * c := (sum_mul_const_of_sum_eq_one hp1 c).symm
    _ ≤ ∑ i, p i * v i := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hp0 i)

/-- The expected value under a mixed strategy is at most any upper bound of the values. -/
theorem dotProduct_le_of_mem_simplex [Fintype ι] {p v : ι → ℝ} {c : ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, v i ≤ c) : p ⬝ᵥ v ≤ c := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [dotProduct]
  calc ∑ i, p i * v i ≤ ∑ i, p i * c :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hp0 i)
    _ = c := sum_mul_const_of_sum_eq_one hp1 c

/-- For nonnegative values, the expected value under a mixed strategy is at most the sum of the
values. -/
theorem dotProduct_le_sum_of_mem_simplex [Fintype ι] {p v : ι → ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, 0 ≤ v i) : p ⬝ᵥ v ≤ ∑ i, v i :=
  dotProduct_le_of_mem_simplex hp fun i ↦ single_le_sum (fun j _ ↦ hv j) (mem_univ i)

/-- If any two values `v a` and `v b` differ by at most `Δ`, each value `v a` differs from its
expected value `q ⬝ᵥ v` under a mixed strategy `q` by at most `Δ`. -/
theorem abs_sub_dotProduct_le [Fintype ι] {q v : ι → ℝ} (hq : q ∈ simplex ι) {Δ : ℝ}
    (hv : ∀ a b, v a - v b ≤ Δ) (a : ι) : |v a - q ⬝ᵥ v| ≤ Δ := by
  have h₁ := le_dotProduct_of_mem_simplex hq fun i ↦ (by linarith [hv a i] : v a - Δ ≤ v i)
  have h₂ := dotProduct_le_of_mem_simplex hq fun i ↦ (by linarith [hv i a] : v i ≤ v a + Δ)
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable {κ : Type*} [Fintype ι] [Fintype κ]

/-- Every mixed strategy earns at most `c` against `v` exactly when every pure strategy does. -/
theorem forall_mem_simplex_dotProduct_le_iff {v : ι → ℝ} {c : ℝ} :
    (∀ p ∈ simplex ι, p ⬝ᵥ v ≤ c) ↔ ∀ i, v i ≤ c := by
  classical
  refine ⟨fun h i ↦ ?_, fun h p hp ↦ dotProduct_le_of_mem_simplex hp h⟩
  simpa [single_one_dotProduct] using h _ (single_mem_simplex i)

/-- If no action beats any action played by the mixed strategy `p` by more than `ε` against `v`,
then no mixed strategy earns more than `p ⬝ᵥ v + ε` against `v`. -/
theorem dotProduct_le_dotProduct_add_of_forall_pos {p q v : ι → ℝ} {ε : ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (h : ∀ i, 0 < p i → ∀ j, v j ≤ v i + ε) :
    q ⬝ᵥ v ≤ p ⬝ᵥ v + ε := by
  have : Nonempty ι := nonempty_of_mem_simplex hp
  obtain ⟨k, hk⟩ := Finite.exists_max v
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  have hle : v k - ε ≤ p ⬝ᵥ v := by
    rw [dotProduct]
    calc v k - ε = ∑ i, p i * (v k - ε) := (sum_mul_const_of_sum_eq_one hp1 _).symm
      _ ≤ ∑ i, p i * v i := sum_le_sum fun i _ ↦ by
        rcases (hp0 i).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (by linarith [h i h0 k]) h0.le
  linarith [dotProduct_le_of_mem_simplex hq hk]

omit [Fintype ι] in
/-- If every action of positive weight under `q` maximizes `v` and each payoff changes by at
most `ε / 2`, every such action is within `ε` of optimal for `w`. -/
theorem le_add_of_forall_pos_of_abs_sub_le {q v w : ι → ℝ} {ε : ℝ}
    (hbest : ∀ i, 0 < q i → ∀ j, v j ≤ v i) (hclose : ∀ i, |w i - v i| ≤ ε / 2) :
    ∀ i, 0 < q i → ∀ j, w j ≤ w i + ε := by
  intro i hi j
  simp only [abs_le] at hclose
  linarith only [hbest i hi j, (hclose i).1, (hclose j).2]

/-- Two mixed strategies on a finite action set that play only best responses to `v`
have equal expected payoffs against `v`. -/
theorem dotProduct_eq_of_forall_pos {p q v : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex ι)
    (hpbest : ∀ i, 0 < p i → ∀ j, v j ≤ v i) (hqbest : ∀ i, 0 < q i → ∀ j, v j ≤ v i) :
    p ⬝ᵥ v = q ⬝ᵥ v := by
  apply le_antisymm
  · simpa only [add_zero] using
      dotProduct_le_dotProduct_add_of_forall_pos hq hp (ε := 0) (by simpa using hqbest)
  · simpa only [add_zero] using
      dotProduct_le_dotProduct_add_of_forall_pos hp hq (ε := 0) (by simpa using hpbest)

/-- For a mixed strategy `q` on a finite action set, changing payoffs by at most `δ` on its
support changes its expected payoff by at most `δ`. -/
theorem abs_dotProduct_sub_dotProduct_le_of_mem_simplex {q v w : ι → ℝ} {δ : ℝ}
    (hq : q ∈ simplex ι) (hclose : ∀ i, 0 < q i → |w i - v i| ≤ δ) :
    |q ⬝ᵥ w - q ⬝ᵥ v| ≤ δ := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  rw [← dotProduct_sub, abs_le]
  simpa only [dotProduct, Pi.sub_apply, smul_eq_mul, Set.mem_Icc] using
    (convex_Icc (-δ) δ).sum_mem_of_ne_zero (z := fun i ↦ w i - v i) (fun i _ ↦ hq0 i) hq1
      (fun i _ hi ↦ abs_le.mp (hclose i (lt_of_le_of_ne (hq0 i) hi.symm)))

/-- If no pure strategy beats `p` by more than `δ`, then `η` times the mass of actions beaten
by at least `η` is at most `δ`. For `η > 0` this bounds their mass by `δ / η`. -/
theorem mul_sum_le_of_forall_le_dotProduct_add {p v : ι → ℝ} {δ η : ℝ} (hp : p ∈ simplex ι)
    (h : ∀ j, v j ≤ p ⬝ᵥ v + δ) {S : Finset ι} (hS : ∀ i ∈ S, ∃ j, v i + η ≤ v j) :
    η * ∑ i ∈ S, p i ≤ δ := by
  have : Nonempty ι := nonempty_of_mem_simplex hp
  obtain ⟨k, hk⟩ := Finite.exists_max v
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  calc
    η * ∑ i ∈ S, p i = ∑ i ∈ S, η * p i := mul_sum ..
    _ ≤ ∑ i ∈ S, p i * (v k - v i) := sum_le_sum fun i hi ↦ by
      obtain ⟨j, hj⟩ := hS i hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hk j]) (hp0 i)
    _ ≤ ∑ i, p i * (v k - v i) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ ↦ mul_nonneg (hp0 i) (sub_nonneg.mpr (hk i))
    _ = v k - p ⬝ᵥ v := sum_mul_sub_eq_sub_dotProduct hp1 v _
    _ ≤ δ := by linarith [h k]

/-- If no pure strategy earns more than the mixed strategy `p` against `v`, then every action
played by `p` is a best response to `v`. -/
theorem le_of_forall_le_dotProduct {p v : ι → ℝ} (hp : p ∈ simplex ι)
    (h : ∀ j, v j ≤ p ⬝ᵥ v) {i : ι} (hi : 0 < p i) (j : ι) : v j ≤ v i := by
  have hmass := mul_sum_le_of_forall_le_dotProduct_add hp (δ := 0) (η := v j - v i)
    (by simpa using h) (S := {i}) (by simp only [mem_singleton, forall_eq]; exact ⟨j, by linarith⟩)
  rw [sum_singleton] at hmass
  exact le_of_not_gt fun hji ↦ (mul_pos (sub_pos.mpr hji) hi).not_ge hmass

/-- Deleting `S` and renormalising changes an expectation by at most the interval width
times the deleted mass. The interval contains zero to cover deletion of all mass. -/
theorem abs_dotProduct_normalizeWeights_indicator_compl_sub_le [DecidableEq ι] {p w : ι → ℝ}
    (hp : p ∈ simplex ι) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (hw : ∀ i, w i ∈ Set.Icc l u)
    (S : Finset ι) :
    |w ⬝ᵥ normalizeWeights ((↑(Sᶜ) : Set ι).indicator p) - w ⬝ᵥ p| ≤
      (u - l) * ∑ i ∈ S, p i := by
  set m := ∑ i ∈ S, p i
  set q := (↑(Sᶜ) : Set ι).indicator p
  have hp0 := (mem_simplex_iff.1 hp).1
  have hm : 0 ≤ m := sum_nonneg fun i _ ↦ hp0 i
  have hq0 : 0 ≤ q := Set.indicator_nonneg fun i _ ↦ hp0 i
  have hqsum : ∑ i, q i = 1 - m := sum_indicator_compl_of_mem_simplex hp S
  have hm_le_one : m ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ univ) ↦ hq0 i]
  have hD : w ⬝ᵥ q ∈ Set.Icc (l * (1 - m)) (u * (1 - m)) := by
    rw [← hqsum, ← const_dotProduct, ← const_dotProduct]
    exact ⟨dotProduct_le_dotProduct_of_nonneg_right (fun i ↦ (hw i).1) hq0,
      dotProduct_le_dotProduct_of_nonneg_right (fun i ↦ (hw i).2) hq0⟩
  have hE : ∑ i ∈ S, w i * p i ∈ Set.Icc (l * m) (u * m) := by
    simp only [m, mul_sum]
    exact ⟨sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).1 (hp0 i),
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2 (hp0 i)⟩
  have hwp : w ⬝ᵥ p = w ⬝ᵥ q + ∑ i ∈ S, w i * p i := by
    rw [dotProduct, dotProduct, sum_indicator_subset_of_eq_zero p (fun i z ↦ w i * z)
      (subset_univ Sᶜ) (fun i ↦ mul_zero _), sum_compl_add_sum]
  have hnorm : w ⬝ᵥ normalizeWeights q ∈ Set.Icc l u ∧
      (w ⬝ᵥ normalizeWeights q) * (1 - m) = w ⬝ᵥ q := by
    rcases hm_le_one.lt_or_eq with hlt | heq
    · have hdiv : w ⬝ᵥ normalizeWeights q = w ⬝ᵥ q / (1 - m) := by
        simp only [dotProduct, normalizeWeights_apply, hqsum, mul_div_assoc', sum_div]
      rw [hdiv]
      have hpos := sub_pos.mpr hlt
      exact ⟨⟨(le_div_iff₀ hpos).2 hD.1, (div_le_iff₀ hpos).2 hD.2⟩, div_mul_cancel₀ _ hpos.ne'⟩
    · rw [normalizeWeights_eq_zero_of_sum_eq_zero (by linarith), dotProduct_zero]
      exact ⟨⟨hl, hu⟩, by nlinarith [hD.1, hD.2]⟩
  rw [hwp, abs_sub_le_iff]
  constructor <;> linarith [hnorm.2, mul_le_mul_of_nonneg_right hnorm.1.1 hm,
    mul_le_mul_of_nonneg_right hnorm.1.2 hm, hE.1, hE.2]

omit [Fintype ι] in
/-- Deleting `T` from a mixed strategy `v` and renormalising widens the gap between two rows `a`
and `a'` of a matrix, with entries in `[l, u]`, by at most `2 (u - l)` times the deleted mass. -/
theorem mulVec_normalizeWeights_indicator_compl_le [DecidableEq κ] {M : Matrix ι κ ℝ} {l u : ℝ}
    {a a' : ι} (ha : ∀ b, M a b ∈ Set.Icc l u) (ha' : ∀ b, M a' b ∈ Set.Icc l u) {v : κ → ℝ}
    (hv : v ∈ simplex κ) {η : ℝ} (h : (M *ᵥ v) a' ≤ (M *ᵥ v) a + η) (T : Finset κ) :
    (M *ᵥ normalizeWeights ((↑(Tᶜ) : Set κ).indicator v)) a' ≤
      (M *ᵥ normalizeWeights ((↑(Tᶜ) : Set κ).indicator v)) a +
        (η + 2 * ((u - l) * ∑ b ∈ T, v b)) := by
  obtain ⟨b⟩ := nonempty_of_mem_simplex hv
  have hlu : l ≤ u := (ha b).1.trans (ha b).2
  -- The difference of the two rows has entries in `[l - u, u - l]`.
  have key := abs_dotProduct_normalizeWeights_indicator_compl_sub_le hv (w := M a' - M a)
    (sub_nonpos.2 hlu) (sub_nonneg.2 hlu)
    (fun b ↦ ⟨sub_le_sub (ha' b).1 (ha b).2, sub_le_sub (ha' b).2 (ha b).1⟩) T
  simp only [sub_dotProduct, abs_le] at key
  simp only [mulVec] at h ⊢
  linarith [key.2]

omit [Fintype ι] in
/-- Averaging a row against a simplex point preserves its interval bounds. -/
theorem mulVec_apply_mem_Icc_of_mem_simplex {M : Matrix ι κ ℝ} {a : ι} {l u : ℝ}
    (hM : ∀ b, M a b ∈ Set.Icc l u) {q : κ → ℝ} (hq : q ∈ simplex κ) :
    (M *ᵥ q) a ∈ Set.Icc l u := by
  rw [mulVec, dotProduct_comm]
  exact ⟨le_dotProduct_of_mem_simplex hq fun b ↦ (hM b).1,
    dotProduct_le_of_mem_simplex hq fun b ↦ (hM b).2⟩

end TauCeti
