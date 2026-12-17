/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# `k`-uniform mixed strategies and the sampling theorem

A mixed strategy `x : ι → ℝ` is `k`-uniform if it is the uniform distribution on a multiset of
`k` actions: `x a = count a s / k` for a multiset `s` of cardinality `k`. These are the mixed
strategies with small supports and simple weights that sampling produces.

The sampling theorem says that, against finitely many functions with values in `[0, 1]`, every
mixed strategy `x` is matched up to `ε` by a `k`-uniform strategy supported inside the support of
`x`, as soon as `Real.log |J| < 2 * k * ε ^ 2`, where `|J|` counts the functions. The proof draws
`k` actions independently from `x`: by Hoeffding's inequality
(`Convexity.StdSimplex.sum_filter_prod_weights_le_exp`) the draws lose at least `ε` on a fixed
function with probability at most `Real.exp (-2 * k * ε ^ 2)`, and the union bound over the
functions leaves a draw of positive probability that loses less than `ε` on all of them. Applied
to the payoff functions of a game, it gives approximate equilibria with supports of logarithmic
size.

## Main definitions

* `TauCeti.IsKUniform k x`: `x` is the uniform distribution on a multiset of `k` actions.

## Main results

* `TauCeti.isKUniform_zero_iff`, `TauCeti.isKUniform_one_iff`: the only `0`-uniform vector is
  `0`, and the `1`-uniform vectors are the pure strategies.
* `TauCeti.IsKUniform.mem_simplex`: for `k ≠ 0`, a `k`-uniform vector is a mixed strategy.
* `Multiset.count_div_dotProduct`: against `v`, the uniform distribution on `s` pays the average
  of `v` over `s`.
* `TauCeti.exists_isKUniform_ge`: the sampling theorem.

## References

* R. J. Lipton and N. E. Young, *Simple strategies for large zero-sum games with applications to
  complexity theory*, STOC 1994; arXiv:cs/0205035v1 (2002), Definition 1 and Theorem 2 with its
  proof, p. 3. They attribute Theorem 2 also to I. Althöfer, *On sparse approximations to
  randomized strategies and convex combinations*, Linear Algebra Appl. 199 (1994).
* R. J. Lipton, E. Markakis and A. Mehta, *Playing large games using simple strategies*,
  Proceedings of the 4th ACM Conference on Electronic Commerce (2003), 36–41, for the term
  `k`-uniform strategy.
-/

public section

open Finset Matrix Convexity

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {k : ℕ} {x : ι → ℝ}

/-- `x` is `k`-uniform: it is the uniform distribution on a multiset `s` of `k` actions,
`x a = count a s / k`. For `k = 0` this forces `x = 0`, which is not a mixed strategy. -/
def IsKUniform (k : ℕ) (x : ι → ℝ) : Prop :=
  ∃ s : Multiset ι, Multiset.card s = k ∧ ∀ a, x a = (s.count a : ℝ) / k

/-- Unfolding `IsKUniform`. -/
theorem isKUniform_iff : IsKUniform k x ↔
    ∃ s : Multiset ι, Multiset.card s = k ∧ ∀ a, x a = (s.count a : ℝ) / k := Iff.rfl

/-- The only `0`-uniform vector is `0`. -/
@[simp]
theorem isKUniform_zero_iff : IsKUniform 0 x ↔ x = 0 := by
  refine ⟨fun ⟨_, _, hx⟩ ↦ funext fun a ↦ by simp [hx a], ?_⟩
  rintro rfl
  exact ⟨0, rfl, fun _ ↦ by simp⟩

/-- The `1`-uniform vectors are the pure strategies. -/
theorem isKUniform_one_iff : IsKUniform 1 x ↔ ∃ a, x = Pi.single a 1 := by
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hs
    refine ⟨a, funext fun b ↦ ?_⟩
    rw [hx b, Multiset.count_singleton, Pi.single_apply]
    split_ifs <;> simp
  · rintro ⟨a, rfl⟩
    refine ⟨{a}, rfl, fun b ↦ ?_⟩
    rw [Multiset.count_singleton, Pi.single_apply]
    split_ifs <;> simp

/-- Against `v`, the vector `count a s / k` pays the sum of `v` over the multiset `s`, divided
by `k`. For `k` the cardinality of `s` this is the average of `v` over `s`. -/
theorem _root_.Multiset.count_div_dotProduct [Fintype ι] (s : Multiset ι) (k : ℕ) (v : ι → ℝ) :
    (fun a ↦ (s.count a : ℝ) / k) ⬝ᵥ v = (s.map v).sum / k := by
  have h : ∑ a ∈ s.toFinset, s.count a • v a = ∑ a, s.count a • v a :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
      rw [Multiset.count_eq_zero.2 fun h ↦ ha (Multiset.mem_toFinset.2 h), zero_nsmul]
  rw [Finset.sum_multiset_map_count, h, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nsmul_eq_mul]
  ring

/-- For `k ≠ 0`, a `k`-uniform vector is a mixed strategy. -/
theorem IsKUniform.mem_simplex [Finite ι] (h : IsKUniform k x) (hk : k ≠ 0) :
    x ∈ simplex ι := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs, hx⟩ := h
  have hx' : x = fun a ↦ (s.count a : ℝ) / k := funext hx
  refine mem_simplex_iff.2 ⟨fun a ↦ by rw [hx a]; positivity, ?_⟩
  rw [← dotProduct_one, hx', Multiset.count_div_dotProduct]
  simp [hs, hk]

/-! ### The sampling theorem -/

omit [DecidableEq ι] in
/-- Hoeffding's inequality for `k` independent draws from the mixed strategy `x` and one function
`g` with values in `[0, 1]`: the draws `ω` whose total payoff falls short of `k` times the mean
by at least `k * ε` have total probability at most `Real.exp (-(2 * k * ε ^ 2))`. -/
private theorem sum_filter_prod_le_exp [Fintype ι] (hx : x ∈ simplex ι) {g : ι → ℝ}
    (hg : ∀ a, g a ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (hk : (0 : ℝ) < k) :
    ∑ ω : Fin k → ι with k * ε ≤ ∑ s, (x ⬝ᵥ g - g (ω s)), ∏ s, x (ω s) ≤
      Real.exp (-(2 * k * ε ^ 2)) := by
  classical
  obtain ⟨p, hp⟩ := simplex_def ι ▸ hx
  have h := StdSimplex.sum_filter_prod_weights_le_exp (fun _ : Fin k ↦ p) (fun _ ↦ -g)
    (a := fun _ ↦ -1) (b := fun _ ↦ 0)
    (fun _ a ↦ ⟨by simpa using (hg a).2, by simpa using (hg a).1⟩) (mul_nonneg hk.le hε)
  simp only [hp, Pi.neg_apply, dotProduct_neg, sub_neg_eq_add, neg_add_eq_sub, zero_add,
    one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq (congr_arg Real.exp ?_)
  field_simp

omit [DecidableEq ι] in
/-- The sampling step: if `Real.log |J| < 2 * k * ε ^ 2`, some draw `ω` of `k` actions, each
played with positive probability by `x`, loses less than `ε` against `x` on every function. -/
private theorem exists_forall_lt_sum_div [Fintype ι] {J : Type*} [Fintype J] {f : J → ι → ℝ}
    (hf : ∀ c a, f c a ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ simplex ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hk0 : (0 : ℝ) < k) (hk : Real.log (Fintype.card J) < 2 * k * ε ^ 2) :
    ∃ ω : Fin k → ι, (∏ s, x (ω s)) ≠ 0 ∧ ∀ c, ∑ s, (x ⬝ᵥ f c - f c (ω s)) < k * ε := by
  classical
  -- The draw `ω` has probability `w ω`, and these probabilities sum to `1`.
  set w : (Fin k → ι) → ℝ := fun ω ↦ ∏ s, x (ω s)
  obtain ⟨hw0, hw1⟩ := mem_simplex_iff.1 (prod_mem_simplex (A := fun _ : Fin k ↦ ι) fun _ ↦ hx)
  have hlt : Fintype.card J * Real.exp (-(2 * k * ε ^ 2)) < 1 := by
    rcases (Fintype.card J).eq_zero_or_pos with h | h
    · simp [h]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact (Real.log_lt_iff_lt_exp (by exact_mod_cast h)).1 hk
  by_contra! h
  -- Otherwise every draw of positive probability is bad for some function: union bound.
  have hle (ω : Fin k → ι) :
      w ω ≤ ∑ c, if k * ε ≤ ∑ s, (x ⬝ᵥ f c - f c (ω s)) then w ω else 0 := by
    by_cases hω : w ω = 0
    · rw [hω]
      exact sum_nonneg fun c _ ↦ by split_ifs <;> simp
    obtain ⟨c, hc⟩ := h ω hω
    refine le_trans (by rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]) (single_le_sum (f := fun c ↦
      if k * ε ≤ ∑ s, (x ⬝ᵥ f c - f c (ω s)) then w ω else 0)
      (fun c _ ↦ by split_ifs; exacts [hw0 ω, le_rfl]) (mem_univ c))
  have : (1 : ℝ) ≤ Fintype.card J * Real.exp (-(2 * k * ε ^ 2)) := calc
    1 = ∑ ω, w ω := hw1.symm
    _ ≤ ∑ ω, ∑ c, if k * ε ≤ ∑ s, (x ⬝ᵥ f c - f c (ω s)) then w ω else 0 :=
      sum_le_sum fun ω _ ↦ hle ω
    _ = ∑ c, ∑ ω with k * ε ≤ ∑ s, (x ⬝ᵥ f c - f c (ω s)), w ω := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _c : J, Real.exp (-(2 * k * ε ^ 2)) :=
      sum_le_sum fun c _ ↦ sum_filter_prod_le_exp hx (hf c) hε hk0
    _ = _ := by simp
  linarith

/-- **The sampling theorem** (Althöfer; Lipton and Young). Let `f` be a finite family of
functions with values in `[0, 1]`, `x` a mixed strategy, `ε ≥ 0`, and `k` with
`Real.log |J| < 2 * k * ε ^ 2` (so in fact `ε > 0` and `k ≥ 1`). Then some `k`-uniform `x'`,
supported inside the support of `x`, loses at most `ε` against `x` on every function:
`x ⬝ᵥ f c - ε ≤ x' ⬝ᵥ f c`. -/
theorem exists_isKUniform_ge [Fintype ι] {J : Type*} [Fintype J] (f : J → ι → ℝ)
    (hf : ∀ c a, f c a ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ simplex ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : Real.log (Fintype.card J) < 2 * k * ε ^ 2) :
    ∃ x', IsKUniform k x' ∧ (∀ a, x' a ≠ 0 → x a ≠ 0) ∧ ∀ c, x ⬝ᵥ f c - ε ≤ x' ⬝ᵥ f c := by
  -- The hypothesis forces `k ≠ 0`, since `Real.log |J| ≥ 0`.
  have hk0 : (0 : ℝ) < k := by
    by_contra! h
    rw [le_antisymm h k.cast_nonneg, mul_zero, zero_mul] at hk
    exact hk.not_ge (Real.log_natCast_nonneg _)
  obtain ⟨ω, hω0, hω⟩ := exists_forall_lt_sum_div hf hx hε hk0 hk
  -- The uniform distribution on the multiset of the draws.
  refine ⟨fun a ↦ ((univ.val.map ω).count a : ℝ) / k, ⟨_, by simp, fun a ↦ rfl⟩,
    fun a ha ↦ ?_, fun c ↦ ?_⟩
  · have hmem : a ∈ univ.val.map ω :=
      Multiset.count_ne_zero.1 fun h ↦ ha (by simp only [h, Nat.cast_zero, zero_div])
    obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 hmem
    exact prod_ne_zero_iff.1 hω0 s (mem_univ s)
  · rw [Multiset.count_div_dotProduct, Multiset.map_map, sum_map_val, le_div_iff₀ hk0]
    have := hω c
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [Function.comp_apply]
    linarith

end TauCeti
