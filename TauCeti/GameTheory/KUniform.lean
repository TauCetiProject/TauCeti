/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Probability.Moments.SubGaussian.FiniteHoeffding

/-!
# `k`-uniform mixed strategies and the sampling theorem

A mixed strategy `x : ι → ℝ` is `k`-uniform if it is the uniform distribution on a multiset of
`k` actions: `x a = count a s / k` for a multiset `s` of cardinality `k`. These are the mixed
strategies with small supports and simple weights that sampling produces.

Fix a mixed strategy `x` on a finite action type, `ε ≥ 0` and a finite family of functions
into `[0, 1]`. The sampling theorem gives a `k`-uniform strategy `x'` supported inside the
support of `x` with `x ⬝ᵥ f c - ε ≤ x' ⬝ᵥ f c` for every function `f c`, as soon as
`Real.log |J| < 2 * k * ε ^ 2`, where `|J|` counts the functions. The proof draws `k` actions
independently from `x`. By Hoeffding's inequality
(`TauCeti.Probability.sum_filter_prod_weights_le_exp`) the draws lose at least `ε` on a fixed
function with probability at most `Real.exp (-2 * k * ε ^ 2)`, and the union bound over the
functions leaves a draw of positive probability that loses less than `ε` on all of them.

Testing each function together with its complement gives a two-sided bound on the same sample
when `Real.log (2 * |J|) < 2 * k * ε ^ 2`. For this bound the functions need only take values
in `[0, 1]` on the support of `x`. In `TauCeti.GameTheory.Bimatrix.Sampling`, the bound on pure
response payoffs gives a well-supported approximate equilibrium within the supports of a given
exact equilibrium in a finite bimatrix game with payoffs in `[0, 1]`.

## Main definitions

* `TauCeti.IsKUniform k x`: `x` is the uniform distribution on a multiset of `k` actions.

## Main results

* `TauCeti.isKUniform_zero_iff`, `TauCeti.isKUniform_one_iff`: the only `0`-uniform vector is
  `0`, and the `1`-uniform vectors are the pure strategies.
* `TauCeti.IsKUniform.mem_simplex`: for `k ≠ 0`, a `k`-uniform vector is a mixed strategy.
* `TauCeti.exists_isKUniform_ge`: the sampling theorem.
* `TauCeti.exists_isKUniform_abs_sub_le`: on a finite action type, the bound
  `Real.log (2 * |J|) < 2 * k * ε ^ 2` with `ε ≥ 0` gives two-sided error at most `ε` for a
  finite family of tests taking values in `[0, 1]` on the support of `x`.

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

/-- For `k ≠ 0`, a `k`-uniform vector is a mixed strategy. -/
theorem IsKUniform.mem_simplex [Finite ι] (h : IsKUniform k x) (hk : k ≠ 0) :
    x ∈ simplex ι := by
  have := Fintype.ofFinite ι
  obtain ⟨s, hs, hx⟩ := h
  have hx' : x = fun a ↦ (s.count a : ℝ) / k := funext hx
  refine mem_simplex_iff.2 ⟨fun a ↦ by rw [hx a]; positivity, ?_⟩
  rw [← dotProduct_one, hx', Multiset.natCast_count_div_dotProduct]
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
  have h := Probability.sum_filter_prod_weights_le_exp (fun _ : Fin k ↦ p) (fun _ ↦ -g)
    (a := fun _ ↦ -1) (b := fun _ ↦ 0)
    (fun _ a _ ↦ ⟨by simpa using (hg a).2, by simpa using (hg a).1⟩) (mul_nonneg hk.le hε)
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
    refine le_trans ?_ (single_le_sum (fun c _ ↦ ?_) (mem_univ c))
    · exact (ite_eq_left hc).ge
    · split_ifs; exacts [hw0 ω, le_rfl]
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
  · rw [Multiset.natCast_count_div_dotProduct, Multiset.map_map, sum_map_val, le_div_iff₀ hk0]
    have := hω c
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [Function.comp_apply]
    linarith

/-- Let `x` be a mixed strategy on a finite action type and `f` a finite family of functions
taking values in `[0, 1]` on its support. If `ε ≥ 0` and `log (2 * |J|) < 2 * k * ε ^ 2`, some
`k`-uniform mixed strategy supported inside the support of `x` approximates all the expectations
under `x` to within `ε`. -/
theorem exists_isKUniform_abs_sub_le [Fintype ι] {J : Type*} [Fintype J] (f : J → ι → ℝ)
    (hf : ∀ c a, x a ≠ 0 → f c a ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ simplex ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hk : Real.log (2 * Fintype.card J : ℕ) < 2 * k * ε ^ 2) :
    ∃ x', IsKUniform k x' ∧ x' ∈ simplex ι ∧ (∀ a, x' a ≠ 0 → x a ≠ 0) ∧
      ∀ c, |x' ⬝ᵥ f c - x ⬝ᵥ f c| ≤ ε := by
  -- Extending by zero off the support leaves both expectations unchanged.
  let g (c : J) (a : ι) := if x a = 0 then 0 else f c a
  have hg (c : J) (a : ι) : g c a ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [g, ite_mem]
    exact ⟨fun _ ↦ Set.left_mem_Icc.mpr zero_le_one, hf c a⟩
  -- A lower bound for the complement gives an upper bound for the original test.
  have htests : ∀ c a, Sum.elim g (fun j ↦ 1 - g j) c a ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (j | j) a
    · simpa only [Sum.elim_inl] using hg j a
    · simpa only [Sum.elim_inr, Pi.sub_apply, Pi.one_apply] using Set.Icc.one_sub_mem (hg j a)
  obtain ⟨x', hu, hs, h⟩ := exists_isKUniform_ge _ htests hx hε (k := k)
    (by simpa only [Fintype.card_sum, ← two_mul] using hk)
  have hpos := (Real.log_natCast_nonneg _).trans_lt hk
  have hk0 : k ≠ 0 := Nat.cast_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hpos.ne'))
  have hx' := hu.mem_simplex hk0
  refine ⟨x', hu, hx', hs, fun c ↦ ?_⟩
  have heq (z : ι → ℝ) (hz : ∀ a, z a ≠ 0 → x a ≠ 0) : z ⬝ᵥ g c = z ⬝ᵥ f c := by
    simpa only [dotProduct, smul_eq_mul] using
      univ.sum_smul_congr_of_ne_zero z (g c) (f c)
        (fun a _ ha ↦ by simp only [g, ite_eq_right (hz a ha)])
  have h₁ := h (Sum.inl c)
  have h₂ := h (Sum.inr c)
  simp only [Sum.elim_inl, Sum.elim_inr, dotProduct_sub, dotProduct_one,
    (mem_simplex_iff.1 hx).2, (mem_simplex_iff.1 hx').2, heq x' hs,
    heq x (fun _ ↦ id)] at h₁ h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith only [h₁, h₂]

end TauCeti
