/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Combinatorics.Additive.AP.Three.Behrend
import TauCeti.Combinatorics.Additive.LinearEquation.Convex.Bound

/-!
# Behrend's construction for convex linear equations

Let `a₁, …, a_k` be positive integers with sum `b`. The equation `a₁ x₁ + ⋯ + a_k x_k = b y`
expresses `y` as a weighted mean of `x₁, …, x_k`, and Behrend's sphere construction gives large
sets of integers in which it has only the trivial solutions `x₁ = ⋯ = x_k = y`.

The points `v` of `{0, …, d - 1}ⁿ` with `∑ⱼ vⱼ² = R` (`Behrend.sphere n d R`) are read as base-`D`
digits by `Behrend.map D`, where `b (d - 1) < D`. If `∑ aᵢ xᵢ = b y` for the readings `xᵢ` of `vᵢ`
and `y` of `w`, then every `vᵢ = w` (`Behrend.eq_of_sum_mul_map_eq`): both sides are readings of
digit vectors with entries at most `b (d - 1) < D`, so `∑ aᵢ vᵢ = b w`, and then
`∑ aᵢ ‖vᵢ - w‖² = b R - 2 b R + b R = 0`. A sphere with at least `dⁿ / (n d²)` points
(`Behrend.exists_large_sphere`) gives the combinatorial form
`TauCeti.exists_forall_eq_of_sum_mul_eq_of_mul_lt`. The choice of `n` and `d` in
`TauCeti.Behrend.exists_convex_params` then gives the bound
`|A| ≥ N exp (-3 √(2 log (2 b)) √(log N))` for `A ⊆ [0, N)`; when `log N < (3 √(2 log (2 b)))²` this
bound is at most `1`, and when `b < 2` the equation is `x₁ = y` (or empty), so all of `[0, N)`
qualifies.

## Main declarations

* `TauCeti.exists_forall_eq_of_sum_mul_eq_of_mul_lt`: for `k ≠ 0` and `(∑ aᵢ) (d - 1) < D`, some
  `A ⊆ [0, Dⁿ)` with `|A| ≥ dⁿ / (n d²)` in which `∑ aᵢ xᵢ = (∑ aᵢ) y` forces every `xᵢ = y`.
* `TauCeti.exists_forall_eq_of_sum_mul_eq`: for every `N`, such a set `A ⊆ [0, N)` with
  `|A| ≥ N exp (-3 √(2 log (2 ∑ aᵢ)) √(log N))`.

## References

* F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*,
  Proc. Nat. Acad. Sci. 32 (1946), 331–332.
* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, arXiv:1408.2568v1 (2014), §1, after (1.1): the extension of Behrend's argument
  to these equations.
* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press (2023), Theorem 2.5.1 and its proof (the equation `x + z = 2 y`)
  and Exercise 2.5.4 (the equation `x + y + z = 3 w`).
-/

public section

open Finset

namespace TauCeti

/-- **Behrend's construction for convex equations**, combinatorial form. Let `a₁, …, a_k` be
positive integers, `k ≠ 0`, with sum `b`, and let `b (d - 1) < D`. Some `A ⊆ [0, Dⁿ)` with
`|A| ≥ dⁿ / (n d²)` has the property that `a₁ x₁ + ⋯ + a_k x_k = b y` with all variables in `A`
forces `x₁ = ⋯ = x_k = y`. -/
theorem exists_forall_eq_of_sum_mul_eq_of_mul_lt {k n d D : ℕ} (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hk : k ≠ 0) (hD : (∑ i, a i) * (d - 1) < D) :
    ∃ A ⊆ range (D ^ n),
      (∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) →
        ∑ i, a i * x i = (∑ i, a i) * y → ∀ i, x i = y) ∧
      ((d ^ n : ℕ) / (n * d ^ 2 : ℕ) : ℝ) ≤ #A := by
  obtain ⟨R, hR⟩ := Behrend.exists_large_sphere n d
  have hb : 1 ≤ ∑ i, a i := (ha ⟨0, Nat.pos_of_ne_zero hk⟩).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hlt (x : Fin n → ℕ) (hx : x ∈ Behrend.sphere n d R) (j : Fin n) : x j < D :=
    ((Nat.le_sub_one_of_lt (Behrend.mem_box.1 (Behrend.sphere_subset_box hx) j)).trans
      (Nat.le_mul_of_pos_left _ hb)).trans_lt hD
  have hinj : Set.InjOn (Behrend.map D) (Behrend.sphere n d R) :=
    Behrend.map_injOn.mono fun x hx => hlt x hx
  refine ⟨(Behrend.sphere n d R).image (Behrend.map D), fun y hy => ?_, ?_,
    by rwa [card_image_of_injOn hinj]⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (Behrend.map_lt_pow (hlt x hx))
  intro x y hy hx h
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
  choose v hv hvx using fun i => mem_image.1 (hx i)
  intro i
  rw [← hvx i]
  exact congrArg _ (Behrend.eq_of_sum_mul_map_eq ha hD hv hw (by simpa only [hvx] using h) i)

/-- With positive coefficients of sum `b < 2` (so `k ≤ 1`), the equation
`a₁ x₁ + ⋯ + a_k x_k = b y` forces every `xᵢ = y`. -/
private theorem forall_eq_of_sum_lt_two {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∑ i, a i < 2) (x : Fin k → ℕ) (y : ℕ) (h : ∑ i, a i * x i = (∑ i, a i) * y) (i : Fin k) :
    x i = y := by
  have hsub (j : Fin k) (hji : j ≠ i) : False := by
    have := sum_le_sum_of_subset (f := a) (subset_univ {i, j})
    rw [sum_pair hji.symm] at this
    have := ha i
    have := ha j
    omega
  rw [Fintype.sum_eq_single i fun j hj => (hsub j hj).elim,
    Fintype.sum_eq_single i fun j hj => (hsub j hj).elim] at h
  exact Nat.eq_of_mul_eq_mul_left (ha i) h

/-- If `log N < C²` with `0 ≤ C`, then `N exp (-C √(log N)) ≤ 1`. -/
private theorem mul_exp_neg_mul_sqrt_log_le_one {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hN : Real.log N < C ^ 2) : (N : ℝ) * Real.exp (-C * √(Real.log N)) ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl | hN0
  · simp
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN0)
  have hs : √(Real.log N) ≤ C := by
    simpa only [Real.sqrt_sq hC] using Real.sqrt_le_sqrt hN.le
  nth_rw 1 [← Real.exp_log (by exact_mod_cast hN0 : (0 : ℝ) < N)]
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [Real.sq_sqrt hL, Real.sqrt_nonneg (Real.log N)]

/-- **Behrend's construction for convex equations.** Let `a₁, …, a_k` be positive integers with
sum `b`. For every `N` there is `A ⊆ [0, N)` in which `a₁ x₁ + ⋯ + a_k x_k = b y` forces
`x₁ = ⋯ = x_k = y`, with `|A| ≥ N exp (-3 √(2 log (2 b)) √(log N))`. -/
theorem exists_forall_eq_of_sum_mul_eq {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 0 < a i) (N : ℕ) :
    ∃ A ⊆ range N,
      (∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) →
        ∑ i, a i * x i = (∑ i, a i) * y → ∀ i, x i = y) ∧
      (N : ℝ) * Real.exp (-(3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ)))) * √(Real.log N)) ≤
        #A := by
  have hcast : ((∑ i, a i : ℕ) : ℝ) = ∑ i, (a i : ℝ) := Nat.cast_sum _ _
  have hC : 0 ≤ 3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ))) := by positivity
  rcases lt_or_ge (∑ i, a i) 2 with hb | hb
  · refine ⟨range N, subset_rfl, fun x y _ _ => forall_eq_of_sum_lt_two ha hb x y, ?_⟩
    rw [card_range]
    refine mul_le_of_le_one_right (Nat.cast_nonneg N) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hC) (Real.sqrt_nonneg _)
  rcases lt_or_ge (Real.log N) ((3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ)))) ^ 2) with hN | hN
  · rcases N.eq_zero_or_pos with rfl | hN0
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    refine ⟨{0}, singleton_subset_iff.2 (mem_range.2 hN0), ?_, ?_⟩
    · simp only [mem_singleton]
      intro x y hy hx _ i
      rw [hx i, hy]
    · simpa only [card_singleton, Nat.cast_one] using mul_exp_neg_mul_sqrt_log_le_one hC hN
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hb
  have hbound := Behrend.exists_convex_params (N := N) hb
  rw [hcast] at hbound
  obtain ⟨n, d, hD, hNd⟩ := hbound hN
  obtain ⟨A, hA, hsol, hcard⟩ :=
    exists_forall_eq_of_sum_mul_eq_of_mul_lt (n := n) a ha hk (Nat.lt_succ_self _)
  exact ⟨A, hA.trans (range_subset_range.2 hD), hsol, hNd.trans hcard⟩

end TauCeti
