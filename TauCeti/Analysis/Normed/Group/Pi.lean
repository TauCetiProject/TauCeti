/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Norms on products

The norm on a nonempty finite product of seminormed groups is the maximum of the coordinate norms,
so it is attained at some coordinate (`Pi.exists_norm_apply_eq_norm`). Hence for every positive
exponent `n` its `n`-th power is at most the sum of the `n`-th powers of the coordinate norms
(`Pi.norm_pow_le_sum_norm_pow`). Replacing a coordinate of a point of the closed ball of radius `R`
about `0` by an element of norm at most `R` stays in that ball (`Pi.norm_update_le`).

Over an arbitrary index type, every coordinate of `Pi.single i c` has norm at most `‖c‖`
(`Pi.norm_single_apply_le`).

In a finite product of copies of one seminormed group, a difference of two coordinates has norm at
most twice the norm (`Pi.norm_sub_le_two_mul_norm`). For real coordinates this is
`|v i - v j| ≤ 2 * ‖v‖` (`Pi.abs_sub_le_two_mul_norm`), with equality at `v = eᵢ - eⱼ`
(`Pi.abs_sub_eq_two_mul_norm_single_sub_single`). For a non-unital seminormed ring, a row of
coefficients against a vector satisfies `‖∑ⱼ aⱼ wⱼ‖ ≤ (∑ⱼ ‖aⱼ‖) ‖w‖` (`Pi.norm_sum_mul_le`). In a
finite product of seminormed groups, the decay weight `(1 + ‖s‖) ^ (-k |ι|)` is at most the
product `∏ᵢ (1 + ‖sᵢ‖) ^ (-k)` of the coordinate weights (`Pi.inv_one_add_norm_pow_le_prod`).
For a real vector, the dot product `x ⬝ᵥ x` is at most `|ι| ‖x‖²`
(`TauCeti.dotProduct_self_le_card_mul_sq_norm`).

For signed weights, `TauCeti.exists_uniform_weighted_error_le` bounds
the weighted errors uniformly from above. A uniform limit in nonnegative
weighted coefficient norms preserves decay at infinity
(`TauCeti.tendsto_cofinite_zero_of_forall_tendsto_cofinite_zero_of_weighted_uniform_limit`).
-/

public section

/-- The norm on a nonempty finite product of seminormed groups is attained at some coordinate. -/
theorem Pi.exists_norm_apply_eq_norm {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) : ∃ i, ‖f i‖ = ‖f‖ := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i ↦ ‖f i‖₊
  exact ⟨i, by rw [Pi.norm_def, hi, coe_nnNorm]⟩

/-- The `n`-th power of the norm on a finite product is at most the sum of the `n`-th powers of
the coordinate norms, for every positive exponent `n`. -/
theorem Pi.norm_pow_le_sum_norm_pow {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (f : ∀ i, E i) {n : ℕ} (hn : n ≠ 0) :
    ‖f‖ ^ n ≤ ∑ i, ‖f i‖ ^ n := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim f 0, hn]
  obtain ⟨i, hi⟩ := Pi.exists_norm_apply_eq_norm f
  rw [← hi]
  exact Finset.single_le_sum (f := fun i ↦ ‖f i‖ ^ n) (fun _ _ ↦ by positivity)
    (Finset.mem_univ i)

/-- Every coordinate of `Pi.single i c` has norm at most `‖c‖`, over any index type. -/
theorem Pi.norm_single_apply_le {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (i j : ι) (c : E i) :
    ‖(Pi.single i c : ∀ j, E j) j‖ ≤ ‖c‖ := by
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

/-- Replacing a coordinate of a point of norm at most `R` in a finite product by an element of norm
at most `R` gives a point of norm at most `R`. -/
theorem Pi.norm_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] {x : ∀ i, E i} {i : ι} {y : E i} {R : ℝ} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) : ‖Function.update x i y‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg y).trans hy)).2 fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hy
    · simpa [Function.update_of_ne hj] using (norm_le_pi_norm x j).trans hx

/-- In the sup norm, a difference of two coordinates has norm at most twice the norm. -/
theorem Pi.norm_sub_le_two_mul_norm {ι : Type*} [Fintype ι] {E : Type*} [SeminormedAddGroup E]
    (v : ι → E) (i j : ι) : ‖v i - v j‖ ≤ 2 * ‖v‖ := by
  linarith [norm_sub_le (v i) (v j), norm_le_pi_norm v i, norm_le_pi_norm v j]

/-- In the sup norm, a difference of two real coordinates is at most twice the norm. -/
theorem Pi.abs_sub_le_two_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i j : ι) :
    |v i - v j| ≤ 2 * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact Pi.norm_sub_le_two_mul_norm v i j

/-- The vector `eᵢ - eⱼ` attains the bound `Pi.abs_sub_le_two_mul_norm`. -/
theorem Pi.abs_sub_eq_two_mul_norm_single_sub_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) :
    |(Pi.single i 1 - Pi.single j 1 : ι → ℝ) i - (Pi.single i 1 - Pi.single j 1 : ι → ℝ) j| =
      2 * ‖(Pi.single i 1 - Pi.single j 1 : ι → ℝ)‖ := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  rw [← dist_eq_norm, dist_single_single i j _ _ hij]
  norm_num [hij, hij.symm]

/-- In the sup norm, a row of coefficients against a vector: `‖∑ⱼ aⱼ wⱼ‖ ≤ (∑ⱼ ‖aⱼ‖) ‖w‖`. -/
theorem Pi.norm_sum_mul_le {ι : Type*} [Fintype ι] {E : Type*} [NonUnitalSeminormedRing E]
    (a w : ι → E) :
    ‖∑ j, a j * w j‖ ≤ (∑ j, ‖a j‖) * ‖w‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (norm_nonneg _)))

/-- In the sup norm on a finite product, `(1 + ‖s‖) ^ (-k |ι|) ≤ ∏ᵢ (1 + ‖sᵢ‖) ^ (-k)`. -/
theorem Pi.inv_one_add_norm_pow_le_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (s : ∀ i, E i) (k : ℕ) :
    ((1 + ‖s‖) ^ (k * Fintype.card ι))⁻¹ ≤ ∏ i, ((1 + ‖s i‖) ^ k)⁻¹ := by
  rw [Finset.prod_inv_distrib, pow_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ by positivity) (Finset.prod_le_prod₀
    (fun _ _ ↦ by positivity) fun i _ ↦
      pow_le_pow_left₀ (by positivity) (by linarith [norm_le_pi_norm s i]) k)

/-- The dot product of a real vector with itself is at most the number of coordinates times the
square of its sup norm. -/
theorem TauCeti.dotProduct_self_le_card_mul_sq_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = Fintype.card ι * ‖x‖ ^ 2 := by simp

open Filter Topology in
/-- Suppose that for every `ε > 0`, all sufficiently late pairs of families have weighted
errors less than `ε` at every coordinate. Then there is a family `a` such that
`‖A k t - a t‖ * w t ≤ ε` eventually in `k`, uniformly in `t`, for every `ε > 0`.
When `0 < w t`, dividing this bound by `w t` gives convergence of `A k t` to `a t`.
Nonpositive weights impose no condition on the coefficients. -/
theorem TauCeti.exists_uniform_weighted_error_le {ι E : Type*}
    [SeminormedAddCommGroup E] [CompleteSpace E] (w : ι → ℝ) (A : ℕ → ι → E)
    (hC : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ t, ‖A k t - A l t‖ * w t < ε) :
    ∃ a : ι → E, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, ‖A k t - a t‖ * w t ≤ ε := by
  have hlim : ∀ t, ∃ a : E, 0 < w t → Tendsto (fun k ↦ A k t) atTop (𝓝 a) := fun t ↦ by
    by_cases ht : 0 < w t
    · refine (cauchySeq_tendsto_of_complete ?_).imp fun a ha _ ↦ ha
      refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hC (ε * w t) (mul_pos hε ht)
      exact ⟨N, fun k hk l hl ↦ by
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_right (hN k hk l hl t) ht.le⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose a ha using hlim
  refine ⟨a, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC ε hε
  refine ⟨N, fun k hk t ↦ ?_⟩
  by_cases ht : 0 < w t
  · exact le_of_tendsto (((tendsto_const_nhds.sub (ha t ht)).norm).mul_const (w t))
      (eventually_atTop.mpr ⟨N, fun l hl ↦ (hN k hk l hl t).le⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (not_lt.mp ht)).trans hε.le

open Filter Topology in
/-- A uniform limit in nonnegative weighted coefficient norms preserves decay at infinity. -/
theorem TauCeti.tendsto_cofinite_zero_of_forall_tendsto_cofinite_zero_of_weighted_uniform_limit
    {ι E : Type*} [SeminormedAddGroup E] (w : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (A : ℕ → ι → E) (a : ι → E)
    (hres : ∀ k, Tendsto (fun t ↦ ‖A k t‖ * w t) cofinite (𝓝 0))
    (hunif : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t, ‖A k t - a t‖ * w t ≤ ε) :
    Tendsto (fun t ↦ ‖a t‖ * w t) cofinite (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ .of_forall fun t ↦
    hb.trans_le (mul_nonneg (norm_nonneg _) (hw t)), fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  filter_upwards [(hres N).eventually (gt_mem_nhds (half_pos hε))] with t ht
  calc
    ‖a t‖ * w t ≤ ‖A N t‖ * w t + ‖A N t - a t‖ * w t := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub _ _) (hw t)
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le ht (hN N le_rfl t)
    _ = ε := add_halves ε
