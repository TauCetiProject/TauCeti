/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.BestApproximation
public import TauCeti.Analysis.Polynomial.EquispacedNode
public import TauCeti.Analysis.Polynomial.LebesgueConstant
import TauCeti.Examples.Analysis.Polynomial.BestApproximation
import TauCeti.Examples.Analysis.Polynomial.LebesgueConstant.Equispaced
import TauCeti.LinearAlgebra.Lagrange

/-!
# Examples of Lebesgue's inequality

Lebesgue's inequality `TauCeti.norm_sub_interpolate_le` bounds the error of interpolating `f` at
`n + 1` distinct nodes of `[a, b]` by `(1 + Λ) Eₙ(f)`, where `Λ` is the Lebesgue constant of the
nodes and `Eₙ(f)` the error of best uniform approximation by polynomials of degree at most `n`.
In the examples below both sides are computed.

* For `x ↦ x ^ (n + 1)` on `[-1, 1]`, where `Eₙ = 2⁻ⁿ`, the bound is `(1 + Λ) / 2 ^ n` for every
  choice of distinct nodes in `[-1, 1]`.
* Interpolating `x ↦ x ^ 3` at `-1`, `0`, `1` gives the line `x ↦ x`. The error `x ^ 3 - x` has
  norm `2 / (3 √3) = 0.3849…`, and the bound is `(1 + 5 / 4) · (1 / 4) = 9 / 16 = 0.5625`.
* For one node `c` the Lebesgue constant is `1`, and the inequality reads
  `‖f - f c‖ ≤ 2 E₀(f)`. For `f = x` on `[-1, 1]` and `c = 1` both sides are `2`, so the factor
  `1 + Λ` cannot be lowered there.
-/

public section

namespace TauCeti.Examples.LebesgueInequality

open Finset Polynomial

/-! ### Monomials at arbitrary nodes -/

/-- **Lebesgue's inequality for `x ↦ x ^ (n + 1)`.** Interpolating it at more than `n`
distinct nodes of `[-1, 1]` errs by at most `(1 + Λ) / 2 ^ n` on `[-1, 1]`, where `Λ` is the
Lebesgue constant of the nodes. -/
theorem norm_X_pow_succ_sub_interpolate_le {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {v : ι → ℝ} {n : ℕ} (hs : n < #s) (hv : Set.InjOn v s)
    (hmem : ∀ i ∈ s, v i ∈ Set.Icc (-1) 1) :
    ‖(X ^ (n + 1) : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (Lagrange.interpolate s v (fun i ↦ v i ^ (n + 1))).toContinuousMapOn (Set.Icc (-1) 1)‖ ≤
      (1 + lebesgueConstant (-1) 1 s v) / 2 ^ n := by
  -- Labels outside `s` may name points outside `[-1, 1]`: project them into the interval.
  let w : ι → Set.Icc (-1 : ℝ) 1 := fun i ↦ Set.projIcc (-1) 1 (by norm_num) (v i)
  have hw : Set.EqOn (fun i ↦ (w i : ℝ)) v s := fun i hi ↦
    congrArg Subtype.val (Set.projIcc_of_mem _ (hmem i hi))
  have hw' : Set.InjOn (fun i ↦ (w i : ℝ)) s := hv.congr hw.symm
  have h := norm_sub_interpolate_le hs hw'
    ((X ^ (n + 1) : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1))
  have hinterp : Lagrange.interpolate s (fun i ↦ (w i : ℝ)) (fun i ↦ (w i : ℝ) ^ (n + 1)) =
      Lagrange.interpolate s v (fun i ↦ v i ^ (n + 1)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hv (Lagrange.degree_interpolate_lt _ hw')
      fun i hi ↦ ?_
    rw [← hw hi]
    exact Lagrange.eval_interpolate_at_node _ hw' hi
  simp only [toContinuousMapOn_apply, toContinuousMap_apply, eval_pow, eval_X] at h
  rwa [hinterp, lebesgueConstant_congr hw,
    (BestApproximation.norm_sub_interpolate_and_bestApproxError_X_pow_succ n).2,
    ← div_eq_mul_inv] at h

/-! ### `x ↦ x ^ 3` at three equally spaced nodes -/

/-- Interpolating `x ↦ x ^ 3` at the nodes `-1`, `0`, `1` gives the line `x ↦ x`. -/
theorem interpolate_pow_three_equispacedNode_two :
    Lagrange.interpolate (range 3) (equispacedNode 2) (fun i ↦ equispacedNode 2 i ^ 3) = X := by
  have h := Lagrange.interpolate_pow_card (s := range 3)
    (equispacedNode_injective two_ne_zero).injOn
  rw [card_range] at h
  rw [h, Lagrange.nodal, prod_range_succ, prod_range_succ, prod_range_one]
  norm_num [equispacedNode_def]
  ring

/-- On `[-1, 1]` the norm of `x ^ 3 - x`, the error of interpolating `x ↦ x ^ 3` at `-1`, `0`, `1`,
is `2 / (3 √3)`. -/
theorem norm_X_pow_three_sub_X :
    ‖(X ^ 3 : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)‖ = 2 / (3 * √3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h32 : 3 / 2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hE : 2 / (3 * √3) = 2 * √3 / 9 := by
    field_simp
    linarith
  rw [hE]
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).2 fun ⟨x, hx⟩ ↦ ?_) ?_
  · simp only [sub_apply, toContinuousMapOn_apply, toContinuousMap_apply, eval_pow, eval_X,
      Real.norm_eq_abs, abs_le]
    -- Both differences from the bound are a square times a factor nonnegative on `[-1, 1]`.
    have h₁ := mul_nonneg (sq_nonneg (x - √3 / 3)) (by linarith [hx.1] : 0 ≤ x + 2 * √3 / 3)
    have h₂ := mul_nonneg (sq_nonneg (x + √3 / 3)) (by linarith [hx.2] : 0 ≤ 2 * √3 / 3 - x)
    constructor
    · linear_combination h₁ + (2 * √3 / 27 - x / 3) * h3
    · linear_combination h₂ + (2 * √3 / 27 + x / 3) * h3
  · -- The norm is attained at `-√3 / 3`.
    have hmem : -(√3 / 3) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
    refine le_of_eq_of_le ?_ (((X ^ 3 : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)).apply_le_norm ⟨_, hmem⟩)
    simp only [sub_apply, toContinuousMapOn_apply, toContinuousMap_apply, eval_pow, eval_X]
    linear_combination √3 / 27 * h3

/-- Lebesgue's bound for `x ↦ x ^ 3` at the nodes `-1`, `0`, `1` is `(1 + 5 / 4) · (1 / 4)`,
that is `9 / 16`. -/
theorem one_add_lebesgueConstant_mul_bestApproxError_X_pow_three :
    (1 + lebesgueConstant (-1) 1 (range 3) (equispacedNode 2)) *
      bestApproxError (-1) 1 2 ((X ^ 3 : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)) = 9 / 16 := by
  rw [Equispaced.lebesgueConstant_equispacedNode_two,
    (BestApproximation.norm_sub_interpolate_and_bestApproxError_X_pow_succ 2).2]
  norm_num

/-- Lebesgue's inequality for `x ↦ x ^ 3` at the nodes `-1`, `0`, `1` reads
`2 / (3 √3) ≤ 9 / 16`. -/
example : 2 / (3 * √3) ≤ 9 / 16 := by
  have h := norm_X_pow_succ_sub_interpolate_le (s := range 3) (n := 2) (by simp)
    (equispacedNode_injective two_ne_zero).injOn
    (fun i hi ↦ equispacedNode_mem_Icc two_ne_zero (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  rw [interpolate_pow_three_equispacedNode_two, norm_X_pow_three_sub_X,
    Equispaced.lebesgueConstant_equispacedNode_two] at h
  norm_num at h ⊢
  exact h

/-- The error `2 / (3 √3)` of interpolating `x ↦ x ^ 3` at `-1`, `0`, `1` lies strictly between the
best error `E₂(x ^ 3) = 1 / 4` and Lebesgue's bound `9 / 16`; to four decimal places it
is `0.3849`. -/
example : 1 / 4 < 2 / (3 * √3) ∧ 2 / (3 * √3) ∈ Set.Ioo 0.38485 0.38495 ∧
    2 / (3 * √3) < 9 / 16 := by
  have hlo : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpos : 0 < 3 * √3 := by positivity
  simp only [Set.mem_Ioo, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-! ### One node -/

/-- Lebesgue's inequality for the single node `c`: on `[a, b]` a continuous function differs from
its value at `c` by at most twice the error of the best constant. -/
theorem norm_sub_C_le_two_mul_bestApproxError_zero {a b : ℝ} (c : Set.Icc a b)
    (f : C(Set.Icc a b, ℝ)) :
    ‖f - (C (f c)).toContinuousMapOn (Set.Icc a b)‖ ≤ 2 * bestApproxError a b 0 f := by
  have h := norm_sub_interpolate_le (n := 0) (s := {()}) (by simp) (v := fun _ ↦ c) (by simp) f
  rwa [Lagrange.interpolate_singleton,
    lebesgueConstant_singleton _ _ (c.property.1.trans c.property.2), one_add_one_eq_two] at h

/-- For `f = x` on `[-1, 1]` and the node `c = 1`, both sides of Lebesgue's inequality are `2`. -/
theorem norm_X_sub_one_and_two_mul_bestApproxError_zero_X :
    ‖(X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)‖ = 2 ∧
    2 * bestApproxError (-1) 1 0 ((X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)) = 2 := by
  have hE : bestApproxError (-1) 1 0 ((X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)) = 1 := by
    simpa using (BestApproximation.norm_sub_interpolate_and_bestApproxError_X_pow_succ 0).2
  refine ⟨le_antisymm ?_ ?_, by rw [hE, mul_one]⟩
  · simpa [hE] using norm_sub_C_le_two_mul_bestApproxError_zero ⟨1, by norm_num⟩
      ((X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1))
  · have h := ((X : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1) -
      (1 : ℝ[X]).toContinuousMapOn (Set.Icc (-1) 1)).norm_coe_le_norm ⟨-1, by norm_num⟩
    norm_num at h
    exact h

end TauCeti.Examples.LebesgueInequality
