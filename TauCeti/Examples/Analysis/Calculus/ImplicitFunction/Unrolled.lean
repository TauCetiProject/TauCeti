/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
public import TauCeti.Analysis.SpecialFunctions.Pow.CubeRoot
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Checks for iterative differentiation

Let `Φ : ℝ × ℝ → ℝ` be a family of contractions `Φ (l, ·)` with constant `q`, with fixed point
`w l = TauCeti.fixedPointMap Φ hc l`, and let `w_t l = (Φ (l, ·))^[t] 0` be its iterates from `0`.
Iterative differentiation approximates the derivative `w′` of the fixed point by `w_t′`, and the
hypergradient `F′` of `F l = E (l, w l)` by the derivative `F_t′` of `F_t l = E (l, w_t l)`.
Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Proposition 2.1 and Theorem 2.1, bound the two errors by
`(ν₂ + ν₁ L_Φ / (1 - q)) D t q ^ (t - 1) + L_Φ q ^ t / (1 - q)` and
`(c₁ + c₃) q ^ t + c₂ t q ^ (t - 1)`, where `‖w l‖ ≤ D`, `L_E` and `L_Φ` bound `∂_w E` and `∂_l Φ`
on the ball of radius `2 D`, `ν₁, ν₂, η₁, η₂` are the Lipschitz constants in the weights of
`∂_w Φ, ∂_l Φ, ∂_w E, ∂_l E`, and
`c₁ = (η₂ + η₁ L_Φ / (1 - q)) D`, `c₂ = (ν₂ + ν₁ L_Φ / (1 - q)) L_E D`, `c₃ = L_E L_Φ / (1 - q)`.

The iterates are written `fun l ↦ (fun w ↦ Φ (l, w))^[t] 0` throughout. This file works out
four families: two contracting ones on the line, for which both error bounds are proved, and two
(one on the line, one on `ℝ × ℝ`) where no slice is a contraction.

* **A quadratic inner problem.** The gradient step `w ↦ w - α (a w - l)` of `a w² / 2 - l w`, with
  `E (l, w) = (w - 1/2)² / 2 + l² / 2`. Here `ν₁ = ν₂ = 0` and `c₂ = 0`. The error of the
  derivative is exactly `|1 - α a| ^ t / |a|`, the hypergradient error has a closed form, and both
  bounds hold for every `t` and every contraction constant `q`, also when `1 - α a < 0`
  (`TauCeti.Examples.IterativeDifferentiation.norm_fderiv_iterate_quadStep_sub_le`,
  `TauCeti.Examples.IterativeDifferentiation.norm_fderiv_quadObjective_iterate_sub_le`).
* **A family that is not affine in the weights.** `Φ (l, w) = l + w / (2 (1 + w²))` at `l = 3/4`,
  whose fixed point is `1`, with `E (l, w) = (w - 2)² / 2 + l w`. Here `q = 1/2`, `ν₁ = 1`, and
  `c₂ ≠ 0`; both bounds hold for every `t`, by
  `TauCeti.Examples.IterativeDifferentiation.norm_fderiv_iterate_ratStep_three_fourths_sub_le` and
  `TauCeti.Examples.IterativeDifferentiation.norm_fderiv_ratObjective_iterate_three_fourths_sub_le`.
* **The contraction cannot be dropped.** The gradient step `w ↦ w - (w³ - l) / 2` of
  `w⁴ / 4 - l w` has no contracting slice. At `l = 0` the derivatives of its iterates are `t / 2`,
  which diverge (`TauCeti.Examples.IterativeDifferentiation.tendsto_deriv_iterate_cubicStep_zero`),
  while every map of its fixed points is the cube root, which is not differentiable at `0`, so its
  Fréchet derivative there is the junk value `0`
  (`TauCeti.Examples.IterativeDifferentiation.eq_cubeRoot_of_forall_cubicStep_eq_self`,
  `TauCeti.Examples.IterativeDifferentiation.not_differentiableAt_zero_of_forall_cubicStep_eq_self`,
  `TauCeti.Examples.IterativeDifferentiation.fderiv_zero_of_forall_cubicStep_eq_self`).
* **Non-unique inner minimizers.** The gradient step with step size `α` of `(w₁ + w₂ - l)² / 2`
  on `ℝ × ℝ` has a line of minimizers and no contracting slice. For `0 < α < 1` its iterates
  from `0` still converge, to the minimizer of least norm, and their derivatives converge to
  `(1/2, 1/2)`
  (`TauCeti.Examples.IterativeDifferentiation.tendsto_iterate_sumStep`).
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti.Examples.IterativeDifferentiation

/-! ### A quadratic inner problem -/

/-- The gradient step `w ↦ w - α (a w - l)` of the inner objective `a w² / 2 - l w`. -/
def quadStep (a α : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 - α * (a * p.2 - p.1)

@[simp]
theorem quadStep_apply (a α l w : ℝ) : quadStep a α (l, w) = w - α * (a * w - l) :=
  (rfl)

/-- The outer objective `(w - 1/2)² / 2 + l² / 2` of the quadratic check. -/
noncomputable def quadObjective (p : ℝ × ℝ) : ℝ :=
  (p.2 - 1 / 2) ^ 2 / 2 + p.1 ^ 2 / 2

@[simp]
theorem quadObjective_apply (l w : ℝ) : quadObjective (l, w) = (w - 1 / 2) ^ 2 / 2 + l ^ 2 / 2 :=
  (rfl)

/-- The slices of `quadStep a α` are contractions with constant `|1 - α a|` when it is below `1`.
For `a = 2` and `α = 1/4, 3/4` the constant is `1/2`; for `a = 1`, `α = 1/3` it is `2/3`. -/
theorem contractingWith_quadStep {a α : ℝ} (h : |1 - α * a| < 1) (l : ℝ) :
    ContractingWith ‖1 - α * a‖₊ fun w ↦ quadStep a α (l, w) := by
  refine ⟨by rwa [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one], ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq, ← abs_mul]
  exact le_of_eq (congrArg _ (by simp only [quadStep_apply]; ring))

/-- A Lipschitz constant of a slice of `quadStep a α` is at least `|1 - α a|`. -/
theorem abs_one_sub_mul_le_of_lipschitzWith_quadStep {a α l : ℝ} {q : ℝ≥0}
    (hq : LipschitzWith q fun w ↦ quadStep a α (l, w)) : |1 - α * a| ≤ q := by
  have := hq.dist_le_mul 1 0
  rw [Real.dist_eq, Real.dist_eq] at this
  simpa [show 1 - α * (a - l) - α * l = 1 - α * a by ring] using this

/-- The iterates of the quadratic gradient step from `0` are
`α l ∑_{i < t} (1 - α a) ^ i`. -/
theorem iterate_quadStep (a α l : ℝ) (t : ℕ) :
    (fun w ↦ quadStep a α (l, w))^[t] 0 = α * l * ∑ i ∈ Finset.range t, (1 - α * a) ^ i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, geom_sum_succ, quadStep_apply]
    ring

/-- The quadratic gradient step contracts only for `0 < α a`: a contraction constant `q` of its
slices satisfies `0 < α a`. -/
theorem mul_pos_of_contractingWith_quadStep {a α l : ℝ} {q : ℝ≥0}
    (hc : ContractingWith q fun w ↦ quadStep a α (l, w)) : 0 < α * a := by
  have h := abs_one_sub_mul_le_of_lipschitzWith_quadStep hc.2
  have hq : (q : ℝ) < 1 := hc.1
  by_contra! h'
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- The fixed point of `quadStep a α (l, ·)` is `l / a`, the critical point of `a w² / 2 - l w`
(its minimizer when `0 < a`). -/
theorem fixedPointMap_quadStep {a α : ℝ} {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ quadStep a α (l, w)) :
    fixedPointMap (quadStep a α) hc = fun l ↦ l / a := by
  have ha : a ≠ 0 := right_ne_zero_of_mul (mul_pos_of_contractingWith_quadStep (hc 0)).ne'
  funext l
  rw [eq_comm, eq_fixedPointMap_iff, quadStep_apply, mul_div_cancel₀ _ ha, sub_self, mul_zero,
    sub_zero]

/-- The iterates of the quadratic gradient step have derivative `α ∑_{i < t} (1 - α a) ^ i` in the
hyperparameter. -/
theorem hasDerivAt_iterate_quadStep (a α : ℝ) (t : ℕ) (l : ℝ) :
    HasDerivAt (fun x ↦ (fun w ↦ quadStep a α (x, w))^[t] 0)
      (α * ∑ i ∈ Finset.range t, (1 - α * a) ^ i) l := by
  simp only [iterate_quadStep]
  simpa using ((hasDerivAt_id l).const_mul α).mul_const (∑ i ∈ Finset.range t, (1 - α * a) ^ i)

/-- The error of iterative differentiation for the quadratic gradient step is exactly
`|1 - α a| ^ t / |a|`. -/
theorem norm_fderiv_iterate_quadStep_sub_eq {a α : ℝ} {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ quadStep a α (l, w)) (l : ℝ) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ (fun w ↦ quadStep a α (x, w))^[t] 0) l -
        fderiv ℝ (fixedPointMap (quadStep a α) hc) l‖ = |1 - α * a| ^ t / |a| := by
  have hαa := mul_pos_of_contractingWith_quadStep (hc 0)
  have ha : a ≠ 0 := right_ne_zero_of_mul hαa.ne'
  have hw : HasDerivAt (fixedPointMap (quadStep a α) hc) (1 / a) l := by
    rw [fixedPointMap_quadStep]
    simpa using (hasDerivAt_id l).div_const a
  have hi := hasDerivAt_iterate_quadStep a α t l
  rw [← fderiv_sub hi.differentiableAt hw.differentiableAt,
    ← norm_deriv_eq_norm_fderiv, (hi.sub hw).deriv, Real.norm_eq_abs, ← abs_pow,
    ← abs_div, ← abs_neg]
  congr 1
  rw [eq_div_iff ha, neg_mul, sub_mul, one_div_mul_cancel ha]
  linear_combination -(mul_neg_geom_sum (1 - α * a) t)

/-- **The derivative bound of iterative differentiation, quadratic case.** Here `∂_w Φ = 1 - α a`
and `∂_l Φ = α` are constant, so `ν₁ = ν₂ = 0`, `L_Φ = α`, and the bound
`(ν₂ + ν₁ L_Φ / (1 - q)) D t q ^ (t - 1) + L_Φ q ^ t / (1 - q)` is `α q ^ t / (1 - q)`. It holds for
every contraction constant `q` of the slices and every `t`, and is an equality when
`0 ≤ 1 - α a = q`. -/
theorem norm_fderiv_iterate_quadStep_sub_le {a α : ℝ} (hα : 0 < α) {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ quadStep a α (l, w)) (l : ℝ) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ (fun w ↦ quadStep a α (x, w))^[t] 0) l -
        fderiv ℝ (fixedPointMap (quadStep a α) hc) l‖ ≤ α * (q : ℝ) ^ t / (1 - q) := by
  have hαa := mul_pos_of_contractingWith_quadStep (hc 0)
  have ha : 0 < a := pos_of_mul_pos_right hαa hα.le
  have hr : |1 - α * a| ≤ q := abs_one_sub_mul_le_of_lipschitzWith_quadStep (hc 0).2
  have hq : (q : ℝ) < 1 := (hc 0).1
  rw [norm_fderiv_iterate_quadStep_sub_eq, abs_of_pos ha, div_le_div_iff₀ ha (by linarith)]
  have h1 : |1 - α * a| ^ t ≤ (q : ℝ) ^ t := pow_le_pow_left₀ (abs_nonneg _) hr t
  have h2 : 1 - (q : ℝ) ≤ α * a := by linarith [le_abs_self (1 - α * a)]
  calc |1 - α * a| ^ t * (1 - q) ≤ (q : ℝ) ^ t * (α * a) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
    _ = α * q ^ t * a := by ring

/-- The derivative of the outer objective along the iterates of the quadratic gradient step. -/
theorem hasDerivAt_quadObjective_iterate (a α : ℝ) (t : ℕ) (l : ℝ) :
    HasDerivAt (fun x ↦ quadObjective (x, (fun w ↦ quadStep a α (x, w))^[t] 0))
      ((α * l * ∑ i ∈ Finset.range t, (1 - α * a) ^ i - 1 / 2) *
          (α * ∑ i ∈ Finset.range t, (1 - α * a) ^ i) + l) l := by
  have h := hasDerivAt_iterate_quadStep a α t l
  simp only [iterate_quadStep, quadObjective_apply] at h ⊢
  have := (((h.sub_const (1 / 2)).pow 2).div_const 2).add (((hasDerivAt_id' l).pow 2).div_const 2)
  convert this using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The error of the hypergradient computed by iterative differentiation for the quadratic
check, in closed form: with `s = (1 - α a) ^ t`, it is `|s (l (s - 2) / a + 1/2) / a|`. -/
theorem norm_fderiv_quadObjective_iterate_sub_eq {a α : ℝ} {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ quadStep a α (l, w)) (l : ℝ) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ quadObjective (x, (fun w ↦ quadStep a α (x, w))^[t] 0)) l -
        fderiv ℝ (fun x ↦ quadObjective (x, fixedPointMap (quadStep a α) hc x)) l‖ =
      |(1 - α * a) ^ t * (l * ((1 - α * a) ^ t - 2) / a + 1 / 2) / a| := by
  have hαa := mul_pos_of_contractingWith_quadStep (hc 0)
  have ha : a ≠ 0 := right_ne_zero_of_mul hαa.ne'
  have hF : HasDerivAt (fun x ↦ quadObjective (x, fixedPointMap (quadStep a α) hc x))
      ((l / a - 1 / 2) * (1 / a) + l) l := by
    have h : HasDerivAt (fun x : ℝ ↦ x / a) (1 / a) l := by
      simpa using (hasDerivAt_id l).div_const a
    have := (((h.sub_const (1 / 2)).pow 2).div_const 2).add (((hasDerivAt_id' l).pow 2).div_const 2)
    convert this using 1
    · funext x
      simp [fixedPointMap_quadStep]
    · simp
      ring
  have hi := hasDerivAt_quadObjective_iterate a α t l
  rw [← fderiv_sub hi.differentiableAt hF.differentiableAt,
    ← norm_deriv_eq_norm_fderiv, (hi.sub hF).deriv, Real.norm_eq_abs]
  congr 1
  have hS := mul_neg_geom_sum (1 - α * a) t
  set S := ∑ i ∈ Finset.range t, (1 - α * a) ^ i
  set s := (1 - α * a) ^ t
  have hc' : α * S = (1 - s) / a := by
    field_simp
    linear_combination hS
  calc (α * l * S - 1 / 2) * (α * S) + l - ((l / a - 1 / 2) * (1 / a) + l)
      = (l * (α * S) - 1 / 2) * (α * S) - (l / a - 1 / 2) * (1 / a) := by ring
    _ = s * (l * (s - 2) / a + 1 / 2) / a := by
        rw [hc']
        field_simp
        ring

/-- **The hypergradient bound of iterative differentiation, quadratic case.** For
`E (l, w) = (w - 1/2)² / 2 + l² / 2` the constants of the bound are `η₁ = 1`, `η₂ = 0`,
`L_Φ = α`, `D = |l| / a` (the fixed point is `l / a`) and `L_E = 2 D + 1/2` (the bound of
`|∂_w E (l, v)| = |v - 1/2|` for `|v| ≤ 2 D`), with `ν₁ = ν₂ = 0`, so `c₂ = 0`. The error is at
most `(c₁ + c₃) q ^ t` with `c₁ = (η₂ + η₁ L_Φ / (1 - q)) D` and `c₃ = L_E L_Φ / (1 - q)`, for every
contraction constant `q` and every `t`. -/
theorem norm_fderiv_quadObjective_iterate_sub_le {a α : ℝ} (hα : 0 < α) {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ quadStep a α (l, w)) (l : ℝ) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ quadObjective (x, (fun w ↦ quadStep a α (x, w))^[t] 0)) l -
        fderiv ℝ (fun x ↦ quadObjective (x, fixedPointMap (quadStep a α) hc x)) l‖ ≤
      ((0 + 1 * α / (1 - q)) * (|l| / a) + (2 * (|l| / a) + 1 / 2) * α / (1 - q)) *
        (q : ℝ) ^ t := by
  have hαa := mul_pos_of_contractingWith_quadStep (hc 0)
  have ha : 0 < a := pos_of_mul_pos_right hαa hα.le
  have hr : |1 - α * a| ≤ q := abs_one_sub_mul_le_of_lipschitzWith_quadStep (hc 0).2
  have hq : (q : ℝ) < 1 := (hc 0).1
  have h1q : 0 < 1 - (q : ℝ) := by linarith
  rw [norm_fderiv_quadObjective_iterate_sub_eq]
  set s := (1 - α * a) ^ t
  have hs : |s| ≤ (q : ℝ) ^ t := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hr t
  have hqt : (q : ℝ) ^ t ≤ 1 := pow_le_one₀ q.coe_nonneg hq.le
  -- the inner factor is at most `3 |l| / a + 1/2`
  have hin : |l * (s - 2) / a + 1 / 2| ≤ 3 * (|l| / a) + 1 / 2 := by
    calc |l * (s - 2) / a + 1 / 2| ≤ |l * (s - 2) / a| + |1 / 2| := abs_add_le _ _
      _ = |l| / a * |s - 2| + 1 / 2 := by
          rw [abs_div, abs_mul, abs_of_pos ha]
          norm_num
          ring
      _ ≤ |l| / a * 3 + 1 / 2 := by
          gcongr
          calc |s - 2| ≤ |s| + |2| := abs_sub _ _
            _ ≤ 3 := by norm_num; linarith
      _ = 3 * (|l| / a) + 1 / 2 := by ring
  -- `1 / a ≤ α / (1 - q)`, since `1 - q ≤ α a`
  have hinv : 1 / a ≤ α / (1 - q) := by
    rw [div_le_div_iff₀ ha h1q]
    linarith [le_abs_self (1 - α * a)]
  calc |s * (l * (s - 2) / a + 1 / 2) / a| = |s| * |l * (s - 2) / a + 1 / 2| * (1 / a) := by
        rw [abs_div, abs_mul, abs_of_pos ha, div_eq_mul_one_div]
    _ ≤ (q : ℝ) ^ t * (3 * (|l| / a) + 1 / 2) * (α / (1 - q)) := by
        gcongr
    _ = ((0 + 1 * α / (1 - q)) * (|l| / a) + (2 * (|l| / a) + 1 / 2) * α / (1 - q)) *
          (q : ℝ) ^ t := by
        ring

/-- At `a = 2`, `α = 1/4` (so `q = 1/2`), `l = 3` and `t = 5`, the hypergradient error is
`157/4096`, below the bound `(c₁ + c₃) q ^ t = 5/64`. -/
example :
    ‖fderiv ℝ (fun x ↦ quadObjective (x, (fun w ↦ quadStep 2 (1 / 4) (x, w))^[5] 0)) 3 -
        fderiv ℝ (fun x ↦ quadObjective (x, fixedPointMap (quadStep 2 (1 / 4))
          (contractingWith_quadStep (by norm_num)) x)) 3‖ = 157 / 4096 ∧
      (157 / 4096 : ℝ) ≤ ((0 + 1 * (1 / 4) / (1 - 1 / 2)) * (|3| / 2) +
        (2 * (|3| / 2) + 1 / 2) * (1 / 4) / (1 - 1 / 2)) * (1 / 2) ^ 5 := by
  refine ⟨?_, by norm_num⟩
  rw [norm_fderiv_quadObjective_iterate_sub_eq]
  norm_num

/-! ### A family that is not affine in the weights -/

/-- The family `Φ (l, w) = l + w / (2 (1 + w²))`, whose slices are contractions with constant
`1/2`. -/
noncomputable def ratStep (p : ℝ × ℝ) : ℝ :=
  p.1 + p.2 / (2 * (1 + p.2 ^ 2))

@[simp]
theorem ratStep_apply (l w : ℝ) : ratStep (l, w) = l + w / (2 * (1 + w ^ 2)) :=
  (rfl)

/-- The weight derivative `∂_w Φ (l, w) = (1 - w²) / (2 (1 + w²)²)` of `ratStep`, which does not
depend on `l`. -/
noncomputable def ratSlope (w : ℝ) : ℝ :=
  (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2)

@[simp]
theorem ratSlope_apply (w : ℝ) : ratSlope w = (1 - w ^ 2) / (2 * (1 + w ^ 2) ^ 2) :=
  (rfl)

/-- The outer objective `(w - 2)² / 2 + l w` of the second check. -/
noncomputable def ratObjective (p : ℝ × ℝ) : ℝ :=
  (p.2 - 2) ^ 2 / 2 + p.1 * p.2

@[simp]
theorem ratObjective_apply (l w : ℝ) : ratObjective (l, w) = (w - 2) ^ 2 / 2 + l * w :=
  (rfl)

/-- The weight-dependent part `w / (2 (1 + w²))` of `ratStep` has derivative `ratSlope w`. -/
private theorem hasDerivAt_div_two_mul_one_add_sq (w : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v / (2 * (1 + v ^ 2))) (ratSlope w) w := by
  have hd : (2 * (1 + w ^ 2)) ≠ 0 := by positivity
  have := (hasDerivAt_id' w).fun_div ((((hasDerivAt_id' w).fun_pow 2).const_add 1).const_mul 2) hd
  convert this using 1
  rw [ratSlope_apply]
  field_simp
  ring

/-- The slice `ratStep (l, ·)` has derivative `ratSlope w` at `w`. -/
theorem hasDerivAt_ratStep_slice (l w : ℝ) :
    HasDerivAt (fun v ↦ ratStep (l, v)) (ratSlope w) w := by
  simpa using (hasDerivAt_div_two_mul_one_add_sq w).const_add l

/-- `|∂_w Φ| ≤ 1/2`, from `|1 - w²| ≤ 1 + w² ≤ (1 + w²)²`. -/
theorem abs_ratSlope_le (w : ℝ) : |ratSlope w| ≤ 1 / 2 := by
  have h : 0 < 2 * (1 + w ^ 2) ^ 2 := by positivity
  rw [ratSlope_apply, abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  constructor <;> nlinarith [sq_nonneg w, sq_nonneg (w ^ 2)]

/-- The slices of `ratStep` are contractions with constant `1/2`. -/
theorem contractingWith_ratStep (l : ℝ) : ContractingWith (1 / 2) fun w ↦ ratStep (l, w) := by
  refine ⟨by norm_num, lipschitzWith_of_nnNorm_deriv_le
    (fun w ↦ (hasDerivAt_ratStep_slice l w).differentiableAt) fun w ↦ ?_⟩
  rw [(hasDerivAt_ratStep_slice l w).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  simpa using abs_ratSlope_le w

/-- The derivative of `ratSlope` is `w (w² - 3) / (1 + w²)³`. -/
theorem hasDerivAt_ratSlope (w : ℝ) :
    HasDerivAt ratSlope (w * (w ^ 2 - 3) / (1 + w ^ 2) ^ 3) w := by
  have h1 : (1 + w ^ 2) ≠ 0 := by positivity
  have hd : (2 * (1 + w ^ 2) ^ 2) ≠ 0 := by positivity
  have := (((hasDerivAt_id' w).fun_pow 2).const_sub 1).fun_div
    (((((hasDerivAt_id' w).fun_pow 2).const_add 1).fun_pow 2).const_mul 2) hd
  rw [show ratSlope = fun v ↦ (1 - v ^ 2) / (2 * (1 + v ^ 2) ^ 2) from funext ratSlope_apply]
  convert this using 1
  field_simp
  ring

/-- `∂_w Φ` is `1`-Lipschitz in the weights: the constant `ν₁` of the bounds is `1`. -/
theorem lipschitzWith_ratSlope : LipschitzWith 1 ratSlope := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun w ↦ (hasDerivAt_ratSlope w).differentiableAt)
    fun w ↦ ?_
  rw [(hasDerivAt_ratSlope w).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one]
  have h : 0 < (1 + w ^ 2) ^ 3 := by positivity
  rw [abs_div, abs_of_pos h, div_le_one h, abs_le]
  constructor <;> nlinarith [sq_nonneg w, sq_nonneg (w ^ 2), sq_nonneg (w - 1), sq_nonneg (w + 1),
    sq_nonneg (w ^ 2 - 1), mul_self_nonneg (w * (w ^ 2 - 1))]

/-- Since `∂_w Φ` vanishes at the fixed point `1` and is `1`-Lipschitz,
`|∂_w Φ (l, w)| ≤ |w - 1|`. -/
private theorem abs_ratSlope_le_abs_sub_one (w : ℝ) : |ratSlope w| ≤ |w - 1| := by
  have h := lipschitzWith_ratSlope.dist_le_mul w 1
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  simpa using h

/-- At `l = 3/4` the fixed point of `ratStep (l, ·)` is `1`. -/
theorem fixedPointMap_ratStep_three_fourths {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ ratStep (l, w)) :
    fixedPointMap ratStep hc (3 / 4) = 1 := by
  rw [eq_comm, eq_fixedPointMap_iff]
  norm_num

/-- At `l = 3/4` the fixed point has derivative `1`: there `∂_w Φ = 0` and `∂_l Φ = 1`. -/
theorem hasDerivAt_fixedPointMap_ratStep_three_fourths {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ ratStep (l, w)) :
    HasDerivAt (fixedPointMap ratStep hc) 1 (3 / 4) := by
  have hΦ : DifferentiableAt ℝ ratStep (3 / 4, fixedPointMap ratStep hc (3 / 4)) := by
    unfold ratStep
    fun_prop (disch := positivity)
  have hw := (differentiableAt_fixedPointMap hc hΦ).hasDerivAt
  have h := (hasDerivAt_id' (3 / 4 : ℝ)).fun_add
    ((hasDerivAt_div_two_mul_one_add_sq (fixedPointMap ratStep hc (3 / 4))).comp (3 / 4 : ℝ) hw)
  have hfun : (fun x ↦ x + ((fun v : ℝ ↦ v / (2 * (1 + v ^ 2))) ∘ fixedPointMap ratStep hc) x) =
      fixedPointMap ratStep hc := by
    funext x
    rw [Function.comp_apply, ← ratStep_apply]
    exact apply_fixedPointMap ratStep hc x
  rw [hfun, fixedPointMap_ratStep_three_fourths] at h
  convert h using 1
  norm_num

/-- The iterates of `ratStep (l, ·)` from `0`, as functions of `l`, satisfy the recursion
`w_{t+1}′ = 1 + ∂_w Φ (l, w_t) w_t′` of iterative differentiation. -/
theorem hasDerivAt_iterate_ratStep_succ {t : ℕ} {l d : ℝ}
    (h : HasDerivAt (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) d l) :
    HasDerivAt (fun x ↦ (fun w ↦ ratStep (x, w))^[t + 1] 0)
      (1 + ratSlope ((fun w ↦ ratStep (l, w))^[t] 0) * d) l := by
  have key : (fun x ↦ (fun w ↦ ratStep (x, w))^[t + 1] 0) =
      fun x ↦ x + (fun v : ℝ ↦ v / (2 * (1 + v ^ 2))) ((fun w ↦ ratStep (x, w))^[t] 0) := by
    funext x
    rw [Function.iterate_succ_apply', ratStep_apply]
  rw [key]
  exact (hasDerivAt_id' l).fun_add ((hasDerivAt_div_two_mul_one_add_sq _).comp l h)

/-- Every iterate of `ratStep (l, ·)` from `0` is differentiable in `l`. -/
theorem differentiableAt_iterate_ratStep (t : ℕ) (l : ℝ) :
    DifferentiableAt ℝ (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) l := by
  induction t with
  | zero => simp
  | succ t ih => exact (hasDerivAt_iterate_ratStep_succ ih.hasDerivAt).differentiableAt

/-- The iterates at `l = 3/4` approach the fixed point `1` geometrically. -/
theorem abs_iterate_ratStep_three_fourths_sub_one_le (t : ℕ) :
    |(fun w ↦ ratStep (3 / 4, w))^[t] 0 - 1| ≤ (1 / 2) ^ t := by
  have h := ((contractingWith_ratStep (3 / 4)).2.iterate t).dist_le_mul 0 1
  rw [Function.iterate_fixed (f := fun w ↦ ratStep (3 / 4, w)) (x := 1) (by norm_num) t,
    Real.dist_eq, Real.dist_eq] at h
  simpa using h

/-- The derivatives `d_t` of the iterates at `l = 3/4` satisfy `|d_t| ≤ 2` and
`|d_t - 1| ≤ 4 (1/2) ^ t`. -/
private theorem abs_deriv_iterate_ratStep_three_fourths_le (t : ℕ) :
    |deriv (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) (3 / 4)| ≤ 2 ∧
      |deriv (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) (3 / 4) - 1| ≤ 4 * (1 / 2) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [(hasDerivAt_iterate_ratStep_succ
      (differentiableAt_iterate_ratStep t (3 / 4)).hasDerivAt).deriv]
    set d := deriv (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) (3 / 4)
    set m := ratSlope ((fun w ↦ ratStep (3 / 4, w))^[t] 0)
    have hm : |m| ≤ 1 / 2 := abs_ratSlope_le _
    have hm' : |m| ≤ (1 / 2) ^ t :=
      (abs_ratSlope_le_abs_sub_one _).trans (abs_iterate_ratStep_three_fourths_sub_one_le t)
    constructor
    · calc |1 + m * d| ≤ |1| + |m| * |d| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 1 + 1 / 2 * 2 := by
            rw [abs_one]
            gcongr
            exact ih.1
        _ = 2 := by norm_num
    · calc |1 + m * d - 1| = |m| * |d| := by rw [add_sub_cancel_left, abs_mul]
        _ ≤ (1 / 2) ^ t * 2 := by gcongr; exact ih.1
        _ = 4 * (1 / 2) ^ (t + 1) := by ring

/-- **The derivative bound of iterative differentiation, non-affine case.** For `ratStep` at
`l = 3/4` the constants are `q = 1/2` (`contractingWith_ratStep`), `ν₁ = 1`
(`lipschitzWith_ratSlope`), `ν₂ = 0` and `L_Φ = 1` (`∂_l Φ = 1`), and `D = 1` (the fixed point
is `1`). The error of the derivative of the `t`-th iterate is at most
`(ν₂ + ν₁ L_Φ / (1 - q)) D t q ^ (t - 1) + L_Φ q ^ t / (1 - q)` for every `t`. -/
theorem norm_fderiv_iterate_ratStep_three_fourths_sub_le {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ ratStep (l, w)) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) (3 / 4) -
        fderiv ℝ (fixedPointMap ratStep hc) (3 / 4)‖ ≤
      (0 + 1 * 1 / (1 - 1 / 2)) * 1 * t * (1 / 2) ^ (t - 1) + 1 * (1 / 2) ^ t / (1 - 1 / 2) := by
  have hi := (differentiableAt_iterate_ratStep t (3 / 4)).hasDerivAt
  have hw := hasDerivAt_fixedPointMap_ratStep_three_fourths hc
  rw [← fderiv_sub hi.differentiableAt hw.differentiableAt,
    ← norm_deriv_eq_norm_fderiv, (hi.sub hw).deriv, Real.norm_eq_abs]
  rcases t with _ | t
  · norm_num
  · refine (abs_deriv_iterate_ratStep_three_fourths_le (t + 1)).2.trans ?_
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    have : (0 : ℝ) ≤ (1 / 2) ^ t * t := by positivity
    norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]

/-- The hypergradient of `ratObjective` along the fixed point at `l = 3/4` is `3/4`. -/
theorem hasDerivAt_ratObjective_fixedPointMap_three_fourths {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ ratStep (l, w)) :
    HasDerivAt (fun x ↦ ratObjective (x, fixedPointMap ratStep hc x)) (3 / 4) (3 / 4) := by
  have hw := hasDerivAt_fixedPointMap_ratStep_three_fourths hc
  have := (((hw.sub_const 2).pow 2).div_const 2).add ((hasDerivAt_id' (3 / 4 : ℝ)).mul hw)
  simp only [ratObjective_apply]
  convert this using 1
  rw [fixedPointMap_ratStep_three_fourths]
  norm_num

/-- **The hypergradient bound of iterative differentiation, non-affine case.** For
`E (l, w) = (w - 2)² / 2 + l w` the constants are `η₁ = η₂ = 1` (`∂_w E = w - 2 + l` and
`∂_l E = w`) and `L_E = 13/4` (the bound of `|v - 5/4|` for `|v| ≤ 2`), so with the constants of
`norm_fderiv_iterate_ratStep_three_fourths_sub_le`, `c₁ = 3`, `c₂ = 13/2` and `c₃ = 13/2`. The
error of the hypergradient computed from the `t`-th iterate is at most
`(c₁ + c₃) q ^ t + c₂ t q ^ (t - 1)` for every `t`. -/
theorem norm_fderiv_ratObjective_iterate_three_fourths_sub_le {q : ℝ≥0}
    (hc : ∀ l, ContractingWith q fun w ↦ ratStep (l, w)) (t : ℕ) :
    ‖fderiv ℝ (fun x ↦ ratObjective (x, (fun w ↦ ratStep (x, w))^[t] 0)) (3 / 4) -
        fderiv ℝ (fun x ↦ ratObjective (x, fixedPointMap ratStep hc x)) (3 / 4)‖ ≤
      ((1 + 1 * 1 / (1 - 1 / 2)) * 1 + 13 / 4 * 1 / (1 - 1 / 2)) * (1 / 2) ^ t +
        (0 + 1 * 1 / (1 - 1 / 2)) * (13 / 4) * 1 * t * (1 / 2) ^ (t - 1) := by
  have hd := (differentiableAt_iterate_ratStep t (3 / 4)).hasDerivAt
  set d := deriv (fun x ↦ (fun w ↦ ratStep (x, w))^[t] 0) (3 / 4)
  set u := (fun w ↦ ratStep (3 / 4, w))^[t] 0
  have hF : HasDerivAt (fun x ↦ ratObjective (x, (fun w ↦ ratStep (x, w))^[t] 0))
      ((u - 2) * d + (u + 3 / 4 * d)) (3 / 4) := by
    have := (((hd.sub_const 2).pow 2).div_const 2).add ((hasDerivAt_id' (3 / 4 : ℝ)).mul hd)
    simp only [ratObjective_apply]
    convert this using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, u]
    ring
  have hG := hasDerivAt_ratObjective_fixedPointMap_three_fourths hc
  rw [← fderiv_sub hF.differentiableAt hG.differentiableAt,
    ← norm_deriv_eq_norm_fderiv, (hF.sub hG).deriv, Real.norm_eq_abs]
  have hu : |u - 1| ≤ (1 / 2) ^ t := abs_iterate_ratStep_three_fourths_sub_one_le t
  obtain ⟨hd2, hd1⟩ := abs_deriv_iterate_ratStep_three_fourths_le t
  have he : |d - 1| ≤ 3 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  have hc₂ : (0 : ℝ) ≤ (0 + 1 * 1 / (1 - 1 / 2)) * (13 / 4) * 1 * t * (1 / 2) ^ (t - 1) := by
    positivity
  -- the error is `2 (u - 1) + (u - 1) (d - 1) - (d - 1) / 4`
  calc |(u - 2) * d + (u + 3 / 4 * d) - 3 / 4|
      = |2 * (u - 1) + (u - 1) * (d - 1) - (d - 1) / 4| := by ring_nf
    _ ≤ 2 * |u - 1| + |u - 1| * |d - 1| + |d - 1| / 4 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * (1 / 2) ^ t + (1 / 2) ^ t * 3 + 4 * (1 / 2) ^ t / 4 := by gcongr
    _ ≤ ((1 + 1 * 1 / (1 - 1 / 2)) * 1 + 13 / 4 * 1 / (1 - 1 / 2)) * (1 / 2) ^ t +
        (0 + 1 * 1 / (1 - 1 / 2)) * (13 / 4) * 1 * t * (1 / 2) ^ (t - 1) := by
        have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
        linarith

/-- At `t = 2` the error of the derivative of the iterate is `56/625`. -/
example :
    ‖fderiv ℝ (fun x ↦ (fun w ↦ ratStep (x, w))^[2] 0) (3 / 4) -
        fderiv ℝ (fixedPointMap ratStep contractingWith_ratStep) (3 / 4)‖ = 56 / 625 := by
  have h0 : HasDerivAt (fun x ↦ (fun w ↦ ratStep (x, w))^[0] 0) 0 (3 / 4) := by
    simpa using hasDerivAt_const (3 / 4 : ℝ) (0 : ℝ)
  have hi := hasDerivAt_iterate_ratStep_succ (hasDerivAt_iterate_ratStep_succ h0)
  have hw := hasDerivAt_fixedPointMap_ratStep_three_fourths contractingWith_ratStep
  rw [← fderiv_sub hi.differentiableAt hw.differentiableAt,
    ← norm_deriv_eq_norm_fderiv, (hi.sub hw).deriv, Real.norm_eq_abs]
  norm_num

/-! ### Without a contraction the unrolled derivatives diverge -/

/-- The gradient step `w ↦ w - (w³ - l) / 2` of `w⁴ / 4 - l w` with step size `1/2`. -/
noncomputable def cubicStep (p : ℝ × ℝ) : ℝ :=
  p.2 - (p.2 ^ 3 - p.1) / 2

@[simp]
theorem cubicStep_apply (l w : ℝ) : cubicStep (l, w) = w - (w ^ 3 - l) / 2 :=
  (rfl)

/-- No slice of `cubicStep` is a contraction: its derivative at `0` is `1`. -/
theorem not_contractingWith_cubicStep (l : ℝ) (q : ℝ≥0) :
    ¬ContractingWith q fun w ↦ cubicStep (l, w) := by
  intro hc
  have hd : HasDerivAt (fun w ↦ cubicStep (l, w)) 1 0 := by
    simp only [cubicStep_apply]
    convert (hasDerivAt_id' (0 : ℝ)).fun_sub
      ((((hasDerivAt_id' (0 : ℝ)).fun_pow 3).sub_const l).div_const 2) using 1
    norm_num
  have h := norm_deriv_le_of_lipschitz (x₀ := (0 : ℝ)) hc.2
  rw [hd.deriv, norm_one] at h
  exact absurd hc.1 (not_lt.2 h)

/-- The fixed points of `cubicStep (l, ·)`, the minimizers of `w⁴ / 4 - l w`, are the cube roots
of `l`. -/
theorem cubicStep_eq_self_iff {l w : ℝ} : cubicStep (l, w) = w ↔ w = cubeRoot l := by
  rw [cubicStep_apply, eq_comm (a := w) (b := cubeRoot l), cubeRoot_eq_iff]
  constructor <;> intro h <;> linarith

/-- Every map of fixed points of `cubicStep` is the cube root. -/
theorem eq_cubeRoot_of_forall_cubicStep_eq_self {w : ℝ → ℝ}
    (hw : ∀ l, cubicStep (l, w l) = w l) : w = cubeRoot :=
  funext fun l ↦ cubicStep_eq_self_iff.1 (hw l)

/-- A map of fixed points of `cubicStep` is not differentiable at `0`. -/
theorem not_differentiableAt_zero_of_forall_cubicStep_eq_self {w : ℝ → ℝ}
    (hw : ∀ l, cubicStep (l, w l) = w l) : ¬DifferentiableAt ℝ w 0 := by
  rw [eq_cubeRoot_of_forall_cubicStep_eq_self hw]
  exact not_differentiableAt_cubeRoot_zero

/-- The Fréchet derivative at `0` of a map of fixed points of `cubicStep` is the junk value `0`,
since the map is not differentiable there
(`not_differentiableAt_zero_of_forall_cubicStep_eq_self`). -/
theorem fderiv_zero_of_forall_cubicStep_eq_self {w : ℝ → ℝ}
    (hw : ∀ l, cubicStep (l, w l) = w l) : fderiv ℝ w 0 = 0 :=
  fderiv_zero_of_not_differentiableAt (not_differentiableAt_zero_of_forall_cubicStep_eq_self hw)

/-- At `l = 0` the iterates of `cubicStep (l, ·)` from `0` stay at `0`. -/
theorem iterate_cubicStep_zero (t : ℕ) : (fun w ↦ cubicStep (0, w))^[t] 0 = 0 :=
  Function.iterate_fixed (by norm_num) t

/-- At `l = 0` the `t`-th iterate of `cubicStep (l, ·)` from `0` has derivative `t / 2`. -/
theorem hasDerivAt_iterate_cubicStep_zero (t : ℕ) :
    HasDerivAt (fun x ↦ (fun w ↦ cubicStep (x, w))^[t] 0) (t / 2) 0 := by
  induction t with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ t ih =>
    have key : (fun x ↦ (fun w ↦ cubicStep (x, w))^[t + 1] 0) = fun x ↦
        (fun w ↦ cubicStep (x, w))^[t] 0 - ((fun w ↦ cubicStep (x, w))^[t] 0 ^ 3 - x) / 2 := by
      funext x
      rw [Function.iterate_succ_apply', cubicStep_apply]
    rw [key]
    convert ih.fun_sub (((ih.fun_pow 3).fun_sub (hasDerivAt_id' (0 : ℝ))).div_const 2) using 1
    rw [iterate_cubicStep_zero]
    push_cast
    ring

/-- **The contraction cannot be dropped.** For `cubicStep`, the derivatives at `l = 0` of the
iterates from `0` are `t / 2`, which tend to infinity. By contrast every map of fixed points is the
cube root (`eq_cubeRoot_of_forall_cubicStep_eq_self`), whose Fréchet derivative at `0` is the junk
value `0` (`fderiv_zero_of_forall_cubicStep_eq_self`). -/
theorem tendsto_deriv_iterate_cubicStep_zero :
    Tendsto (fun t : ℕ ↦ deriv (fun x ↦ (fun w ↦ cubicStep (x, w))^[t] 0) 0) atTop atTop := by
  simp_rw [fun t ↦ (hasDerivAt_iterate_cubicStep_zero t).deriv]
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)

/-! ### Non-unique inner minimizers -/

/-- The gradient step `w ↦ w - α (w₁ + w₂ - l) (1, 1)` of `(w₁ + w₂ - l)² / 2` on `ℝ × ℝ`. -/
def sumStep (α : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.2.1 - α * (p.2.1 + p.2.2 - p.1), p.2.2 - α * (p.2.1 + p.2.2 - p.1))

@[simp]
theorem sumStep_apply (α l : ℝ) (w : ℝ × ℝ) :
    sumStep α (l, w) = (w.1 - α * (w.1 + w.2 - l), w.2 - α * (w.1 + w.2 - l)) :=
  (rfl)

/-- The inner objective `(w₁ + w₂ - l)² / 2`, whose minimizers form the line `w₁ + w₂ = l`. -/
noncomputable def sumObjective (p : ℝ × (ℝ × ℝ)) : ℝ :=
  (p.2.1 + p.2.2 - p.1) ^ 2 / 2

@[simp]
theorem sumObjective_apply (l : ℝ) (w : ℝ × ℝ) :
    sumObjective (l, w) = (w.1 + w.2 - l) ^ 2 / 2 :=
  (rfl)

/-- `w` minimizes `sumObjective (l, ·)` exactly when `w₁ + w₂ = l`: the minimizer is not unique. -/
theorem isMinOn_sumObjective_iff {l : ℝ} {w : ℝ × ℝ} :
    IsMinOn (fun v ↦ sumObjective (l, v)) Set.univ w ↔ w.1 + w.2 = l := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have h0 : (w.1 + w.2 - l) ^ 2 / 2 ≤ 0 := by simpa using h (l, 0)
    have h1 : (w.1 + w.2 - l) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h1]
  · simp only [sumObjective_apply, h, sub_self]
    rw [zero_pow two_ne_zero, zero_div]
    positivity

/-- Among the minimizers of `sumObjective (l, ·)`, `(l / 2, l / 2)` is the one of least Euclidean
norm. -/
theorem sq_add_sq_le_of_isMinOn_sumObjective {l : ℝ} {w : ℝ × ℝ}
    (h : IsMinOn (fun v ↦ sumObjective (l, v)) Set.univ w) :
    (l / 2) ^ 2 + (l / 2) ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  rw [← isMinOn_sumObjective_iff.1 h]
  nlinarith [sq_nonneg (w.1 - w.2)]

/-- The slices of `sumStep α` are not contractions: they move `(1, -1)` and `0` by the same
vector. -/
theorem not_contractingWith_sumStep (α l : ℝ) (q : ℝ≥0) :
    ¬ContractingWith q fun w ↦ sumStep α (l, w) := by
  intro hc
  have h := hc.2.dist_le_mul (1, -1) 0
  have hd : dist (sumStep α (l, (1, -1))) (sumStep α (l, 0)) = 1 := by
    simp [Prod.dist_eq]
  rw [hd, Prod.dist_eq] at h
  norm_num [Real.dist_eq] at h
  exact absurd hc.1 (not_lt.2 h)

/-- The iterates of `sumStep α (l, ·)` from `0` stay on the diagonal:
`w_t = ((1 - (1 - 2 α) ^ t) l / 2, (1 - (1 - 2 α) ^ t) l / 2)`. -/
theorem iterate_sumStep (α l : ℝ) (t : ℕ) :
    (fun w ↦ sumStep α (l, w))^[t] 0 =
      ((1 - (1 - 2 * α) ^ t) * l / 2, (1 - (1 - 2 * α) ^ t) * l / 2) := by
  induction t with
  | zero => ext <;> simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, sumStep_apply, pow_succ]
    ext <;> ring

/-- The `t`-th iterate of `sumStep α (l, ·)` from `0` has derivative
`((1 - (1 - 2 α) ^ t) / 2, (1 - (1 - 2 α) ^ t) / 2)` in `l`. -/
theorem hasDerivAt_iterate_sumStep (α : ℝ) (t : ℕ) (l : ℝ) :
    HasDerivAt (fun x ↦ (fun w ↦ sumStep α (x, w))^[t] 0)
      ((1 - (1 - 2 * α) ^ t) / 2, (1 - (1 - 2 * α) ^ t) / 2) l := by
  simp only [iterate_sumStep]
  have h : HasDerivAt (fun x : ℝ ↦ (1 - (1 - 2 * α) ^ t) * x / 2)
      ((1 - (1 - 2 * α) ^ t) / 2) l := by
    simpa using ((hasDerivAt_id' l).const_mul (1 - (1 - 2 * α) ^ t)).div_const 2
  exact h.prodMk h

/-- **Non-unique inner minimizers.** For `0 < α < 1` the iterates of the gradient step of
`(w₁ + w₂ - l)² / 2` from `0` converge to `(l / 2, l / 2)`, the minimizer of least norm
(`isMinOn_sumObjective_iff`, `sq_add_sq_le_of_isMinOn_sumObjective`), and their derivatives
converge to `(1/2, 1/2)`. This limit is not the derivative of an implicit function: the
minimizers form a line, and no slice of the step is a contraction
(`not_contractingWith_sumStep`). -/
theorem tendsto_iterate_sumStep {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (l : ℝ) :
    Tendsto (fun t ↦ (fun w ↦ sumStep α (l, w))^[t] 0) atTop (𝓝 (l / 2, l / 2)) ∧
      Tendsto (fun t ↦ deriv (fun x ↦ (fun w ↦ sumStep α (x, w))^[t] 0) l) atTop
        (𝓝 (1 / 2, 1 / 2)) := by
  have hr : Tendsto (fun t : ℕ ↦ (1 - 2 * α) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_lt]; constructor <;> linarith)
  have hv : Tendsto (fun t : ℕ ↦ (1 - (1 - 2 * α) ^ t) * l / 2) atTop (𝓝 (l / 2)) := by
    simpa using ((hr.const_sub 1).mul_const l).div_const 2
  have hd : Tendsto (fun t : ℕ ↦ (1 - (1 - 2 * α) ^ t) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using (hr.const_sub 1).div_const 2
  refine ⟨?_, ?_⟩
  · simp only [iterate_sumStep]
    exact hv.prodMk_nhds hv
  · simp only [fun t ↦ (hasDerivAt_iterate_sumStep α t l).deriv]
    exact hd.prodMk_nhds hd

end TauCeti.Examples.IterativeDifferentiation
