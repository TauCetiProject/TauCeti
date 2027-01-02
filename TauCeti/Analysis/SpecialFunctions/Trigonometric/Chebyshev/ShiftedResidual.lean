/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Real.Sqrt
import TauCeti.RingTheory.Polynomial.Chebyshev.Growth

/-!
# The Chebyshev residual polynomial of an interval and its min-max property

For real `α < β` and `k : ℕ`, `TauCeti.chebyshevResidual α β k` is the polynomial
`t ↦ T_k((β + α - 2t)/(β - α)) / T_k(μ)` with `μ = (β + α)/(β - α)`, where `T_k` is the
Chebyshev polynomial of the first kind. For `0 ≤ α < β` the affine map
`t ↦ (β + α - 2t)/(β - α)` sends `[α, β]` into `[-1, 1]` and `0` to `μ ≥ 1`.

## Main definitions

* `TauCeti.chebyshevResidual`: the Chebyshev residual polynomial of degree at most `k` for
  `[α, β]`.

## Main statements

* `TauCeti.chebyshevResidual_spec`: for `0 ≤ α < β`, the residual polynomial has degree at most
  `k`, value `1` at `0`, and absolute value at most `1/T_k(μ)` on `[α, β]`.
* `TauCeti.exists_polynomial_abs_eval_le_inv_chebyshev`: the corresponding bound on
  `[c, a]` for a polynomial normalized at any point `lam ≤ c`.
* `TauCeti.eval_zero_le_eval_T_of_abs_le_one`: for `0 ≤ α < β`, a real polynomial of degree at
  most `k` with absolute value at most `1` on `[α, β]` has value at most `T_k(μ)` at `0`.
* `TauCeti.exists_inv_eval_T_le_abs_eval`: the min-max property. For `0 ≤ α < β`, every real
  polynomial `p` of degree at most `k` with `p(0) = 1` has `1/T_k(μ) ≤ |p(t)|` at some
  `t ∈ [α, β]`.
* `TauCeti.inv_eval_T_le_two_mul_pow`: the closed-form bound
  `1/T_k(μ) ≤ 2 ((√κ - 1)/(√κ + 1))^k` for `0 < α < β` and `κ = β/α`.
* `TauCeti.pow_le_inv_eval_T`: the matching lower bound `((√κ - 1)/(√κ + 1))^k ≤ 1/T_k(μ)`.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 6.25, p. 209; the derivation of (6.128), pp. 214-215; §12.3.2, p. 397.
-/

public section

noncomputable section

open Polynomial Real

namespace TauCeti

/-- The Chebyshev residual polynomial of degree at most `k` for the interval `[α, β]`:
`T_k((β + α - 2t)/(β - α)) / T_k((β + α)/(β - α))`. For `α = β` the convention `x / 0 = 0`
gives the constant polynomial `T_k(0)⁻¹ T_k(0)`: `1` for even `k` and `0` for odd `k`. -/
def chebyshevResidual (α β : ℝ) (k : ℕ) : ℝ[X] :=
  C ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
    (Chebyshev.T ℝ k).comp (C ((β + α) / (β - α)) - C (2 / (β - α)) * X)

/-- The defining formula of `TauCeti.chebyshevResidual`. -/
theorem chebyshevResidual_def (α β : ℝ) (k : ℕ) :
    chebyshevResidual α β k = C ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
      (Chebyshev.T ℝ k).comp (C ((β + α) / (β - α)) - C (2 / (β - α)) * X) :=
  (rfl)

/-- The initial residual polynomial is constant, even for a degenerate interval. -/
@[simp]
theorem chebyshevResidual_zero (α β : ℝ) : chebyshevResidual α β 0 = 1 := by
  simp [chebyshevResidual_def]

/-- When the endpoints sum to zero, normalization at degree one gives the zero polynomial. -/
@[simp]
theorem chebyshevResidual_one_of_add_eq_zero {α β : ℝ} (hs : α + β = 0) :
    chebyshevResidual α β 1 = 0 := by
  simp [chebyshevResidual_def, add_comm β α, hs]

/-- The value of the Chebyshev residual polynomial at `t`. -/
@[simp]
theorem eval_chebyshevResidual (α β : ℝ) (k : ℕ) (t : ℝ) :
    (chebyshevResidual α β k).eval t = ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
      (Chebyshev.T ℝ k).eval ((β + α) / (β - α) - 2 / (β - α) * t) := by
  simp [chebyshevResidual_def, eval_comp]

/-- For distinct endpoints with nonzero sum, the first residual is the Richardson polynomial. -/
@[simp]
theorem chebyshevResidual_one {α β : ℝ} (hαβ : α ≠ β) (hs : α + β ≠ 0) :
    chebyshevResidual α β 1 = 1 - C (2 / (α + β)) * X := by
  have hd : β - α ≠ 0 := sub_ne_zero.mpr hαβ.symm
  rw [add_comm α β] at hs ⊢
  apply Polynomial.funext
  intro t
  simp only [eval_chebyshevResidual, Nat.cast_one, Chebyshev.T_one, eval_X, eval_sub,
    eval_one, eval_mul, eval_C]
  field_simp

/-- The Chebyshev residual polynomial `chebyshevResidual α β k` has degree at most `k`. -/
theorem natDegree_chebyshevResidual_le (α β : ℝ) (k : ℕ) :
    (chebyshevResidual α β k).natDegree ≤ k := by
  rw [chebyshevResidual_def]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_C_sub_C_mul_X_le _ _ _).trans ?_)
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]

/-- For `0 ≤ α < β`, the Chebyshev polynomial `T_k` is at least `1` at `(β + α)/(β - α)`. -/
theorem one_le_eval_T_add_div_sub {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    1 ≤ (Chebyshev.T ℝ k).eval ((β + α) / (β - α)) :=
  Chebyshev.one_le_eval_T_real _ ((one_le_div (sub_pos.2 hαβ)).2 (by linarith))

/-- The affine map `t ↦ (β + α - 2t)/(β - α)` sends `[α, β]` into `[-1, 1]`. For `α = β` the
map is `0`, by the convention `x / 0 = 0`. -/
theorem abs_add_div_sub_sub_div_mul_le_one {α β t : ℝ} (ht : t ∈ Set.Icc α β) :
    |(β + α) / (β - α) - 2 / (β - α) * t| ≤ 1 := by
  rcases (ht.1.trans ht.2).lt_or_eq with hαβ | rfl
  · have h : 0 < β - α := sub_pos.2 hαβ
    rw [div_mul_eq_mul_div, div_sub_div_same, abs_div, abs_of_pos h, div_le_one h, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · simp

/-- For `0 ≤ α < β`, the Chebyshev residual polynomial has value `1` at `0`. -/
@[simp high]
theorem eval_zero_chebyshevResidual {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    (chebyshevResidual α β k).eval 0 = 1 := by
  rw [eval_chebyshevResidual, mul_zero, sub_zero,
    inv_mul_cancel₀ (one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ k)).ne']

/-- For `0 ≤ α < β`, the Chebyshev residual polynomial has absolute value at most
`1/T_k((β + α)/(β - α))` on `[α, β]`. -/
theorem abs_eval_chebyshevResidual_le {α β t : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ)
    (ht : t ∈ Set.Icc α β) :
    |(chebyshevResidual α β k).eval t| ≤ ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
  have hT := one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ k)
  rw [eval_chebyshevResidual, abs_mul, abs_inv, abs_of_pos hT]
  exact mul_le_of_le_one_right (inv_nonneg.2 hT.le)
    (Chebyshev.abs_eval_T_real_le_one _ (abs_add_div_sub_sub_div_mul_le_one ht))

/-- For `0 ≤ α < β` the Chebyshev residual polynomial has degree at most `k`, value `1` at
`0`, and absolute value at most `1 / T_k((β + α)/(β - α))` on `[α, β]`. -/
theorem chebyshevResidual_spec {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    (chebyshevResidual α β k).natDegree ≤ k ∧ (chebyshevResidual α β k).eval 0 = 1 ∧
      ∀ t ∈ Set.Icc α β, |(chebyshevResidual α β k).eval t| ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ :=
  ⟨natDegree_chebyshevResidual_le α β k, eval_zero_chebyshevResidual hα hαβ k,
    fun _ ht => abs_eval_chebyshevResidual_le hα hαβ k ht⟩

/-- A shifted Chebyshev polynomial of degree at most `k`, normalized to one at
`lam ≤ c`, has absolute value at most `1 / T_k(1 + 2 * (c - lam) / (a - c))` on
`[c, a]`. The constant polynomial one suffices if the interval is a singleton or empty. -/
theorem exists_polynomial_abs_eval_le_inv_chebyshev {lam c a : ℝ} (hc : lam ≤ c) (k : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval lam = 1 ∧
      ∀ t ∈ Set.Icc c a, |p.eval t| ≤
        ((Chebyshev.T ℝ k).eval (1 + 2 * (c - lam) / (a - c)))⁻¹ := by
  rcases lt_or_ge c a with h | h
  · obtain ⟨hd, he, hb⟩ := chebyshevResidual_spec (sub_nonneg.mpr hc)
      (sub_lt_sub_right h lam) k
    refine ⟨(chebyshevResidual (c - lam) (a - lam) k).comp (X - C lam), ?_, ?_, ?_⟩
    · simpa only [natDegree_comp, natDegree_X_sub_C, mul_one] using hd
    · simpa only [eval_comp, eval_sub, eval_X, eval_C, sub_self] using he
    · intro t ht
      have hx : (a - lam + (c - lam)) / (a - lam - (c - lam)) =
          1 + 2 * (c - lam) / (a - c) := by
        rw [sub_sub_sub_cancel_right]
        field_simp [(sub_pos.mpr h).ne']
        ring
      rw [eval_comp, eval_sub, eval_X, eval_C, ← hx]
      exact hb (t - lam) ⟨sub_le_sub ht.1 le_rfl, sub_le_sub ht.2 le_rfl⟩
  · refine ⟨1, by simp, by simp, fun t ht ↦ ?_⟩
    have : a = c := h.antisymm (ht.1.trans ht.2)
    simp [this, Chebyshev.T_eval_one]

/-- For `0 ≤ α < β`, a real polynomial of degree at most `k` with absolute value at most `1` on
`[α, β]` has value at most `T_k((β + α)/(β - α))` at `0`. -/
theorem eval_zero_le_eval_T_of_abs_le_one {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) {k : ℕ}
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hp1 : ∀ t ∈ Set.Icc α β, |p.eval t| ≤ 1) :
    p.eval 0 ≤ (Chebyshev.T ℝ k).eval ((β + α) / (β - α)) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  -- `q` is `p` after the affine change of variable that sends `[-1, 1]` onto `[α, β]`.
  set q : ℝ[X] := p.comp (C ((β + α) / 2) - C ((β - α) / 2) * X) with hq
  have hqeval (s : ℝ) : q.eval s = p.eval ((β + α) / 2 - (β - α) / 2 * s) := by
    simp [hq, eval_comp]
  have hdeg : q.degree ≤ k :=
    degree_le_of_natDegree_le ((natDegree_comp_C_sub_C_mul_X_le _ _ _).trans hp)
  have hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ 1 := fun s hs => by
    rw [hqeval]
    refine hp1 _ ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hβα.le (sub_nonneg.2 hs.2)]
    · nlinarith [mul_nonneg hβα.le (neg_le_iff_add_nonneg.1 hs.1)]
  have h0 : (β + α) / 2 - (β - α) / 2 * ((β + α) / (β - α)) = 0 := by
    field_simp
    ring
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
    ((one_le_div hβα).2 (by linarith : β - α ≤ β + α)) hdeg hbound
  simpa only [Function.iterate_zero, id_eq, hqeval, h0] using h

/-- The min-max property: for `0 ≤ α < β`, every real polynomial of degree at most `k` with
value `1` at `0` has absolute value at least `1 / T_k((β + α)/(β - α))` somewhere on `[α, β]`. -/
theorem exists_inv_eval_T_le_abs_eval {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    ∃ t ∈ Set.Icc α β, ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ ≤ |p.eval t| := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hαβ.le)
    (p.continuous.abs.continuousOn)
  have hmax' : ∀ s ∈ Set.Icc α β, |p.eval s| ≤ |p.eval t| := isMaxOn_iff.1 hmax
  refine ⟨t, ht, ?_⟩
  -- The maximum `c = |p t|` is positive: otherwise `p` vanishes on `[α, β]`, so `p = 0`.
  have hc : 0 < |p.eval t| := by
    refine (abs_nonneg _).lt_of_ne fun h => ?_
    have hzero : p = 0 := p.eq_zero_of_infinite_isRoot ((Set.Icc_infinite hαβ).mono
      fun s hs => IsRoot.def.2 (abs_eq_zero.1 (le_antisymm ((hmax' s hs).trans_eq h.symm)
        (abs_nonneg _))))
    rw [hzero, eval_zero] at hp0
    exact zero_ne_one hp0
  have h := eval_zero_le_eval_T_of_abs_le_one hα hαβ
    ((natDegree_C_mul_le (|p.eval t|)⁻¹ p).trans hp) fun s hs => by
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ hc, mul_one]
      exact hmax' s hs
  rw [eval_mul, eval_C, hp0, mul_one] at h
  exact inv_le_of_inv_le₀ hc h

/-- The closed-form bound: for `0 < α < β` and `κ = β/α`,
`1 / T_k((β + α)/(β - α)) ≤ 2 ((√κ - 1)/(√κ + 1))^k`. -/
theorem inv_eval_T_le_two_mul_pow {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ ≤
      2 * ((√(β / α) - 1) / (√(β / α) + 1)) ^ k := by
  have hρ := one_lt_sqrt_add_one_div_sqrt_sub_one ((one_lt_div hα).2 hαβ)
  have hμ := add_div_sub_eq_add_inv_div_two hα (hα.trans hαβ).le
  have hρ₀ := one_pos.trans hρ
  have h := Chebyshev.pow_div_two_le_eval_T_add_inv_div_two k hρ₀
  rw [← hμ] at h
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]

/-- The closed-form lower bound: for `0 < α < β` and `κ = β/α`,
`((√κ - 1)/(√κ + 1))^k ≤ 1 / T_k((β + α)/(β - α))`. So the bound of
`TauCeti.inv_eval_T_le_two_mul_pow` is sharp up to the factor `2`. -/
theorem pow_le_inv_eval_T {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    ((√(β / α) - 1) / (√(β / α) + 1)) ^ k ≤
      ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
  have hρ := one_lt_sqrt_add_one_div_sqrt_sub_one ((one_lt_div hα).2 hαβ)
  have hμ := add_div_sub_eq_add_inv_div_two hα (hα.trans hαβ).le
  have h := Chebyshev.eval_T_add_inv_div_two_le_pow k hρ.le
  rw [← hμ] at h
  rw [← inv_div (√(β / α) + 1), inv_pow]
  exact inv_anti₀ (one_pos.trans_le (one_le_eval_T_add_div_sub hα.le hαβ k)) h

end TauCeti
