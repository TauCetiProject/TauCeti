/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Complex.HalfPlane.Unbounded
import TauCeti.Analysis.Polynomial.Basic

/-!
# A-acceptable rational functions

A rational function `P / Q` over `ℂ`, given by a pair of polynomials, is *A-acceptable* if `Q` has
no zero and `‖P z / Q z‖ ≤ 1` on the closed left half-plane `Re z ≤ 0`. These are the stability
functions of A-stable one-step methods for ordinary differential equations.

By the Phragmén–Lindelöf principle the bound is needed only on the imaginary axis: `P / Q` is
A-acceptable if and only if `Q` has no zero with `Re z ≤ 0` and `‖P (i y)‖ ≤ ‖Q (i y)‖` for every
real `y`. No condition at infinity is needed, since the bound on the axis forces `deg P ≤ deg Q`.

## Main definitions

* `TauCeti.IsAAcceptable P Q`: the rational function `P / Q` is A-acceptable.

## Main results

* `TauCeti.isAAcceptable_iff_norm_eval_le`: the definition with `‖P z‖ ≤ ‖Q z‖` in place of the
  bound for the quotient.
* `TauCeti.IsAAcceptable.natDegree_le`: `deg P ≤ deg Q` for an A-acceptable `P / Q`.
* `TauCeti.isAAcceptable_iff_norm_eval_mul_I_le`: the criterion on the imaginary axis.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Sections IV.3 and IV.4.
-/

public section

open Asymptotics Bornology Complex Filter Polynomial

namespace TauCeti

/-- A rational function `P / Q` is **A-acceptable** if `Q` has no zero and `‖P / Q‖ ≤ 1` on the
closed left half-plane. -/
def IsAAcceptable (P Q : ℂ[X]) : Prop :=
  ∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0 ∧ ‖P.eval z / Q.eval z‖ ≤ 1

variable {P Q P₁ P₂ Q₁ Q₂ : ℂ[X]}

/-- The defining property of `IsAAcceptable`. -/
theorem isAAcceptable_iff : IsAAcceptable P Q ↔
    ∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0 ∧ ‖P.eval z / Q.eval z‖ ≤ 1 :=
  Iff.rfl

/-- `P / Q` is A-acceptable if and only if `Q z ≠ 0` and `‖P z‖ ≤ ‖Q z‖` whenever `Re z ≤ 0`. -/
theorem isAAcceptable_iff_norm_eval_le : IsAAcceptable P Q ↔
    ∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0 ∧ ‖P.eval z‖ ≤ ‖Q.eval z‖ :=
  isAAcceptable_iff.trans <| forall₂_congr fun z _ ↦ and_congr_right fun hz ↦ by
    rw [norm_div, div_le_one (norm_pos_iff.2 hz)]

namespace IsAAcceptable

/-- The denominator of an A-acceptable `P / Q` has no zero in the closed left half-plane. -/
theorem eval_ne_zero (h : IsAAcceptable P Q) {z : ℂ} (hz : z.re ≤ 0) : Q.eval z ≠ 0 :=
  (isAAcceptable_iff.1 h z hz).1

/-- The numerator of an A-acceptable `P / Q` is bounded by the denominator in the closed left
half-plane. -/
theorem norm_eval_le (h : IsAAcceptable P Q) {z : ℂ} (hz : z.re ≤ 0) :
    ‖P.eval z‖ ≤ ‖Q.eval z‖ :=
  (isAAcceptable_iff_norm_eval_le.1 h z hz).2

/-- The denominator of an A-acceptable `P / Q` is not the zero polynomial. -/
theorem ne_zero (h : IsAAcceptable P Q) : Q ≠ 0 := by
  rintro rfl
  exact h.eval_ne_zero (z := 0) le_rfl eval_zero

/-- The degree of the numerator of an A-acceptable `P / Q` is at most that of the denominator. -/
theorem natDegree_le (h : IsAAcceptable P Q) : P.natDegree ≤ Q.natDegree := by
  refine natDegree_le_of_forall_norm_eval_div_le h.ne_zero (S := {z : ℂ | z.re ≤ 0}) (fun hS ↦ ?_)
    fun z hz ↦ (isAAcceptable_iff.1 h z hz).2
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  obtain ⟨z, hz, hRz⟩ := exists_re_lt_and_lt_norm 0 R
  exact hRz.not_ge (hR z hz.le)

/-- A product of A-acceptable rational functions is A-acceptable. -/
theorem mul (h₁ : IsAAcceptable P₁ Q₁) (h₂ : IsAAcceptable P₂ Q₂) :
    IsAAcceptable (P₁ * P₂) (Q₁ * Q₂) :=
  isAAcceptable_iff_norm_eval_le.2 fun z hz ↦ by
    simp only [eval_mul, norm_mul]
    exact ⟨mul_ne_zero (h₁.eval_ne_zero hz) (h₂.eval_ne_zero hz),
      mul_le_mul (h₁.norm_eval_le hz) (h₂.norm_eval_le hz) (norm_nonneg _) (norm_nonneg _)⟩

end IsAAcceptable

/-- **The criterion on the imaginary axis.** `P / Q` is A-acceptable if and only if `Q` has no zero
in the closed left half-plane and `‖P (i y)‖ ≤ ‖Q (i y)‖` for every real `y`. -/
theorem isAAcceptable_iff_norm_eval_mul_I_le : IsAAcceptable P Q ↔
    (∀ z : ℂ, z.re ≤ 0 → Q.eval z ≠ 0) ∧ ∀ y : ℝ, ‖P.eval (y * I)‖ ≤ ‖Q.eval (y * I)‖ := by
  refine ⟨fun h ↦ ⟨fun z hz ↦ h.eval_ne_zero hz, fun y ↦ h.norm_eval_le (by simp)⟩,
    fun ⟨hQ, hPQ⟩ ↦ isAAcceptable_iff.2 fun z hz ↦ ⟨hQ z hz, ?_⟩⟩
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQ 0 le_rfl eval_zero
  have hI (y : ℝ) : ‖P.eval (y * I) / Q.eval (y * I)‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hPQ y) (norm_nonneg _)
  -- the bound on the imaginary axis gives `deg P ≤ deg Q`, so `P / Q` is bounded at infinity
  have hdeg : P.natDegree ≤ Q.natDegree := by
    refine natDegree_le_of_forall_norm_eval_div_le hQ0 (S := Set.range fun y : ℝ ↦ (y * I : ℂ))
      (fun hS ↦ ?_) (Set.forall_mem_range.2 hI)
    obtain ⟨R, hR⟩ := hS.exists_norm_le
    have := hR _ ⟨|R| + 1, rfl⟩
    simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at this
    linarith [le_abs_self (|R| + 1), le_abs_self R]
  have hO : (fun w : ℂ ↦ P.eval (-w) / Q.eval (-w)) =O[cobounded ℂ] fun _ ↦ (1 : ℝ) := by
    have hdeg' : P.degree ≤ Q.degree := by
      rw [degree_eq_natDegree hQ0]
      exact degree_le_of_natDegree_le hdeg
    have h := (isBigO_cobounded_of_degree_le hdeg').comp_tendsto tendsto_neg_cobounded
    simp only [div_eq_mul_inv]
    refine (h.mul (isBigO_refl (fun w ↦ (Q.eval (-w))⁻¹) _)).trans (isBigO_of_le _ fun w ↦ ?_)
    simpa [← div_eq_mul_inv, norm_div] using div_self_le_one ‖Q.eval (-w)‖
  -- apply the Phragmén–Lindelöf principle to `w ↦ P (-w) / Q (-w)` on the right half-plane
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ P.eval (-w) / Q.eval (-w)) {w | 0 < w.re} := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    rw [closure_setOfPred_lt_re] at hw
    exact ((P.differentiable.comp differentiable_neg) w |>.div
      ((Q.differentiable.comp differentiable_neg) w) (hQ _ (by simpa using hw)))
      |>.differentiableWithinAt
  have h := PhragmenLindelof.right_half_plane_of_bounded_on_real hd (C := 1) (z := -z)
    ⟨0, two_pos, 0, (hO.mono inf_le_left).congr_right fun w ↦ by simp⟩
    (hO.comp_tendsto (RCLike.tendsto_ofReal_atTop_cobounded ℂ)).isBoundedUnder_le (fun y ↦ ?_)
    (by simpa using hz)
  · simpa only [neg_neg] using h
  · simpa only [ofReal_neg, neg_mul] using hI (-y)

end TauCeti
