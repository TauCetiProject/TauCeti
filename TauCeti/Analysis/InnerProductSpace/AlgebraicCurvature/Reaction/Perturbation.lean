/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.TwoFormIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Order.Ring.Abs

/-!
# Perturbation bounds for the algebraic curvature reaction

Adding a multiple of the identity on skew pairs changes the reaction components and their
quadratic contraction by explicit amounts controlled by an entrywise bound on the array.
These estimates do not require the algebraic curvature symmetries.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped BigOperators

namespace TauCeti.FourTensor

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- A two-form identity perturbation changes each reaction component by a quantity
bounded by the original entry bounds, dimension and perturbation size. -/
theorem abs_reactionComponentOfArray_add_twoFormIdentity_sub_le
    (R : I → I → I → I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ K) (a b c d : I) :
    |reactionComponentOfArray (fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d)
      a b c d - reactionComponentOfArray R a b c d| ≤
      5 * (Fintype.card I : ℝ) ^ 2 * ψ * (2 * K + 1) := by
  let C := (Fintype.card I : ℝ) ^ 2 * ψ * (2 * K + 1)
  have hshift (a b c d : I) : |ψ * twoFormIdentity a b c d| ≤ ψ := by
    rw [mul_comm]
    exact abs_mul_le_of_abs_le_one (abs_twoFormIdentity_le_one a b c d) (abs_of_nonneg hψ).le
  have hbound (r s i j : I → I → ℝ)
      (hr : ∀ e t, |r e t| ≤ K) (hs : ∀ e t, |s e t| ≤ K)
      (hi : ∀ e t, |i e t| ≤ ψ) (hj : ∀ e t, |j e t| ≤ ψ) :
      |(∑ e, ∑ t, (r e t + i e t) * (s e t + j e t)) -
        (∑ e, ∑ t, r e t * s e t)| ≤ C := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _e : I, ∑ _t : I, ψ * (2 * K + 1) := by
        refine Finset.abs_sum_le_sum_of_abs_le fun e _ ↦
          Finset.abs_sum_le_sum_of_abs_le fun t _ ↦ ?_
        have h := abs_add_mul_add_sub_mul_le_of_abs_le (hr e t) (hs e t) (hi e t) (hj e t)
        linarith only [h, mul_le_mul_of_nonneg_right hψone hψ]
      _ = C := by
        simp only [C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have h₁ := abs_le.mp (hbound (R a b) (R c d)
    (fun e t ↦ ψ * twoFormIdentity a b e t) (fun e t ↦ ψ * twoFormIdentity c d e t)
    (hR a b) (hR c d) (hshift a b) (hshift c d))
  have h₂ := abs_le.mp (hbound (fun e t ↦ R a e c t) (fun e t ↦ R b e d t)
    (fun e t ↦ ψ * twoFormIdentity a e c t) (fun e t ↦ ψ * twoFormIdentity b e d t)
    (fun e t ↦ hR a e c t) (fun e t ↦ hR b e d t)
    (fun e t ↦ hshift a e c t) (fun e t ↦ hshift b e d t))
  have h₃ := abs_le.mp (hbound (fun e t ↦ R a e d t) (fun e t ↦ R b e c t)
    (fun e t ↦ ψ * twoFormIdentity a e d t) (fun e t ↦ ψ * twoFormIdentity b e c t)
    (fun e t ↦ hR a e d t) (fun e t ↦ hR b e c t)
    (fun e t ↦ hshift a e d t) (fun e t ↦ hshift b e c t))
  rw [reactionComponentOfArray_def, reactionComponentOfArray_def]
  dsimp only [C] at h₁ h₂ h₃
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1, h₃.2], by linarith only [h₁.2, h₂.2, h₃.1]⟩

/-- For `|R| ≤ K` entrywise and `0 ≤ ψ ≤ 1`, adding `ψ` times the two-form identity changes
the curvature reaction contracted with `U` by at most `5 n⁴ ψ (2K + 1) ∑ U²`, where `n` is
the number of indices. -/
theorem abs_sum_reactionComponentOfArray_mul_mul_add_twoFormIdentity_sub_le
    (R : I → I → I → I → ℝ) (U : I → I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (hψone : ψ ≤ 1)
    (hR : ∀ a b c d, |R a b c d| ≤ K) :
    |(∑ a, ∑ b, ∑ c, ∑ d,
      reactionComponentOfArray (fun i j k l ↦ R i j k l + ψ * twoFormIdentity i j k l)
        a b c d * U a b * U c d) -
      (∑ a, ∑ b, ∑ c, ∑ d, reactionComponentOfArray R a b c d * U a b * U c d)| ≤
      5 * (Fintype.card I : ℝ) ^ 4 * ψ * (2 * K + 1) * ∑ a, ∑ b, (U a b) ^ 2 := by
  let S := fun a b c d ↦ R a b c d + ψ * twoFormIdentity a b c d
  let C := 5 * (Fintype.card I : ℝ) ^ 2 * ψ * (2 * K + 1)
  have h := Finset.univ.abs_sum_sum_mul_mul_le_card_mul_sum_sq
    (fun (x y : I × I) ↦ reactionComponentOfArray S x.1 x.2 y.1 y.2 -
      reactionComponentOfArray R x.1 x.2 y.1 y.2) (fun x ↦ U x.1 x.2) (C := C)
    (fun x _ y _ ↦ abs_reactionComponentOfArray_add_twoFormIdentity_sub_le R ψ K hψ hψone hR
      x.1 x.2 y.1 y.2)
  simp only [Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  calc
    _ = |∑ a, ∑ b, ∑ c, ∑ d,
      (reactionComponentOfArray S a b c d - reactionComponentOfArray R a b c d) *
        U a b * U c d| := by simp only [S, sub_mul, Finset.sum_sub_distrib]
    _ ≤ C * ((Fintype.card I : ℝ) * Fintype.card I) * ∑ a, ∑ b, (U a b) ^ 2 := h
    _ = _ := by
      dsimp only [C]
      ring

end TauCeti.FourTensor
