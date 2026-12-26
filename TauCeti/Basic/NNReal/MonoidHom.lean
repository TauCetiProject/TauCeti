/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Extending homomorphisms from the nonnegative reals to the reals

A homomorphism `σ ↦ U σ` from the additive monoid `ℝ≥0` to a group `G` extends uniquely to a
homomorphism from the additive group `ℝ`, by `z ↦ U z⁺ (U z⁻)⁻¹`. The values `U σ` commute with
each other, since `U σ U τ = U (σ + τ) = U τ U σ`, so `U σ (U τ)⁻¹` only depends on `σ - τ`.

## Main results

* `MonoidHom.existsUnique_apply_ofAdd_coe_eq`: the extension.
-/

public section

open scoped NNReal

namespace MonoidHom

/-- **Homomorphisms from `ℝ≥0` extend to `ℝ`.** A homomorphism from the additive monoid of
nonnegative reals to a group extends uniquely to the additive group of real numbers. -/
theorem existsUnique_apply_ofAdd_coe_eq {G : Type*} [Group G] (U : Multiplicative ℝ≥0 →* G) :
    ∃! Λ : Multiplicative ℝ →* G, ∀ σ : ℝ≥0, Λ (.ofAdd (σ : ℝ)) = U (.ofAdd σ) := by
  have hU (σ τ : ℝ≥0) : U (.ofAdd σ) * U (.ofAdd τ) = U (.ofAdd (σ + τ)) := by
    rw [ofAdd_add, map_mul]
  have hc (σ τ : ℝ≥0) : Commute (U (.ofAdd σ)) (U (.ofAdd τ))⁻¹ :=
    Commute.inv_right (by rw [Commute, SemiconjBy, hU, hU, add_comm])
  -- `U σ (U τ)⁻¹` only depends on `σ - τ`.
  have hwd {σ τ σ' τ' : ℝ≥0} (h : σ + τ' = σ' + τ) :
      U (.ofAdd σ) * (U (.ofAdd τ))⁻¹ = U (.ofAdd σ') * (U (.ofAdd τ'))⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← (hc τ τ').eq, ← mul_assoc, hU, ← h, ← hU,
      mul_inv_cancel_right]
  have hz (z : ℝ) : (z.toNNReal : ℝ) - (-z).toNNReal = z := by simp
  -- Every real number is the difference of its positive and negative parts.
  have hdecomp (z : Multiplicative ℝ) :
      z = .ofAdd (z.toAdd.toNNReal : ℝ) * (.ofAdd ((-z.toAdd).toNNReal : ℝ))⁻¹ := by
    rw [← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, hz, ofAdd_toAdd]
  refine ⟨.mk' (fun z ↦ U (.ofAdd z.toAdd.toNNReal) * (U (.ofAdd (-z.toAdd).toNNReal))⁻¹)
    fun z w ↦ ?_, fun σ ↦ ?_, fun Λ hΛ ↦ MonoidHom.ext fun z ↦ ?_⟩
  · set a := z.toAdd
    set b := w.toAdd
    have key : (a + b).toNNReal + ((-b).toNNReal + (-a).toNNReal) =
        a.toNNReal + b.toNNReal + (-(a + b)).toNNReal := by
      apply NNReal.coe_injective
      push_cast
      linarith [hz a, hz b, hz (a + b)]
    rw [toAdd_mul, hwd key, ← hU, ← hU, mul_inv_rev, (hc _ _).mul_mul_mul_comm]
  · simp [Real.toNNReal_of_nonpos]
  · conv_lhs => rw [hdecomp z]
    rw [map_mul, map_inv, hΛ, hΛ]
    rfl

end MonoidHom
