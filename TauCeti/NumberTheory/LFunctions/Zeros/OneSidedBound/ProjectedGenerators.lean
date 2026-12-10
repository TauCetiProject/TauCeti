/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.ProjectedSpan
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

/-!
# Short auxiliary generators at the long cutoff

The action of the supplied central idempotent, scaled by the group order, preserves the
original twist-dependent clearing scalars. If `4 * log |G| ≤ x^99`, the long cutoff absorbs
the projection cost into a common squared-length bound for completing a basis of the image.

The budgets are those in `New.Data.exists_span_isAuxiliaryForm_eq_top` in
`New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof].

Adapted from TauCetiProject/TauCeti#49823 by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.OneSidedBound

open Real
open scoped NNReal

/-- The image of the supplied central idempotent is spanned by cleared auxiliary forms of
conjugated squared length at most `exp (2 * x₁² * b²)`. Scaling the idempotent action by `|G|`
adds at most `4 * log |G|` to the input logarithmic squared-length bound `x^202 * b²`;
the cutoff absorbs this cost provided `4 * log |G| ≤ x^99`. -/
theorem AdmissibleData.span_auxiliary_forms_eq_range {P : Parameters} {vacuumBound : ℝ≥0}
    {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {T C V G : Type*} [One T] [Fintype C] [AddCommGroup V] [Module ℂ V]
    [Group G] [Finite G] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G}
    (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ G))
    (hG : 4 * log (Nat.card G : ℝ) ≤ (x : ℝ) ^ 99)
    (γ : T → ℂ) (X : Set V)
    (hX : Submodule.span ℂ ((ρ.asAlgebraHom e) '' X) = LinearMap.range (ρ.asAlgebraHom e))
    (hshort : ∀ v ∈ X, ∀ g σ, L.normSqAt σ (ρ g v) ≤ exp ((x : ℝ) ^ 202 * (D.b : ℝ) ^ 2))
    (hclear : ∀ v ∈ X, ∀ g t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t (ρ g v) ∈ L.integral t ι ht) :
    Submodule.span ℂ ({v | (∀ t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t v ∈ L.integral t ι ht) ∧
      (∀ σ, L.normSqAt σ v ≤ exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2))} ∩
      (LinearMap.range (ρ.asAlgebraHom e) : Set V)) = LinearMap.range (ρ.asAlgebraHom e) := by
  have hx : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr D.x_pos
  have hb : (1 : ℝ) ≤ D.b := Nat.one_le_cast.mpr D.b_pos
  have hpow : (x : ℝ) ^ 202 ≤ (D.x₁ : ℝ) := by
    exact_mod_cast (pow_le_pow_right₀ D.x_pos (by decide : 202 ≤ 10 ^ 6)).trans D.pow_x_le_x₁
  have h₁ : (x : ℝ) ^ 202 ≤ (D.x₁ : ℝ) ^ 2 :=
    hpow.trans (le_self_pow₀ (Nat.one_le_cast.mpr D.x₁_pos) (by decide))
  have h₂ : (x : ℝ) ^ 99 ≤ (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 :=
    ((pow_le_pow_right₀ hx (by decide : 99 ≤ 202)).trans h₁).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb))
  have hbudget : (Nat.card G : ℝ) ^ 4 * exp ((x : ℝ) ^ 202 * (D.b : ℝ) ^ 2) ≤
      exp (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2) := by
    rw [← exp_log (Nat.cast_pos.mpr Nat.card_pos), ← exp_natCast_mul, ← exp_add, exp_le_exp]
    push_cast
    linarith only [hG, h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (D.b : ℝ))]
  refine le_antisymm (Submodule.span_le.mpr fun _ hv ↦ hv.2) ?_
  refine (L.span_short_cleared_vectors_eq_range ρ he hc γ X hX hshort hclear).symm.le.trans ?_
  exact Submodule.span_mono fun _ hv ↦ ⟨⟨hv.1.1, fun σ ↦ (hv.1.2 σ).trans hbudget⟩, hv.2⟩

end TauCeti.OneSidedBound
