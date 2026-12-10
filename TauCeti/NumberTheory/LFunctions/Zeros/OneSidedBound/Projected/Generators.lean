/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.Height.LatticeOverPairs.AuxiliaryVectors
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.Height.LatticeOverPairs.ProjectedSpan

/-!
# Short auxiliary generators at the long cutoff

The action of the supplied central idempotent, scaled by the group order, preserves the
original twist-dependent clearing scalars when they clear every translate of the input family
by the support of the idempotent. The input squared lengths may exceed `exp (x^202 * b²)` by a
logarithmic allowance `a`, such as the logarithm of a number of classes. If
`a + 4 * log |G| ≤ x^99`, the long cutoff absorbs the allowance and the projection cost into a
common squared-length bound for completing a basis of the image. Under the class-count and
residue-size bounds, this hypothesis is
`TauCeti.OneSidedBound.AdmissibleData.log_classCount_add_four_mul_log_reductionOrder_le`.

The budgets are those in `New.Data.exists_span_isAuxiliaryForm_eq_top` in
`New/Determinant/Twist/LongForms.lean` of [lsernau/grh-lean][short-proof].

Adapted from TauCetiProject/TauCeti#49823 by sqrt-of-2.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

namespace TauCeti.OneSidedBound

open Real
open scoped NNReal

/-- Suppose the set `X` projects onto a spanning set of the image of the supplied central
idempotent `e`, and its translates by the support of `e` are cleared at the allowed twists by
the scalars `γ` and have conjugated squared lengths at most `exp (a + x^202 * b²)`. If
`a + 4 * log |G| ≤ x^99`, the image is spanned by its auxiliary vectors of logarithmic bound
`2 * x₁² * b²`. -/
theorem AdmissibleData.span_auxiliaryVectors_inter_range_eq_range {P : Parameters}
    {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {T C V G : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
    [Group G] [Finite G] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (ρ : Representation ℂ G V) {e : MonoidAlgebra ℂ G}
    (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ G))
    {a : ℝ} (hG : a + 4 * log (Nat.card G : ℝ) ≤ (x : ℝ) ^ 99)
    (γ : T → ℂ) (X : Set V)
    (hX : Submodule.span ℂ ((ρ.asAlgebraHom e) '' X) = LinearMap.range (ρ.asAlgebraHom e))
    (hshort : ∀ v ∈ X, ∀ g ∈ e.coeff.support, ∀ σ,
      L.normSqAt σ (ρ g v) ≤ exp (a + (x : ℝ) ^ 202 * (D.b : ℝ) ^ 2))
    (hclear : ∀ v ∈ X, ∀ g ∈ e.coeff.support, ∀ t ι (ht : L.allowed t ι.primeIndex),
      γ t • L.lift t (ρ g v) ∈ L.integral t ι ht) :
    Submodule.span ℂ (L.auxiliaryVectors γ (2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2) ∩
      (LinearMap.range (ρ.asAlgebraHom e) : Set V)) = LinearMap.range (ρ.asAlgebraHom e) := by
  have hb : (1 : ℝ) ≤ D.b := Nat.one_le_cast.mpr D.b_pos
  have hx₁ : (D.x₁ : ℝ) ≤ (D.x₁ : ℝ) ^ 2 := le_self_pow₀ (Nat.one_le_cast.mpr D.x₁_pos) (by decide)
  have h202 : (x : ℝ) ^ 202 ≤ D.x₁ := by exact_mod_cast D.pow_x_le_x₁_of_le (by decide)
  have h99 : (x : ℝ) ^ 99 ≤ D.x₁ := by exact_mod_cast D.pow_x_le_x₁_of_le (by decide)
  have h₁ : (x : ℝ) ^ 202 ≤ (D.x₁ : ℝ) ^ 2 := h202.trans hx₁
  have h₂ : (x : ℝ) ^ 99 ≤ (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 :=
    (h99.trans hx₁).trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hb))
  have hbudget : a + (x : ℝ) ^ 202 * (D.b : ℝ) ^ 2 + 4 * log (Nat.card G) ≤
      2 * (D.x₁ : ℝ) ^ 2 * (D.b : ℝ) ^ 2 := by
    linarith only [hG, h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (D.b : ℝ))]
  refine le_antisymm (Submodule.span_le.mpr fun _ hv ↦ hv.2) ?_
  refine (L.span_auxiliaryVectors_inter_range_eq_range ρ he hc γ X hX hshort hclear).symm.le.trans
    (Submodule.span_mono fun v hv ↦ ⟨?_, hv.2⟩)
  obtain ⟨hcl, hsh⟩ := L.mem_auxiliaryVectors_iff.1 hv.1
  exact L.mem_auxiliaryVectors_iff.2 ⟨hcl, fun σ ↦ (hsh σ).trans (exp_le_exp.2 hbudget)⟩

end TauCeti.OneSidedBound
