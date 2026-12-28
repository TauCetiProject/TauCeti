/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.NumberTheory.ModularForms.ThetaLift.ProjectionDenominator
import TauCeti.Analysis.InnerProductSpace.Projection.FixedSubspace
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Denominators of projections to a line through orbit sums

Let the projection to the line `ℂ ∙ φ` have denominator at most `β` at an ultrametric place
(`TauCeti.ThetaLift.DenominatorLe`), and let `U i`, for `i` in a finite set `s`, be linear
isometries fixing `φ`, such as the operators of a finite central action that fixes a theta lift.
The denominator bound applies to the orbit sum `∑ i ∈ s, U i y` instead of `y`. Each translate has
the same projection to the line as `y`, so the pairing of `y'` with the projection of `y` is
controlled at the cost of the factor `‖place s.card‖`. At a place to `ℂ_[p]` the inverse of this
factor is the `p`-part `p ^ v_p(s.card)` of `s.card`.

Only the orbit sum has to be integral and admissible; `y` itself need not be. This is the intended
use: for example, the orbit sum of a test form can be orthogonal to the false lifts while the test
form is not. When `y` itself is integral and admissible,
`TauCeti.ThetaLift.DenominatorLe.norm_inner_starProjection_le` applies to `y` directly, without the
loss of the factor `‖place s.card‖`.

## Main results

* `TauCeti.ThetaLift.DenominatorLe.norm_card_mul_inner_starProjection_le`: the bound
  `exp(-r * β) * ‖place (s.card * ⟪y', pr y⟫)‖ ≤ 1` for the projection `pr` to `ℂ ∙ φ`.
* `TauCeti.ThetaLift.DenominatorLe.norm_inner_starProjection_le_exp_mul_pow`: at a place to
  `ℂ_[p]`, `‖place ⟪pr y', pr y⟫‖ ≤ exp(r * β) * p ^ v_p(s.card)`.
* `TauCeti.ThetaLift.DenominatorLe.norm_linePairing_le_exp_mul_pow`: the same bound for the line
  pairing `P(y', φ) P(φ, y) / P(φ, φ)` of a positive definite hermitian form `P`, read in the inner
  product space `LinearMap.PairingSpace P`.

## References

The statements follow `New.Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le` and
`New.Selmer.DenominatorLe.norm_inner_starProjection_le` in
`grh/src/New/OneLift/HeckeValues/CentralAction.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
operators are the normalized central action on algebraic forms and the sum runs over the classes
of `U(1)`; here they are any finite family of linear isometries fixing `φ`, and the integrality of
the orbit sum is a hypothesis.

Adapted from Tau Ceti PR #48137 by suii00.
-/

public section

open scoped InnerProductSpace

open Module

namespace TauCeti.ThetaLift

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Let the projection to `ℂ ∙ φ` have denominator at most `β` at `place`, and let `U i` for
`i ∈ s` be linear isometries fixing `φ`. If the orbit sum `∑ i ∈ s, U i y` is locally integral and
admissible, then `s.card` times the pairing of a globally integral `y'` with the projection of `y`
satisfies `exp(-r * β) * ‖place (s.card * ⟪y', pr y⟫)‖ ≤ 1`. -/
theorem DenominatorLe.norm_card_mul_inner_starProjection_le {p : ℕ} [Fact p.Prime] {K : Type*}
    [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K] {place : ℂ →+* K}
    {b : Basis ι ℂ E} {φ : E} {admissible : Submodule ℂ E} {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b (ℂ ∙ φ) admissible r β) (U : κ → E →ₗᵢ[ℂ] E) (s : Finset κ)
    (hU : ∀ i ∈ s, U i φ = φ) {y y' : E}
    (hy : ∑ i ∈ s, U i y ∈ coordinateIntegralLattice place b)
    (hadm : ∑ i ∈ s, U i y ∈ admissible) (hy' : IsCoordinateIntegralEverywhere p b y') :
    Real.exp (-(r : ℝ) * β) * ‖place (s.card * ⟪y', (ℂ ∙ φ).starProjection y⟫_ℂ)‖ ≤ 1 := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  have hfix : ∀ i ∈ s, ∀ v ∈ ℂ ∙ φ, U i v = v := by
    rintro i hi v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, hU i hi]
  have hpair := h.norm_inner_starProjection_le (finrank_span_singleton hφ) hy hadm hy'
  rwa [Submodule.starProjection_sum_linearIsometry_apply _ U s hfix, ← Nat.cast_smul_eq_nsmul ℂ,
    inner_smul_right] at hpair

/-- At a place to `ℂ_[p]`, under the hypotheses of
`DenominatorLe.norm_card_mul_inner_starProjection_le` with `s` nonempty, the pairing of the
projections of `y'` and `y` to `ℂ ∙ φ` has norm at most `exp(r * β) * p ^ v_p(s.card)`. -/
theorem DenominatorLe.norm_inner_starProjection_le_exp_mul_pow {p : ℕ} [Fact p.Prime]
    {place : ℂ →+* ℂ_[p]} {b : Basis ι ℂ E} {φ : E} {admissible : Submodule ℂ E} {r : ℕ}
    {β : ℝ} (h : DenominatorLe p place b (ℂ ∙ φ) admissible r β) (U : κ → E →ₗᵢ[ℂ] E)
    {s : Finset κ} (hs : s.Nonempty) (hU : ∀ i ∈ s, U i φ = φ) {y y' : E}
    (hy : ∑ i ∈ s, U i y ∈ coordinateIntegralLattice place b)
    (hadm : ∑ i ∈ s, U i y ∈ admissible) (hy' : IsCoordinateIntegralEverywhere p b y') :
    ‖place ⟪(ℂ ∙ φ).starProjection y', (ℂ ∙ φ).starProjection y⟫_ℂ‖ ≤
      Real.exp (r * β) * (p : ℝ) ^ padicValNat p s.card := by
  have hbound := h.norm_card_mul_inner_starProjection_le U s hU hy hadm hy'
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  -- The norm of `s.card` at `ℂ_[p]` is the inverse of its `p`-part.
  have hcard : ‖place (s.card : ℂ)‖ = ((p : ℝ) ^ padicValNat p s.card)⁻¹ := by
    rw [map_natCast, norm_natCast_eq_norm_padic (p := p),
      Padic.norm_natCast_eq_zpow hs.card_pos.ne', zpow_neg, zpow_natCast]
  rw [map_mul, norm_mul, hcard, neg_mul, Real.exp_neg, ← mul_assoc, ← mul_inv] at hbound
  rw [Submodule.inner_starProjection_left_eq_right,
    (ℂ ∙ φ).starProjection_eq_self_iff.2 ((ℂ ∙ φ).starProjection_apply_mem y)]
  simpa using (inv_mul_le_iff₀ (mul_pos (Real.exp_pos _) (pow_pos hp _))).1 hbound

open LinearMap LinearMap.PairingSpace in
/-- **Denominators of line pairings.** Let `P` be a positive definite hermitian form on `W`. At a
place to `ℂ_[p]`, let the projection to the line of `φ` in `LinearMap.PairingSpace P` have
denominator at most `β`, and let `U i`, for `i` in a nonempty finite set `s`, be linear isometries
fixing `φ` whose orbit sum of `y` is locally integral and admissible. Then the line pairing
`P(y', φ) P(φ, y) / P(φ, φ)` of a globally integral `y'` has norm at most
`exp(r * β) * p ^ v_p(s.card)`. -/
theorem DenominatorLe.norm_linePairing_le_exp_mul_pow {W : Type*} [AddCommMonoid W]
    [Module ℂ W] {P : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} [P.IsPosDef] {p : ℕ} [Fact p.Prime]
    {place : ℂ →+* ℂ_[p]} {b : Basis ι ℂ (PairingSpace P)} {φ : W}
    {admissible : Submodule ℂ (PairingSpace P)} {r : ℕ} {β : ℝ}
    (h : DenominatorLe p place b (ℂ ∙ equiv P φ) admissible r β)
    (U : κ → PairingSpace P →ₗᵢ[ℂ] PairingSpace P) {s : Finset κ} (hs : s.Nonempty)
    (hU : ∀ i ∈ s, U i (equiv P φ) = equiv P φ) {y y' : W}
    (hy : ∑ i ∈ s, U i (equiv P y) ∈ coordinateIntegralLattice place b)
    (hadm : ∑ i ∈ s, U i (equiv P y) ∈ admissible)
    (hy' : IsCoordinateIntegralEverywhere p b (equiv P y')) :
    ‖place (linePairing P φ y' y)‖ ≤ Real.exp (r * β) * (p : ℝ) ^ padicValNat p s.card := by
  rw [← inner_starProjection]
  exact h.norm_inner_starProjection_le_exp_mul_pow U hs hU hy hadm hy'

end TauCeti.ThetaLift
