/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.Exponential.UniformDecay
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Resolvent of a bounded generator

This file identifies the Laplace-transform resolvent of the uniformly continuous semigroup
`t ↦ exp (tA)` with the Neumann series for `λI - A`.  For `‖A‖ < λ`, the series

`λ⁻¹ ∑' n, (λ⁻¹ A)ⁿ`

converges in the Banach algebra of bounded operators and is a two-sided inverse of `λI - A`.
More generally, for any growth bound `(ω, M)` of `t ↦ exp (tA)` and `ω < λ`, the Laplace
resolvent is a two-sided inverse of `λ • 1 - A` (`sub_mul_ofBounded_resolvent`,
`ofBounded_resolvent_mul_sub`), so the integral construction agrees with Mathlib's
Banach-algebra resolvent (`ofBounded_resolvent_eq_resolvent`).

The Neumann formula uses Mathlib's `spectrum.units_smul_resolvent_self` and
`geom_series_eq_inverse`.

At the other extreme, if `t ↦ exp (tA)` decays, `‖exp (tA)‖ ≤ C e^{-γ t}` with `γ > 0`, then `0`
lies beyond the growth exponent `-γ`, and the resolvent at `0`, `∫₀^∞ exp (tA) dt`, inverts `-A`.
So an exponentially stable bounded operator is invertible, with `‖A⁻¹‖ ≤ C / γ`
(`ContinuousLinearMap.isInvertible_of_norm_exp_smul_le`,
`ContinuousLinearMap.norm_inverse_le_of_norm_exp_smul_le`); by the uniform decay estimate the same
holds as soon as `exp (tA) → 0` (`ContinuousLinearMap.isInvertible_of_tendsto_exp_smul`). This is
the bound on the inverse of the linearization of a stable equilibrium, for instance of the fast
Jacobian of a singularly perturbed system.

## References

See Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section I.3.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

/-- For any growth bound `(ω, M)` of `t ↦ exp (tA)` and `ω < λ`, the Laplace-transform resolvent
is a right inverse of `λ • 1 - A`. -/
theorem sub_mul_ofBounded_resolvent (A : X →L[ℝ] X) {ω M : ℝ}
    (hb : (ofBounded A).HasGrowthBound ω M) {lambda : ℝ} (hlambda : ω < lambda) :
    (lambda • 1 - A) * (ofBounded A).resolvent hb lambda hlambda = 1 := by
  ext x
  have h := (ofBounded A).resolventRightInv hb lambda hlambda x
  rw [LinearPMap.congr_fun (ofBounded_generator A) _ Submodule.mem_top] at h
  simpa using h

/-- For any growth bound `(ω, M)` of `t ↦ exp (tA)` and `ω < λ`, the Laplace-transform resolvent
is a left inverse of `λ • 1 - A`. -/
theorem ofBounded_resolvent_mul_sub (A : X →L[ℝ] X) {ω M : ℝ}
    (hb : (ofBounded A).HasGrowthBound ω M) {lambda : ℝ} (hlambda : ω < lambda) :
    (ofBounded A).resolvent hb lambda hlambda * (lambda • 1 - A) = 1 := by
  ext x
  have h := (ofBounded A).resolventLeftInv hb lambda hlambda ⟨x, mem_ofBounded_domain A x⟩
  rw [LinearPMap.congr_fun (ofBounded_generator A) _ Submodule.mem_top] at h
  simpa using h

/-- For any growth bound `(ω, M)` of `t ↦ exp (tA)` and `ω < λ`, the Laplace-transform resolvent
agrees with Mathlib's Banach-algebra resolvent of `A`. -/
theorem ofBounded_resolvent_eq_resolvent (A : X →L[ℝ] X) {ω M : ℝ}
    (hb : (ofBounded A).HasGrowthBound ω M) {lambda : ℝ} (hlambda : ω < lambda) :
    (ofBounded A).resolvent hb lambda hlambda = _root_.resolvent A lambda := by
  rw [_root_.resolvent, Algebra.algebraMap_eq_smul_one]
  exact (Ring.inverse_unit ⟨_, _, sub_mul_ofBounded_resolvent A hb hlambda,
    ofBounded_resolvent_mul_sub A hb hlambda⟩).symm

/-- For `λ > ‖A‖`, the Laplace-transform resolvent of `t ↦ exp (tA)` is the Neumann series
`λ⁻¹ ∑' n, (λ⁻¹ A)ⁿ`. -/
@[simp] theorem ofBounded_resolvent_eq_inv_smul_tsum_pow (A : X →L[ℝ] X) {lambda : ℝ}
    (hlambda : ‖A‖ < lambda) : (ofBounded A).resolvent (ofBounded_hasGrowthBound A) lambda hlambda =
      lambda⁻¹ • ∑' n : ℕ, (lambda⁻¹ • A) ^ n := by
  have hlambda_pos : 0 < lambda := (norm_nonneg A).trans_lt hlambda
  have hnorm : ‖lambda⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hlambda_pos,
      inv_mul_lt_one₀ hlambda_pos]
    exact hlambda
  have hseries : lambda • _root_.resolvent A lambda = ∑' n : ℕ, (lambda⁻¹ • A) ^ n := by
    simpa only [Units.smul_def, Units.val_mk0, Units.val_inv_eq_inv_val, _root_.resolvent,
      map_one, ← geom_series_eq_inverse _ hnorm] using
      spectrum.units_smul_resolvent_self (r := Units.mk0 lambda hlambda_pos.ne') (a := A)
  rw [ofBounded_resolvent_eq_resolvent A (ofBounded_hasGrowthBound A) hlambda, ← hseries,
    inv_smul_smul₀ hlambda_pos.ne']

end StronglyContinuousSemigroup

end TauCeti.Semigroups

namespace ContinuousLinearMap

open Filter NormedSpace TauCeti.Semigroups TauCeti.Semigroups.StronglyContinuousSemigroup Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- For a growth bound with negative exponent, minus the resolvent at `0`,
`-∫₀^∞ exp (t • A) dt`, is a two-sided inverse of `A`. -/
private theorem comp_neg_ofBounded_resolvent_zero {A : X →L[ℝ] X} {ω M : ℝ}
    (hb : (ofBounded A).HasGrowthBound ω M) (hω : ω < 0) :
    A ∘L (-(ofBounded A).resolvent hb 0 hω) = .id ℝ X ∧
      -(ofBounded A).resolvent hb 0 hω ∘L A = .id ℝ X := by
  have h₁ := sub_mul_ofBounded_resolvent A hb hω
  have h₂ := ofBounded_resolvent_mul_sub A hb hω
  rw [zero_smul, zero_sub] at h₁ h₂
  exact ⟨by simpa [← mul_def, ← one_def] using h₁, by simpa [← mul_def, ← one_def] using h₂⟩

/-- **An exponentially stable operator is invertible.** If `‖exp (t • A)‖ ≤ C e^{-γ t}` for
`t ≥ 0` with `γ > 0`, then `A` is invertible. -/
theorem isInvertible_of_norm_exp_smul_le {A : X →L[ℝ] X} {C γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ t, 0 ≤ t → ‖exp (t • A)‖ ≤ C * Real.exp (-γ * t)) : A.IsInvertible := by
  have h := comp_neg_ofBounded_resolvent_zero (ofBounded_hasGrowthBound_of_norm_exp_smul_le hA)
    (neg_lt_zero.2 hγ)
  exact .of_inverse h.1 h.2

/-- **The inverse of an exponentially stable operator.** If `‖exp (t • A)‖ ≤ C e^{-γ t}` for
`t ≥ 0` with `γ > 0`, then `‖A⁻¹‖ ≤ C / γ`. -/
theorem norm_inverse_le_of_norm_exp_smul_le {A : X →L[ℝ] X} {C γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ t, 0 ≤ t → ‖exp (t • A)‖ ≤ C * Real.exp (-γ * t)) : ‖A.inverse‖ ≤ C / γ := by
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hA 0 le_rfl)
  rcases subsingleton_or_nontrivial X with hX | hX
  · rw [Subsingleton.elim A.inverse 0, norm_zero]
    positivity
  -- On a nontrivial space `‖exp (0 • A)‖ = 1`, so `C ≥ 1` and `(-γ, C)` is a growth bound.
  have hC1 : 1 ≤ C := by simpa using hA 0 le_rfl
  have hb := ofBounded_hasGrowthBound_of_norm_exp_smul_le hA
  have h := comp_neg_ofBounded_resolvent_zero hb (neg_lt_zero.2 hγ)
  rw [inverse_eq h.1 h.2, norm_neg]
  refine ((ofBounded A).resolvent_norm_le hb 0 (neg_lt_zero.2 hγ)).trans_eq ?_
  rw [max_eq_left hC1, sub_neg_eq_add, zero_add]

/-- **A stable operator is invertible.** If `exp (t • A) → 0` as `t → ∞`, then `A` is
invertible. -/
theorem isInvertible_of_tendsto_exp_smul {A : X →L[ℝ] X}
    (hA : Tendsto (fun t : ℝ ↦ exp (t • A)) atTop (𝓝 0)) : A.IsInvertible := by
  obtain ⟨C, γ, -, hγ, hCγ⟩ := (isCompact_singleton (x := A)).exists_norm_exp_smul_le
    continuousOn_id (by simpa using hA)
  exact isInvertible_of_norm_exp_smul_le hγ fun t ht ↦ by simpa using hCγ A rfl t ht

end ContinuousLinearMap

end
