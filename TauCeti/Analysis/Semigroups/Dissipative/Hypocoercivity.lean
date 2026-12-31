/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AuxiliaryOperator.Hypocoercivity
public import TauCeti.Analysis.Semigroups.Dissipative.LyapunovForm

/-!
# The hypocoercivity theorem of Dolbeault, Mouhot and Schmeiser

Let `T` be a strongly continuous semigroup on a real Hilbert space whose generator is `L = S - A` on
a core, with `S` symmetric and `A` antisymmetric. If `S` is coercive only on the orthogonal
complement of its kernel `K`, then `T` need not contract at a definite rate. Suppose that `A` moves
vectors out of `K` at a definite rate, in the sense of `LinearPMap.HypocoercivityHypotheses`. If all
these rates are positive, then `T` decays exponentially: `‖T t‖ ≤ C * exp (-κ t)` with explicit
constants `κ > 0` and `C > 1`.

The proof applies the Lyapunov lemma
`TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_form_dissipation` to the quadratic
form `‖x‖ ^ 2 / 2 + ε ⟪B x, x⟫` of the operator `1 / 2 + ε B`, for the auxiliary operator `B` of
`A ∘ P`, where `P` is the orthogonal projection onto `K`. The dissipation of this form is
`LinearPMap.HypocoercivityHypotheses.dissipation_ge`.

The theorem mentions no equilibrium state. For an evolution that conserves mass it is applied on the
subspace of vectors of mean zero.

## Main results

* `LinearPMap.HypocoercivityHypotheses.hasGrowthBound`: the growth bound
  `(-(ε μ / (2 (1 + ε))), √((1 + ε) / (1 - ε)))`, for `0 < ΛM`, `μ = ΛM / (1 + ΛM)` and every weight
  `0 ≤ ε ≤ admissibleWeight Λm ΛM (c₁ + c₂)` with `ε < 1`.

## References

* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, Theorem 2.
* M. Grothaus, P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556, Theorem 2.18.
-/

public section

open TauCeti.Semigroups
open scoped InnerProductSpace

namespace LinearPMap.HypocoercivityHypotheses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : StronglyContinuousSemigroup H} {S A : H →ₗ.[ℝ] H} {K : Submodule ℝ H}
  [K.HasOrthogonalProjection] {D : Submodule ℝ H} {B : H →L[ℝ] H} {Λm ΛM c₁ c₂ : ℝ}

/-- **Abstract hypocoercivity theorem** (Dolbeault, Mouhot and Schmeiser). Let the generator of the
semigroup `T` satisfy `LinearPMap.HypocoercivityHypotheses` with `0 < ΛM`, and let
`0 ≤ ε ≤ admissibleWeight Λm ΛM (c₁ + c₂)` with `ε < 1`. Then, for `μ = ΛM / (1 + ΛM)` and `t ≥ 0`,

`‖T t‖ ≤ √((1 + ε) / (1 - ε)) * exp (-(ε μ / (2 (1 + ε))) * t)`.

For `0 < Λm` and `0 ≤ c₁ + c₂` there are weights `ε > 0`, by `admissibleWeight_pos`, and the rate is
then positive. -/
theorem hasGrowthBound (hyp : T.generator.HypocoercivityHypotheses S A K D B Λm ΛM c₁ c₂)
    (hΛM : 0 < ΛM) {ε : ℝ} (hε : 0 ≤ ε) (hε₀ : ε ≤ admissibleWeight Λm ΛM (c₁ + c₂)) (hε₁ : ε < 1) :
    T.HasGrowthBound (-(ε * (ΛM / (1 + ΛM)) / (2 * (1 + ε)))) √((1 + ε) / (1 - ε)) := by
  -- The quadratic form of `M = 1 / 2 + ε B` is comparable to `‖x‖ ^ 2`, since `‖B‖ ≤ 1 / 2`.
  let M : H →L[ℝ] H := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H + ε • B
  have hM (x y : H) : ⟪M x, y⟫_ℝ = 1 / 2 * ⟪x, y⟫_ℝ + ε * ⟪B x, y⟫_ℝ := by
    simp [M, inner_add_left, real_inner_smul_left]
  have hBx (x : H) : |⟪B x, x⟫_ℝ| ≤ ‖x‖ ^ 2 / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [hyp.isAuxiliaryOperator.norm_apply_le x, norm_nonneg x]
  have hup (x : H) : ⟪M x, x⟫_ℝ ≤ (1 + ε) / 2 * ‖x‖ ^ 2 := by
    rw [hM, real_inner_self_eq_norm_sq]
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 (hBx x)).2 hε]
  have hlow (x : H) : (1 - ε) / 2 * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ := by
    rw [hM, real_inner_self_eq_norm_sq]
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 (hBx x)).1 hε]
  have h := StronglyContinuousSemigroup.hasGrowthBound_of_form_dissipation (T := T) (M := M)
    (lam := ε * (ΛM / (1 + ΛM)) / (2 * (1 + ε))) (by linarith) (by linarith) hlow hup fun x ↦ ?_
  · rwa [div_div_div_cancel_right₀ two_ne_zero] at h
  · have hd := hyp.dissipation_ge hΛM hε hε₀ x
    simp only [RCLike.re_to_real] at hd
    have hrate : 2 * (ε * (ΛM / (1 + ΛM)) / (2 * (1 + ε))) * ⟪M x, (x : H)⟫_ℝ ≤
        ε * (ΛM / (1 + ΛM)) / 2 * ‖(x : H)‖ ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (hup x) (by positivity)).trans_eq ?_
      field_simp
    rw [hM, hM, real_inner_comm (T.generator x) (x : H)]
    linarith

end LinearPMap.HypocoercivityHypotheses
