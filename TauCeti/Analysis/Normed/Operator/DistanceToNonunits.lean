/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Units

/-!
# The distance from an invertible operator to the non-invertible ones

Let `A` be an invertible bounded operator on a nonzero Banach space over `ℝ` or `ℂ`. The norms
of the operators `Δ` for which `A + Δ` is not invertible have greatest lower bound `‖A⁻¹‖⁻¹`
(`ContinuousLinearMap.isGLB_norm_of_not_isUnit_add`), a theorem of Gastinel and Kahan. In finite
dimension this greatest lower bound is a minimum
(`ContinuousLinearMap.isLeast_norm_of_not_isUnit_add`): some `Δ` of norm exactly `‖A⁻¹‖⁻¹`
makes `A + Δ` singular. Both statements also hold for `A` not invertible, where
`Ring.inverse A = 0` and the least norm is `0`.

Perturbations `Δ` of norm below `‖A⁻¹‖⁻¹` keep `A + Δ` invertible
(`NormedRing.inv_norm_inverse_le_norm_of_not_isUnit_add`). In the other direction, for every
nonzero `x` some operator `Δ` of norm `‖A x‖ / ‖x‖` satisfies `(A + Δ) x = 0`
(`ContinuousLinearMap.exists_norm_eq_and_add_apply_eq_zero`, from the Hahn–Banach theorem), and
the quotients `‖A x‖ / ‖x‖` come arbitrarily close to `‖A⁻¹‖⁻¹`.

## References

* J. W. Demmel, *On condition numbers and the distance to the nearest ill-posed problem*,
  Numer. Math. 51 (1987), 251–289, Theorem 1.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- For every nonzero `x`, some operator `Δ` of norm `‖A x‖ / ‖x‖` makes `x` a zero of
`A + Δ`. -/
theorem exists_norm_eq_and_add_apply_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (A : E →L[𝕜] F) {x : E} (hx : x ≠ 0) :
    ∃ Δ : E →L[𝕜] F, ‖Δ‖ = ‖A x‖ / ‖x‖ ∧ (A + Δ) x = 0 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector 𝕜 x hx'
  refine ⟨-((‖x‖⁻¹ : 𝕜) • g).smulRight (A x), ?_, ?_⟩
  · simp [norm_smulRight_apply, norm_smul, hg, div_eq_inv_mul]
  · have h1 : ((‖x‖ : 𝕜))⁻¹ * ‖x‖ = 1 := inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hx')
    simp [hgx, h1]

variable (A : E →L[𝕜] E)

/-- A perturbation `Δ` of an invertible operator `A` that makes `A + Δ` non-invertible has norm
at least `‖A⁻¹‖⁻¹`, and on a nonzero Banach space perturbations of norm arbitrarily close to
`‖A⁻¹‖⁻¹` do so (Gastinel and Kahan). For `A` not invertible, `Ring.inverse A = 0`
(`Ring.inverse_non_unit`) and the greatest lower bound `0` is the norm of `Δ = 0`. -/
theorem isGLB_norm_of_not_isUnit_add [CompleteSpace E] [Nontrivial E] :
    IsGLB ((‖·‖) '' {Δ : E →L[𝕜] E | ¬IsUnit (A + Δ)}) ‖Ring.inverse A‖⁻¹ := by
  by_cases hA : IsUnit A
  swap
  · rw [Ring.inverse_non_unit A hA, norm_zero, inv_zero]
    exact IsLeast.isGLB
      ⟨⟨0, by simpa using hA, norm_zero⟩, by rintro _ ⟨Δ, -, rfl⟩; exact norm_nonneg Δ⟩
  refine ⟨?_, fun b hlb ↦ le_of_not_gt fun hlt ↦ ?_⟩
  · rintro _ ⟨Δ, hΔ, rfl⟩
    exact NormedRing.inv_norm_inverse_le_norm_of_not_isUnit_add hA hΔ
  -- Pick `y` with `b⁻¹ ‖y‖ < ‖A⁻¹ y‖` and annihilate `x = A⁻¹ y` by a rank-one perturbation of
  -- norm `‖y‖ / ‖x‖ < b`.
  have hb : 0 < b := (inv_pos.2 (norm_pos_iff.2 hA.ringInverse.ne_zero)).trans hlt
  obtain ⟨y, hy, hby⟩ := (Ring.inverse A).exists_lt_apply_of_lt_opNorm
    ((inv_lt_comm₀ (norm_pos_iff.2 hA.ringInverse.ne_zero) hb).1 hlt)
  set x := Ring.inverse A y
  have hx : x ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hb).trans hby)
  obtain ⟨Δ, hΔ, hΔx⟩ := A.exists_norm_eq_and_add_apply_eq_zero hx
  have hnu : ¬IsUnit (A + Δ) := fun h ↦ hx <| by
    rw [← ringInverse_apply_apply h x, hΔx, map_zero]
  have hle := hlb (Set.mem_image_of_mem _ hnu)
  rw [hΔ, apply_ringInverse_apply hA, le_div_iff₀ (norm_pos_iff.2 hx)] at hle
  rw [inv_lt_iff_one_lt_mul₀ hb] at hby
  linarith

/-- In finite dimension, the greatest lower bound `‖A⁻¹‖⁻¹` of the norms of the perturbations
`Δ` of an operator `A` that make `A + Δ` non-invertible is attained. For `A` not invertible,
`Ring.inverse A = 0` (`Ring.inverse_non_unit`) and the least norm `0` is attained at `Δ = 0`. -/
theorem isLeast_norm_of_not_isUnit_add [FiniteDimensional 𝕜 E] [Nontrivial E] :
    IsLeast ((‖·‖) '' {Δ : E →L[𝕜] E | ¬IsUnit (A + Δ)}) ‖Ring.inverse A‖⁻¹ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.proper_rclike 𝕜 (E →L[𝕜] E)
  set S := {Δ : E →L[𝕜] E | ¬IsUnit (A + Δ)}
  -- `S` is a closed nonempty set (it contains `-A`), so some `Δ₀ ∈ S` is nearest to `0`.
  have hS : IsClosed S := nonunits.isClosed.preimage (continuous_const.add continuous_id)
  have hne : S.Nonempty := ⟨-A, by simp [S]⟩
  obtain ⟨Δ₀, hΔ₀, hd⟩ := hS.exists_infDist_eq_dist hne 0
  have hleast : IsLeast ((‖·‖) '' S) ‖Δ₀‖ := by
    refine ⟨Set.mem_image_of_mem _ hΔ₀, ?_⟩
    rintro _ ⟨Δ, hΔ, rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x := 0) hΔ
    rwa [hd, dist_zero_left, dist_zero_left] at h
  rwa [hleast.isGLB.unique A.isGLB_norm_of_not_isUnit_add] at hleast

end ContinuousLinearMap
