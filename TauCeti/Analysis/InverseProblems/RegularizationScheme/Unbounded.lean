/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InverseProblems.RegularizationScheme
import Mathlib.Topology.MetricSpace.Antilipschitz
import TauCeti.Analysis.InnerProductSpace.Projection.LinearMap

/-!
# Unboundedness of regularization schemes and Bakushinskii's theorem

For a bounded operator `K : X →L[𝕜] Y` between inner product spaces whose range is not closed,
the generalized inverse `K†` is unbounded, and every regularization scheme reflects this: the
norms `‖R a‖` tend to infinity along the filter of parameters. Bakushinskii's theorem says that a
regular parameter choice `α(yᵟ)` that ignores the noise level `δ` exists only when `K†` is
bounded, that is, when the range of `K` is closed; so for ill-posed problems a regular choice must
use `δ`.

Both results rest on one criterion: for complete `X`, a bound `‖K† y‖ ≤ C ‖y‖` on the domain of
`K†` makes `K` bounded below on `(ker K)ᗮ`, and hence its range closed. Completeness of `Y` is not
needed.

## Main results

* `TauCeti.isClosed_range_of_forall_norm_generalizedInverse_le`: for complete `X`, if `K†` is
  bounded on its domain, the range of `K` is closed.
* `TauCeti.IsRegularizationScheme.tendsto_norm_atTop`: for complete `X`, if the range of `K` is
  not closed, every regularization scheme has `‖R a‖ → ∞`.
* `TauCeti.exists_norm_generalizedInverse_le_of_isRegularParameterChoice`: a regular parameter
  choice that does not use the noise level forces `K†` to be bounded on its domain.
* `TauCeti.isClosed_range_of_isRegularParameterChoice`: **Bakushinskii's theorem**; for complete
  `X` such a choice exists only when the range of `K` is closed.

## Implementation notes

Bakushinskii's theorem is proved from the regularity at the exact datum `0` alone: the choice
reconstructs exact data exactly, `R (α y) y = K† y` (take `yᵟ = y` at every noise level), and
regularity at `0` gives `‖K† z‖ < 1` for all `z` in the domain with `‖z‖ ≤ δ₀ / 2`; linearity
then bounds `K†`. Engl–Hanke–Neubauer argue with sequential continuity at every point of the
domain instead.

## References

* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  (3.9), p. 53, and Theorem 3.3, p. 52.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 15.6, p. 301.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {κ : Type*}
  {K : X →L[𝕜] Y} {R : κ → Y →L[𝕜] X} {l : Filter κ}

/-- **A bounded generalized inverse forces closed range.** For complete `X`, if
`‖K† y‖ ≤ C ‖y‖` for every `y` in the domain of `K†`, then the range of `K` is closed. -/
theorem isClosed_range_of_forall_norm_generalizedInverse_le [CompleteSpace X] {C : ℝ}
    (h : ∀ y : (generalizedInverse K).domain, ‖generalizedInverse K y‖ ≤ C * ‖(y : Y)‖) :
    IsClosed (Set.range K) := by
  set P := (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ
  have : CompleteSpace P := Submodule.isClosed_orthogonal _ |>.completeSpace_coe
  set T : P →L[𝕜] Y := K ∘L P.subtypeL
  have hrange : Set.range T = Set.range K := by
    refine subset_antisymm (by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨P.starProjection x, P.starProjection_apply_mem x⟩,
      K.apply_starProjection_orthogonal_ker x⟩
  have hbound (p : P) : ‖p‖ ≤ (Real.toNNReal C : ℝ) * ‖T p‖ := by
    have h1 := h ⟨K p, apply_mem_domain_generalizedInverse p.property⟩
    rw [generalizedInverse_apply_apply_of_mem_orthogonal_ker p.property] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  rw [← hrange]
  exact (T.antilipschitz_of_bound hbound).isClosed_range T.uniformContinuous

/-- **Regularization schemes are unbounded.** For complete `X`, if the range of `K` is not closed,
then every regularization scheme `R` for `K` along `l` has `‖R a‖ → ∞` along `l`. -/
theorem IsRegularizationScheme.tendsto_norm_atTop [CompleteSpace X]
    (hR : IsRegularizationScheme K R l) (hK : ¬ IsClosed (Set.range K)) :
    Tendsto (fun a ↦ ‖R a‖) l atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  by_contra hC
  rw [not_eventually] at hC
  refine hK (isClosed_range_of_forall_norm_generalizedInverse_le (C := C) fun y ↦ ?_)
  refine (isClosed_le continuous_norm continuous_const).mem_of_frequently_of_tendsto
    (hC.mono fun a ha ↦ ?_) (isRegularizationScheme_iff.1 hR y)
  exact ((R a).le_opNorm y).trans (mul_le_mul_of_nonneg_right (not_le.1 ha).le (norm_nonneg _))

/-- **A noise-free regular choice bounds `K†`.** If the parameter choice `α(yᵟ)` does not depend
on the noise level and is regular, then `K†` is bounded on its domain. -/
theorem exists_norm_generalizedInverse_le_of_isRegularParameterChoice (α : Y → κ)
    (h : IsRegularParameterChoice K R (fun _ yδ ↦ α yδ)) :
    ∃ C, ∀ y : (generalizedInverse K).domain, ‖generalizedInverse K y‖ ≤ C * ‖(y : Y)‖ := by
  rw [isRegularParameterChoice_iff] at h
  -- exact data are reconstructed exactly
  have hexact (y : (generalizedInverse K).domain) : R (α y) y = generalizedInverse K y := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ₀, hδ₀, hδ⟩ := h y ε hε
    rw [dist_eq_norm]
    exact (hδ (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀) y (by simpa using (half_pos hδ₀).le)).le
  -- at the exact datum `0`, small data have small reconstructions
  obtain ⟨δ₀, hδ₀, hδ⟩ := h 0 1 one_pos
  refine LinearMap.bound_of_ball_bound (half_pos hδ₀) 1 (generalizedInverse K).toFun
    fun z hz ↦ ?_
  have hz' : ‖(z : Y) - ((0 : (generalizedInverse K).domain) : Y)‖ ≤ δ₀ / 2 := by
    simpa using (mem_ball_zero_iff.1 hz).le
  have := hδ (δ₀ / 2) (half_pos hδ₀) (half_lt_self hδ₀) z hz'
  rw [show generalizedInverse K 0 = 0 from (generalizedInverse K).toFun.map_zero, sub_zero,
    hexact z] at this
  exact this.le

/-- **Bakushinskii's theorem.** For complete `X`, a regular parameter choice `α(yᵟ)` that does not
use the noise level exists only when the range of `K` is closed, that is, when `K†` is bounded on
its domain. -/
theorem isClosed_range_of_isRegularParameterChoice [CompleteSpace X] (α : Y → κ)
    (h : IsRegularParameterChoice K R (fun _ yδ ↦ α yδ)) :
    IsClosed (Set.range K) ∧
      ∃ C, ∀ y : (generalizedInverse K).domain, ‖generalizedInverse K y‖ ≤ C * ‖(y : Y)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_generalizedInverse_le_of_isRegularParameterChoice α h
  exact ⟨isClosed_range_of_forall_norm_generalizedInverse_le hC, C, hC⟩

end TauCeti
