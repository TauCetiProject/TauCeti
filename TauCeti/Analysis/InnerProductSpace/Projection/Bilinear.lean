/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.Normed.Operator.BilinFormSpace
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

/-!
# Bilinear maps and orthogonal projections

Let `U ≤ E` and `V ≤ F` be subspaces of inner product spaces, with orthogonal projections `P_U` and
`P_V`. This file estimates how much a sum `∑ d ∈ s, β d (P_U (x d)) (P_V (y d))` changes when the
subspaces increase, for continuous bilinear maps `β d` on `E × F` of norm at most `C`. If `U ≤ U'`
and `V ≤ V'`, the change is at most
`C * (√(∑ ‖x d - P_U (x d)‖²) * √(∑ ‖y d‖²) + √(∑ ‖x d‖²) * √(∑ ‖y d - P_V (y d)‖²))`, uniformly in
`U'` and `V'`. The maps `β d` may be semilinear in each variable, along isometric endomorphisms of
the scalars, so that the estimates apply to the complex inner product.

In the diagonal case `F = E`, `V = U` and `y = x`, when the vectors `x d` are the increments of a
path along a partition, the sums are weighted quadratic-variation sums of the path, with weights
`β d`. The estimate then controls the change of their finite-dimensional compressions, uniformly
over the weights of norm at most `1`.

## Main results

* `TauCeti.norm_sum_apply_starProjection_sub_le`: the change of a sum of values at projections when
  the subspaces increase, and `TauCeti.norm_sum_apply_self_starProjection_sub_le` for the diagonal
  values `β d (P_U (z d)) (P_U (z d))`.
* `TauCeti.norm_sum_apply_self_sub_apply_starProjection_le`: the comparison of the diagonal values
  with those at the projections.
* `Finset.norm_sum_evalL_starProjection_sub_le`: the same bound in the dual of the space of
  continuous bilinear forms.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, §26.

## Provenance

The estimates are adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne,
declaration `abs_sum_sub_apply_starProjection_le`. They are extended to vector-valued sesquilinear
maps of two variables over `ℝ` or `ℂ`, with a sharper bound.
-/

public section

namespace TauCeti

section Estimates

variable {𝕜 E F G κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {σ τ : 𝕜 →+* 𝕜} [RingHomIsometric σ] [RingHomIsometric τ] {s : Finset κ} {C : ℝ}

/-- **Increasing the subspaces in a sum of sesquilinear maps at orthogonal projections.** Let
`U ≤ U'` and `V ≤ V'`, and let `β d` be continuous sesquilinear maps of norm at most `C`: each is
semilinear in both variables, along isometric endomorphisms `σ` and `τ` of `𝕜`. Replacing the
projections of `x d` and `y d` onto `U` and `V` by those onto `U'` and `V'` changes the sum of the
`β d` by an amount controlled by the distances of the `x d` to `U` and of the `y d` to `V`,
uniformly in `U'` and `V'`. -/
theorem norm_sum_apply_starProjection_sub_le {β : κ → E →SL[σ] F →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) {U U' : Submodule 𝕜 E} {V V' : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [V'.HasOrthogonalProjection] (hU : U ≤ U') (hV : V ≤ V') (x : κ → E) (y : κ → F) :
    ‖∑ d ∈ s, (β d (U'.starProjection (x d)) (V'.starProjection (y d)) -
        β d (U.starProjection (x d)) (V.starProjection (y d)))‖ ≤
      C * (√(∑ d ∈ s, ‖x d - U.starProjection (x d)‖ ^ 2) * √(∑ d ∈ s, ‖y d‖ ^ 2) +
        √(∑ d ∈ s, ‖x d‖ ^ 2) * √(∑ d ∈ s, ‖y d - V.starProjection (y d)‖ ^ 2)) := by
  obtain rfl | ⟨d₀, hd₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hC : 0 ≤ C := (norm_nonneg (β d₀)).trans (hβ d₀ hd₀)
  calc _ ≤ ∑ d ∈ s, C * (‖x d - U.starProjection (x d)‖ * ‖y d‖ +
        ‖x d‖ * ‖y d - V.starProjection (y d)‖) := norm_sum_le_of_le _ fun d hd ↦ ?_
    _ = C * (∑ d ∈ s, ‖x d - U.starProjection (x d)‖ * ‖y d‖ +
        ∑ d ∈ s, ‖x d‖ * ‖y d - V.starProjection (y d)‖) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr <;> exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hsplit : β d (U'.starProjection (x d)) (V'.starProjection (y d)) -
      β d (U.starProjection (x d)) (V.starProjection (y d)) =
      β d (U'.starProjection (x d) - U.starProjection (x d)) (V'.starProjection (y d)) +
        β d (U.starProjection (x d)) (V'.starProjection (y d) - V.starProjection (y d)) := by
    rw [(β d).map_sub₂, map_sub]
    abel
  rw [hsplit, mul_add, ← mul_assoc, ← mul_assoc]
  exact norm_add_le_of_le
    ((β d).le_of_opNorm₂_le_of_le (hβ d hd)
      (Submodule.norm_starProjection_sub_starProjection_le hU _)
      (V'.norm_starProjection_apply_le _))
    ((β d).le_of_opNorm₂_le_of_le (hβ d hd) (U.norm_starProjection_apply_le _)
      (Submodule.norm_starProjection_sub_starProjection_le hV _))

/-- Increasing the subspace in a sum of diagonal values of sesquilinear maps at orthogonal
projections: the case `F = E`, `y = x` of `TauCeti.norm_sum_apply_starProjection_sub_le`. -/
theorem norm_sum_apply_self_starProjection_sub_le {β : κ → E →SL[σ] E →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) {U U' : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (β d (U'.starProjection (z d)) (U'.starProjection (z d)) -
        β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) :=
  (norm_sum_apply_starProjection_sub_le hβ hU hU z z).trans_eq (by ring)

/-- The error made in a sum of diagonal values of sesquilinear maps when the vectors are replaced by
their orthogonal projections onto a subspace. -/
theorem norm_sum_apply_self_sub_apply_starProjection_le {β : κ → E →SL[σ] E →SL[τ] G}
    (hβ : ∀ d ∈ s, ‖β d‖ ≤ C) (U : Submodule 𝕜 E) [U.HasOrthogonalProjection] (z : κ → E) :
    ‖∑ d ∈ s, (β d (z d) (z d) - β d (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  have h := norm_sum_apply_self_starProjection_sub_le hβ (le_top : U ≤ ⊤) z
  simp only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at h
  exact h

end Estimates

end TauCeti

section Dual

open TauCeti

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Increasing the subspace in a sum of evaluations of continuous bilinear forms at orthogonal
projections, measured in the dual norm. This is the bound of
`TauCeti.norm_sum_apply_self_starProjection_sub_le`, uniformly over the forms of norm at most
`1`. -/
theorem Finset.norm_sum_evalL_starProjection_sub_le (s : Finset κ) {U U' : Submodule ℝ E}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] (hU : U ≤ U') (z : κ → E) :
    ‖∑ d ∈ s, (BilinFormSpace₂.evalL (U'.starProjection (z d)) (U'.starProjection (z d)) -
        BilinFormSpace₂.evalL (U.starProjection (z d)) (U.starProjection (z d)))‖ ≤
      2 * (√(∑ d ∈ s, ‖z d‖ ^ 2) * √(∑ d ∈ s, ‖z d - U.starProjection (z d)‖ ^ 2)) := by
  simpa using norm_sum_apply_self_starProjection_sub_le
    (fun _ _ ↦ BilinFormSpace₂.norm_evalL_le_one) hU z

end Dual
