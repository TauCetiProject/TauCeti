/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# A two-form and its metric-dual endomorphism

Let `W` be a real inner product space, `ψ` a two-form on `W` and `L` an endomorphism of `W` with
`ψ(p, q) = ⟪L p, q⟫`. Since `ψ` is alternating, `L` is skew-adjoint. For a skew-adjoint `J`, the
Hermitian part `-(J L + L J) / 2` of `L` is read off `ψ` along `J`:
`-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`. On an almost Hermitian manifold, with `ψ` a curvature
form and `J` the almost complex structure, this is the Hermitian part of the curvature.

The canonical such `L` is the **skew endomorphism** `ψ.skewEndomorphism` of `ψ`: the inverse of
the metric `v ↦ ⟪v, ·⟫` composed with the flat map `p ↦ ψ(p, ·)`. On a complete space it is the
unique endomorphism with `ψ(p, q) = ⟪L p, q⟫`.

## Main results

* `ContinuousAlternatingMap.skewEndomorphism`: the endomorphism metric-dual to a two-form.
* `ContinuousAlternatingMap.inner_skewEndomorphism_apply`: `⟪ψ.skewEndomorphism u, w⟫ = ψ(u, w)`;
  `ContinuousAlternatingMap.inner_apply_skewEndomorphism` is the same in the right slot,
  `⟪u, ψ.skewEndomorphism w⟫ = ψ(w, u)`;
  `ContinuousAlternatingMap.eq_skewEndomorphism_iff` says it is the unique such endomorphism.
* `ContinuousAlternatingMap.inner_skewEndomorphism_apply_eq_neg_inner`: it is skew-adjoint.
* `ContinuousAlternatingMap.norm_skewEndomorphism_le`: a bound `|ψ(a, c)| ≤ C |a| |c|` bounds
  its operator norm by `C`.
* `ContinuousAlternatingMap.inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner`: the metric
  dual of a two-form is skew-adjoint.
* `ContinuousAlternatingMap.neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons`: for a
  skew-adjoint `J`, `-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`.
-/

public section

open scoped RealInnerProductSpace

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The metric dual of a two-form is skew-adjoint.** If `ψ(p, q) = ⟪L p, q⟫` for a two-form `ψ`
and an endomorphism `L`, then `⟪L u, w⟫ = -⟪u, L w⟫`. -/
theorem inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (u w : W) : ⟪L u, w⟫ = -⟪u, L w⟫ := by
  rw [← h, ψ.apply_vecCons_swap, h, real_inner_comm]

/-- **The Hermitian part of the metric dual of a two-form, read off along `J`.** If
`ψ(p, q) = ⟪L p, q⟫` for a two-form `ψ` and an endomorphism `L`, and `J` is skew-adjoint, then
`-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`. -/
theorem neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    {L J : W →L[ℝ] W} (h : ∀ p q, ψ ![p, q] = ⟪L p, q⟫) (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫)
    (u : W) : -⟪(J.comp L + L.comp J) u, u⟫ / 2 = ψ ![u, J u] := by
  have h₁ : ⟪J (L u), u⟫ = -ψ ![u, J u] := by rw [hJ, h, real_inner_comm]
  have h₂ : ⟪L (J u), u⟫ = -ψ ![u, J u] := by rw [← h, ψ.apply_vecCons_swap]
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left, h₁, h₂]
  ring

/-- **The skew endomorphism of a two-form**: the endomorphism `K` metric-dual to `ψ`,
`ψ(u, w) = ⟪K u, w⟫` (`ContinuousAlternatingMap.inner_skewEndomorphism_apply`). It is the inverse
of the metric `v ↦ ⟪v, ·⟫` composed with the flat map `u ↦ ψ(u, ·)`. -/
noncomputable def skewEndomorphism (ψ : W [⋀^Fin 2]→L[ℝ] ℝ) : W →L[ℝ] W :=
  (innerSL ℝ (E := W)).inverse ∘L flatL ℝ W ℝ ψ

/-- The skew endomorphism is the inverse of the metric composed with the flat map of `ψ`. -/
theorem skewEndomorphism_def (ψ : W [⋀^Fin 2]→L[ℝ] ℝ) :
    ψ.skewEndomorphism = (innerSL ℝ (E := W)).inverse ∘L flatL ℝ W ℝ ψ := by
  rw [skewEndomorphism]

/-- The skew endomorphism represents the two-form through the metric:
`⟪K u, w⟫ = ψ(u, w)`. -/
@[simp]
theorem inner_skewEndomorphism_apply [CompleteSpace W] (ψ : W [⋀^Fin 2]→L[ℝ] ℝ) (u w : W) :
    ⟪ψ.skewEndomorphism u, w⟫ = ψ ![u, w] := by
  rw [← innerSL_apply_apply ℝ, skewEndomorphism_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.IsInvertible.self_apply_inverse InnerProductSpace.isInvertible_innerSL,
    flatL_apply_apply]

/-- The skew endomorphism represents the two-form through the metric, in the right slot:
`⟪u, K w⟫ = ψ(w, u)`. -/
@[simp]
theorem inner_apply_skewEndomorphism [CompleteSpace W] (ψ : W [⋀^Fin 2]→L[ℝ] ℝ) (u w : W) :
    ⟪u, ψ.skewEndomorphism w⟫ = ψ ![w, u] := by
  rw [real_inner_comm, inner_skewEndomorphism_apply]

/-- The skew endomorphism is the unique endomorphism representing the two-form through the
metric: `L = K` exactly when `ψ(u, w) = ⟪L u, w⟫` for all `u` and `w`. -/
theorem eq_skewEndomorphism_iff [CompleteSpace W] {ψ : W [⋀^Fin 2]→L[ℝ] ℝ} {L : W →L[ℝ] W} :
    L = ψ.skewEndomorphism ↔ ∀ u w, ψ ![u, w] = ⟪L u, w⟫ := by
  refine ⟨fun h u w ↦ by rw [h, inner_skewEndomorphism_apply], fun h ↦ ?_⟩
  ext u
  exact ext_inner_right ℝ fun w ↦ by rw [inner_skewEndomorphism_apply, h]

/-- **The skew endomorphism is skew-adjoint**: `⟪K u, w⟫ = -⟪u, K w⟫`. -/
theorem inner_skewEndomorphism_apply_eq_neg_inner [CompleteSpace W] (ψ : W [⋀^Fin 2]→L[ℝ] ℝ)
    (u w : W) : ⟪ψ.skewEndomorphism u, w⟫ = -⟪u, ψ.skewEndomorphism w⟫ :=
  ψ.inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner
    (fun p q ↦ (ψ.inner_skewEndomorphism_apply p q).symm) u w

/-- **A bound on a two-form bounds its skew endomorphism.** If `|ψ(a, c)| ≤ C |a| |c|` with
`0 ≤ C`, then the operator norm of the skew endomorphism of `ψ` is at most `C`. -/
theorem norm_skewEndomorphism_le [CompleteSpace W] {ψ : W [⋀^Fin 2]→L[ℝ] ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ a c, |ψ ![a, c]| ≤ C * ‖a‖ * ‖c‖) : ‖ψ.skewEndomorphism‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun a ↦ ?_
  -- `|K a|² = ψ(a, K a) ≤ C |a| |K a|`.
  have h' : ‖ψ.skewEndomorphism a‖ * ‖ψ.skewEndomorphism a‖ ≤
      C * ‖a‖ * ‖ψ.skewEndomorphism a‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, inner_skewEndomorphism_apply]
    exact (le_abs_self _).trans (h _ _)
  rcases (norm_nonneg (ψ.skewEndomorphism a)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · exact le_of_mul_le_mul_right h' h0

end ContinuousAlternatingMap
