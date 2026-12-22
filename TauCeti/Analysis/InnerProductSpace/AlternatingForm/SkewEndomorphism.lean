/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Topology
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# A two-form and its metric-dual endomorphism

Let `W` be a real inner product space, `ψ` a two-form on `W` and `L` an endomorphism of `W` with
`ψ(p, q) = ⟪L p, q⟫`. Since `ψ` is alternating, `L` is skew-adjoint. For a skew-adjoint `J`, the
Hermitian part `-(J L + L J) / 2` of `L` is read off `ψ` along `J`:
`-⟪(J L + L J) u, u⟫ / 2 = ψ(u, J u)`. On an almost Hermitian manifold, with `ψ` a curvature
form and `J` the almost complex structure, this is the Hermitian part of the curvature.

## Main results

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

end ContinuousAlternatingMap
