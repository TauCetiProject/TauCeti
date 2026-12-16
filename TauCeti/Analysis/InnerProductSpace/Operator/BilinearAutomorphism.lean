/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.Normed.Algebra.Derivation.Exponential

/-!
# Unitary operators preserving a bilinear map

Let `E` be a complete inner product space over `𝕜 = ℝ` or `ℂ`, `β : E × E → E` a continuous
bilinear map and `Θ` a bounded operator on `E`. The unitary operators `T` on `E` that preserve `β`,
`T (β x y) = β (T x) (T y)`, and commute with `Θ` form a closed set, compact when `E` is
finite-dimensional. For a skew-adjoint operator `D` satisfying the Leibniz rule
`D (β x y) = β (D x) y + β x (D y)` and commuting with `Θ`, the exponential `exp D` is such an
operator, so left multiplication by `exp D` maps this set into itself.

For the bracket `β` of a real Lie algebra with a Cartan involution `Θ`, made an inner product
space by the twisted Killing form, these are the automorphisms of the Lie algebra that commute
with `Θ` and preserve the twisted Killing form; the `exp D` are the inner automorphisms
`exp (ad X)` for `X` fixed by `Θ`.

## Main results

* `ContinuousLinearMap.isCompact_setOf_mem_unitary_map_apply_apply_commute`: on a
  finite-dimensional space, the unitary operators preserving `β` and commuting with `Θ` form a
  compact set.
* `ContinuousLinearMap.exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute`: that set is stable
  under left multiplication by `exp D` for a skew-adjoint `D` satisfying the Leibniz rule for `β`
  and commuting with `Θ`.
-/

public section

open NormedSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **The unitary operators preserving a bilinear map form a compact set.** On a
finite-dimensional inner product space, the unitary operators `T` with
`T (β x y) = β (T x) (T y)` for all `x`, `y` that commute with `Θ` form a compact set. -/
theorem isCompact_setOf_mem_unitary_map_apply_apply_commute [FiniteDimensional 𝕜 E]
    (β : E →L[𝕜] E →L[𝕜] E) (Θ : E →L[𝕜] E) :
    IsCompact {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧ Commute Θ T} := by
  have := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  have hβ : IsClosed {T : E →L[𝕜] E | ∀ x y, T (β x y) = β (T x) (T y)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop)
      (β.continuous₂.comp ((apply 𝕜 E x).continuous.prodMk (apply 𝕜 E y).continuous))
  have hΘ : IsClosed {T : E →L[𝕜] E | Θ * T = T * Θ} := isClosed_eq (by fun_prop) (by fun_prop)
  exact CStarRing.isCompact_unitary.inter_right (hβ.inter hΘ)

/-- **Exponentials of skew-adjoint derivations preserve the unitary operators preserving a
bilinear map.** If `D` is skew-adjoint, satisfies `D (β x y) = β (D x) y + β x (D y)` and commutes
with `Θ`, then left multiplication by `exp D` maps the unitary operators preserving `β` and
commuting with `Θ` into themselves. -/
theorem exp_mul_mem_setOf_mem_unitary_map_apply_apply_commute (β : E →L[𝕜] E →L[𝕜] E)
    {Θ D T : E →L[𝕜] E} (hD : D ∈ skewAdjoint (E →L[𝕜] E))
    (hDβ : ∀ x y, D (β x y) = β (D x) y + β x (D y)) (hDΘ : Commute Θ D)
    (hT : T ∈ {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧
      Commute Θ T}) :
    exp D * T ∈ {T | T ∈ unitary (E →L[𝕜] E) ∧ (∀ x y, T (β x y) = β (T x) (T y)) ∧
      Commute Θ T} := by
  let _ : NormedAlgebra ℚ (E →L[𝕜] E) := .restrictScalars ℚ 𝕜 (E →L[𝕜] E)
  refine ⟨mul_mem (exp_mem_unitary_of_mem_skewAdjoint hD) hT.1, fun x y ↦ ?_,
    hDΘ.exp_right.mul_right hT.2.2⟩
  simp only [mul_apply_eq_comp, hT.2.1, β.exp_apply_apply_of_leibniz hDβ]

end ContinuousLinearMap
