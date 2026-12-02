/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Well-posedness of linear problems: the Banach–Nečas–Babuška theorem

A bounded bilinear form `a` on a pair of normed spaces `V × W` is bundled as
`A : V →L[𝕜] StrongDual 𝕜 W`, so that `A v w = a(v, w)`. The linear problem with data
`ℓ ∈ W⋆` asks for `u ∈ V` with `a(u, w) = ℓ(w)` for every `w`, that is `A u = ℓ`. It is
well-posed for every `ℓ` exactly when `A` is bijective.

The *inf-sup condition* with constant `α > 0` is `α ‖v‖ ≤ ‖A v‖` for every `v`: since `‖A v‖` is
the supremum of `|a(v, w)| / ‖w‖`, this is `α ≤ inf_v sup_w |a(v, w)| / (‖v‖ ‖w‖)`. Constants are
kept explicit, so no infimum or supremum of a ratio appears in the statements.

## Main results

* `ContinuousLinearMap.bijective_iff_infSup`: the **Banach–Nečas–Babuška theorem**. For `V`
  complete and `W` reflexive, `A` is bijective if and only if it satisfies the inf-sup condition
  with some `α > 0` and `a(v, w) = 0` for all `v` forces `w = 0`.
* `ContinuousLinearMap.norm_le_of_infSup`: the a priori bound `‖u‖ ≤ ‖ℓ‖ / α` for a solution of
  `A u = ℓ`.
* `ContinuousLinearMap.infSup_of_coercive`: a coercive real form, `α ‖v‖ ^ 2 ≤ a(v, v)`, satisfies
  both conditions of the theorem with the same constant `α`. The underlying estimate is
  `ContinuousLinearMap.mul_norm_le_norm_of_mul_sq_le`: `α ‖v‖ ^ 2 ≤ f v` gives `α ‖v‖ ≤ ‖f‖`.
* `ContinuousLinearMap.bijective_of_coercive`: the **Lax–Milgram lemma** on a reflexive space, the
  combination of the two previous results. Unlike Mathlib's
  `IsCoercive.continuousLinearEquivOfBilin` it needs no inner product, only reflexivity.

The surjectivity half of the theorem combines two facts: the inf-sup condition on the complete
space `V` makes the range of `A` closed, and the second condition with reflexivity of `W` makes
the transpose of `A` injective, so the range is dense
(`ContinuousLinearMap.injective_precomp_iff_denseRange`). The other half is the open mapping
theorem and Hahn–Banach.

## References

* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021: Theorem 25.9 (the Banach–Nečas–Babuška theorem and the a priori bound)
  and Lemma 25.2 (the Lax–Milgram lemma).
-/

public section

open Function NormedSpace

namespace ContinuousLinearMap

section RCLike

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- **The Banach–Nečas–Babuška theorem.** Let `V` be a Banach space and `W` a reflexive space.
A bounded bilinear form `A : V →L[𝕜] W⋆` is bijective onto `W⋆` if and only if it satisfies
the inf-sup condition `α ‖v‖ ≤ ‖A v‖` with some `α > 0` and `A v w = 0` for every `v` forces
`w = 0`. Reflexivity of `W` is used only for the reverse implication. -/
theorem bijective_iff_infSup [CompleteSpace V] (A : V →L[𝕜] StrongDual 𝕜 W)
    (hW : Surjective (inclusionInDoubleDual 𝕜 W)) :
    Bijective A ↔ (∃ α > 0, ∀ v, α * ‖v‖ ≤ ‖A v‖) ∧ ∀ w, (∀ v, A v w = 0) → w = 0 := by
  constructor
  · -- The open mapping theorem bounds the inverse; Hahn–Banach separates the points of `W`.
    intro hA
    refine ⟨antilipschitzWith_iff_exists_mul_le_norm.1 <|
      A.antilipschitz_of_injective_of_isClosed_range hA.1
        (by rw [hA.2.range_eq]; exact isClosed_univ), fun w hw ↦ ?_⟩
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ ?_
    obtain ⟨v, rfl⟩ := hA.2 f
    exact hw v
  · rintro ⟨hinf, hker⟩
    obtain ⟨K, hK⟩ := antilipschitzWith_iff_exists_mul_le_norm.2 hinf
    refine ⟨hK.injective, ?_⟩
    -- The range is closed by the inf-sup condition, and dense because the transpose of `A`
    -- is injective: a functional on `W⋆` killing the range is evaluation at some `w`, and
    -- `A v w = 0` for every `v` forces `w = 0`.
    have hdense : DenseRange A := by
      refine (injective_precomp_iff_denseRange A).1 <|
        (injective_iff_map_eq_zero _).2 fun Φ hΦ ↦ ?_
      obtain ⟨w, rfl⟩ := hW Φ
      rw [hker w fun v ↦ by simpa using congr($hΦ v), map_zero]
    rw [← Set.range_eq_univ, ← (hK.isClosed_range A.uniformContinuous).closure_eq,
      hdense.closure_range]

/-- **A priori bound.** Under the inf-sup condition with constant `α > 0`, a solution of
`A u = ℓ` satisfies `‖u‖ ≤ ‖ℓ‖ / α`. -/
theorem norm_le_of_infSup (A : V →L[𝕜] StrongDual 𝕜 W) {α : ℝ} (hα : 0 < α)
    (hA : ∀ v, α * ‖v‖ ≤ ‖A v‖) {u : V} {ℓ : StrongDual 𝕜 W} (hu : A u = ℓ) :
    ‖u‖ ≤ ‖ℓ‖ / α := by
  rw [le_div_iff₀' hα, ← hu]
  exact hA u

end RCLike

section Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A functional `f` with `α ‖v‖ ^ 2 ≤ f v` has `α ‖v‖ ≤ ‖f‖`. -/
theorem mul_norm_le_norm_of_mul_sq_le {α : ℝ} {f : StrongDual ℝ V} {v : V}
    (h : α * ‖v‖ ^ 2 ≤ f v) : α * ‖v‖ ≤ ‖f‖ := by
  rcases (norm_nonneg v).eq_or_lt' with hv | hv
  · rw [hv, mul_zero]
    exact norm_nonneg f
  · refine le_of_mul_le_mul_right ?_ hv
    calc α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
      _ ≤ ‖f v‖ := h.trans (Real.le_norm_self _)
      _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v

/-- **Coercive forms satisfy the inf-sup conditions.** A real form with
`α ‖v‖ ^ 2 ≤ B v v` and `α > 0` satisfies the inf-sup condition with constant `α`, and
`B v w = 0` for every `v` forces `w = 0`: these are the two conditions of
`ContinuousLinearMap.bijective_iff_infSup`. -/
theorem infSup_of_coercive (B : V →L[ℝ] StrongDual ℝ V) {α : ℝ} (hα : 0 < α)
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    (∀ v, α * ‖v‖ ≤ ‖B v‖) ∧ ∀ w, (∀ v, B v w = 0) → w = 0 := by
  refine ⟨fun v ↦ mul_norm_le_norm_of_mul_sq_le (hB v), fun w hw ↦ ?_⟩
  have h := hB w
  rw [hw w] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 <|
    le_antisymm (nonpos_of_mul_nonpos_right h hα) (sq_nonneg _))

/-- **The Lax–Milgram lemma.** On a reflexive real normed space `V`, a bounded coercive form
`α ‖v‖ ^ 2 ≤ B v v` with `α > 0` is a bijection `V → V⋆`: for every `ℓ ∈ V⋆` there is exactly
one `u` with `B u v = ℓ v` for all `v`. Completeness of `V` follows from reflexivity. -/
theorem bijective_of_coercive (B : V →L[ℝ] StrongDual ℝ V)
    (hV : Surjective (inclusionInDoubleDual ℝ V)) {α : ℝ} (hα : 0 < α)
    (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) : Bijective B :=
  have : CompleteSpace V := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hV
  have h := B.infSup_of_coercive hα hB
  (B.bijective_iff_infSup hV).2 ⟨⟨α, hα, h.1⟩, h.2⟩

end Real

end ContinuousLinearMap
