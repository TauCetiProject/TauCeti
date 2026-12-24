/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The maximal accretive operator of an accretive form

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Hilbert space `V`
into an inner-product space `H`, which need not be complete, and `q` a bounded sesquilinear form on
`V`, not assumed Hermitian, with **Gårding's inequality**
`c * ‖u‖ ^ 2 ≤ re (q u u) + ω * ‖j u‖ ^ 2`, `0 < c`.

An operator `A` in `H` is maximal accretive if `0 ≤ re ⟪A x, x⟫_𝕜` on its domain and `A + 1` maps
its domain onto `H`. It is represented by `q` if every `x` in its domain is `j u` for some `u : V`
with `q u v = ⟪A x, j v⟫_𝕜` for all `v : V`. The model of the main proof is the Hermitian case,
`ContinuousLinearMap.existsUnique_selfAdjoint_of_closed_form`.

## Main results

* `ContinuousLinearMap.surjective_closedFormOperator_add_smul`: if `γ * ‖j u‖ ^ 2 ≤ re (q u u)`,
  then `closedFormOperator + z` is onto for every `z` with `-γ < re z`.
* `ContinuousLinearMap.existsUnique_maximalAccretive_of_closed_form`: if `0 ≤ re (q u u)`, exactly
  one maximal accretive operator is represented by `q` (Kato's first representation theorem).

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, Theorem 2.1.
-/

public section

namespace ContinuousLinearMap

open scoped InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Surjectivity on a half-plane.** Let `V` be a Hilbert space, `j` injective with dense range,
and let `q` satisfy Gårding's inequality and `γ * ‖j u‖ ^ 2 ≤ re (q u u)`. Then
`closedFormOperator + z` maps its domain onto `H` for every `z` with `-γ < re z`. -/
theorem surjective_closedFormOperator_add_smul (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) {z : 𝕜} {ω γ c : ℝ} (hc : 0 < c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2)
    (hγ : ∀ u, γ * ‖j u‖ ^ 2 ≤ RCLike.re (q u u)) (hz : -γ < RCLike.re z) :
    Function.Surjective fun x : (closedFormOperator j hj hdense q).domain =>
      closedFormOperator j hj hdense q x + z • (x : H) :=
  (LinearPMap.surjective_neg_smul_sub_iff_surjective_add_smul _ z).1
    (isResolventAt_closedFormOperator_neg j hj hdense q
      (isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re j hc hcoercive hγ
        hz)).smul_sub_surjective

/-- **Kato's first representation theorem for accretive forms.** Let `V` be a Hilbert space, `j`
injective with dense range, and `q` accretive, `0 ≤ re (q u u)`, with Gårding's inequality. Then
exactly one partial linear operator `A` in `H` is maximal accretive (`0 ≤ re ⟪A x, x⟫_𝕜` on its
domain, and `x ↦ A x + x` maps the domain onto `H`) and represented by `q` (every `x` in the domain
is `j u` for some `u` with `q u v = ⟪A x, j v⟫_𝕜` for all `v`). It is `closedFormOperator`. -/
theorem existsUnique_maximalAccretive_of_closed_form (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (q : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hq : ∀ u, 0 ≤ RCLike.re (q u u))
    {ω c : ℝ} (hc : 0 < c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re (q u u) + ω * ‖j u‖ ^ 2) :
    ∃! A : H →ₗ.[𝕜] H, (∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜) ∧
      (Function.Surjective fun x : A.domain => A x + (x : H)) ∧
        ∀ x : A.domain, ∃ u : V, j u = (x : H) ∧ ∀ v : V, q u v = ⟪A x, j v⟫_𝕜 := by
  have hq₀ : ∀ u, 0 * ‖j u‖ ^ 2 ≤ RCLike.re (q u u) := by simpa only [zero_mul] using hq
  have hz : -(0 : ℝ) < RCLike.re (1 : 𝕜) := by simp
  have hunit :=
    isUnit_continuousLinearMapOfBilin_scalarShiftedForm_of_neg_lt_re j hc hcoercive hq₀ hz
  refine ⟨closedFormOperator j hj hdense q,
    ⟨re_inner_closedFormOperator_nonneg j hj hdense q hq, ?_,
      (le_closedFormOperator_iff j hj hdense q).1 le_rfl⟩, ?_⟩
  · simpa only [one_smul] using
      surjective_closedFormOperator_add_smul j hj hdense q hc hcoercive hq₀ hz
  rintro A ⟨-, hsurj, hrep⟩
  -- `A` restricts the represented operator `B`; `A + 1` is onto and `B + 1` is injective.
  exact LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective
    ((le_closedFormOperator_iff j hj hdense q).2 hrep)
    ((A.surjective_neg_smul_sub_iff_surjective_add_smul (1 : 𝕜)).2
      (by simpa only [one_smul] using hsurj))
    (isResolventAt_closedFormOperator_neg j hj hdense q hunit).smul_sub_injective

end ContinuousLinearMap
