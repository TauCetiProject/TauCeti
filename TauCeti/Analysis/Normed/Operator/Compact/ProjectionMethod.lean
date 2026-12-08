/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
public import TauCeti.Analysis.Normed.Operator.ProjectionMethod

/-!
# Projection methods for compact operators

Let `K` be a compact operator on a Banach space with `λ • 1 - K` invertible, and let `Pₙ` be
bounded projections converging pointwise to the identity. Then `‖K - Pₙ K‖ → 0`, because
pointwise convergence is uniform on the relatively compact image of the unit ball, and the
projection method for the second-kind equation `(λ • 1 - K) x = y` converges: eventually
`λ • 1 - Pₙ K` is invertible with uniformly bounded inverses, and the error of the projection
solution is comparable to `‖x - Pₙ x‖`.

## Main results

* `IsCompactOperator.exists_projection_secondKind_bounds`: the convergence theorem for projection
  methods with a compact operator and pointwise convergent projections.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, Theorem 13.10, p. 246.
* K. E. Atkinson, *The Numerical Solution of Integral Equations of the Second Kind*, Cambridge
  University Press, 1997, Lemma 3.1.2, and Theorem 3.1.1, p. 55.
-/

public section

namespace IsCompactOperator

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Projection methods for compact operators.** On a Banach space, let `K` be compact with
`λ • 1 - K` invertible, and let `Pₙ` be bounded projections converging pointwise to the
identity. Then `‖K - Pₙ K‖ → 0`, so eventually `λ • 1 - Pₙ K` is invertible with uniformly
bounded inverses, and for every solution of `(λ • 1 - K) x = y` the projection solution
`xₙ = (λ • 1 - Pₙ K)⁻¹ (Pₙ y)` lies in the range of `Pₙ`, satisfies
`x - xₙ = λ (λ • 1 - Pₙ K)⁻¹ (x - Pₙ x)`, and
`‖λ‖ / ‖λ • 1 - Pₙ K‖ * ‖x - Pₙ x‖ ≤ ‖x - xₙ‖ ≤ ‖λ‖ * ‖(λ • 1 - Pₙ K)⁻¹‖ * ‖x - Pₙ x‖`. -/
theorem exists_projection_secondKind_bounds [CompleteSpace X] {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {P : ℕ → X →L[𝕜] X} (hproj : ∀ n, P n ∘L P n = P n)
    (hP : ∀ x, Filter.Tendsto (fun n ↦ P n x) Filter.atTop (nhds x)) {lam : 𝕜}
    (hunit : IsUnit (lam • 1 - K)) :
    ∃ C : ℝ, ∀ᶠ n in Filter.atTop, IsUnit (lam • 1 - P n ∘L K) ∧
      ‖Ring.inverse (lam • 1 - P n ∘L K)‖ ≤ C ∧
      ∀ x y : X, (lam • 1 - K) x = y →
        P n (Ring.inverse (lam • 1 - P n ∘L K) (P n y)) =
            Ring.inverse (lam • 1 - P n ∘L K) (P n y) ∧
          x - Ring.inverse (lam • 1 - P n ∘L K) (P n y) =
            lam • Ring.inverse (lam • 1 - P n ∘L K) (x - P n x) ∧
          ‖lam‖ / ‖lam • 1 - P n ∘L K‖ * ‖x - P n x‖ ≤
            ‖x - Ring.inverse (lam • 1 - P n ∘L K) (P n y)‖ ∧
          ‖x - Ring.inverse (lam • 1 - P n ∘L K) (P n y)‖ ≤
            ‖lam‖ * ‖Ring.inverse (lam • 1 - P n ∘L K)‖ * ‖x - P n x‖ := by
  refine TauCeti.exists_projection_secondKind_bounds hproj ?_ hunit
  have h := hK.tendsto_norm_sub_comp (L := P) (L₀ := 1) hP
  refine h.congr fun n ↦ ?_
  rw [← norm_neg, ContinuousLinearMap.sub_comp, neg_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]

end IsCompactOperator
