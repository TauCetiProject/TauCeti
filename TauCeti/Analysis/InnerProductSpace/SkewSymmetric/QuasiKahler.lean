/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# The quasi-Kähler identity in a real inner product space

Let `J` be a skew-symmetric map of a real inner product space with `J (J v) = -v`, and let `A` be
a family of maps anticommuting with `J`, `A a (J b) = -J (A a b)`, whose trilinear form
`T(a, b, c) = ⟪A a b, c⟫` has vanishing cyclic sums. Then `A (J a) (J b) = -A a b`. For
`A a = ∇_a J`, the covariant derivative of an orthogonal almost complex structure, the
anticommutation comes from `J² = -1` and the cyclic identity from the closedness of the Kähler
form; the conclusion is then the defining identity of the quasi-Kähler class of almost Hermitian
structures (`CovariantDerivative.IsMetricCompatible.hom_apply_apply_eq_neg_of_mextDeriv_eq_zero`).

The proof: since `J` is skew-symmetric with `J² = -1`, `T(a, J b, J c) = -T(a, b, c)`. Adding the
cyclic identity at `(J a, J b, c)` to the one at `(a, b, c)` shows that
`S(a, b, c) = T(a, b, c) + T(J a, J b, c)` satisfies `S(a, b, c) = -S(b, c, a)`, and applying this
three times gives `S = 0`.

## Main results

* `TauCeti.apply_apply_eq_neg_of_skew_of_sq_neg_id_of_cyclic`: `A (J a) (J b) = -A a b`.

## References

* A. Gray and L. M. Hervella, *The sixteen classes of almost Hermitian manifolds and their linear
  invariants*, Ann. Mat. Pura Appl. 123 (1980), 35–58.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The quasi-Kähler identity, pointwise.** Let `J` be a skew-symmetric map of a real inner
product space with `J (J v) = -v`, and let `A` be a family of maps anticommuting with `J`,
`A a (J b) = -J (A a b)`, whose trilinear form `⟪A a b, c⟫` has vanishing cyclic sums. Then
`A (J a) (J b) = -A a b`. -/
theorem apply_apply_eq_neg_of_skew_of_sq_neg_id_of_cyclic {J : E → E}
    (hJ : ∀ v w, ⟪J v, w⟫_ℝ = -⟪v, J w⟫_ℝ) (hJ₂ : ∀ v, J (J v) = -v) {A : E → E → E}
    (hA : ∀ a b, A a (J b) = -J (A a b))
    (hcyc : ∀ a b c, ⟪A a b, c⟫_ℝ + ⟪A b c, a⟫_ℝ + ⟪A c a, b⟫_ℝ = 0) (a b : E) :
    A (J a) (J b) = -A a b := by
  -- `J` moves from the second slot of `T(a, b, c) = ⟪A a b, c⟫` to the third.
  have h₁ (x y z : E) : ⟪A x (J y), z⟫_ℝ = ⟪A x y, J z⟫_ℝ := by
    rw [hA, inner_neg_left, hJ, neg_neg]
  have h₂ (x y z : E) : ⟪A x (J y), J z⟫_ℝ = -⟪A x y, z⟫_ℝ := by
    rw [h₁, hJ₂, inner_neg_right]
  -- `S(x, y, z) = T(x, y, z) + T(J x, J y, z)` satisfies `S(x, y, z) = -S(y, z, x)`.
  have hS (x y z : E) :
      (⟪A x y, z⟫_ℝ + ⟪A (J x) (J y), z⟫_ℝ) + (⟪A y z, x⟫_ℝ + ⟪A (J y) (J z), x⟫_ℝ) = 0 := by
    have c₁ := hcyc x y z
    have c₂ := hcyc (J x) (J y) z
    rw [h₂, ← h₁] at c₂
    linarith
  refine ext_inner_right ℝ fun c ↦ ?_
  have e₁ := hS a b c
  have e₂ := hS b c a
  have e₃ := hS c a b
  rw [inner_neg_left]
  linarith

end TauCeti
