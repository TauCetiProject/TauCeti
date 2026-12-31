/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Small multiples of a polynomial

Over a nontrivially normed field, a polynomial and its derivative are bounded on every compact set.
So a nonzero constant multiple of the polynomial, which has the same zeros, is small there together
with its derivative.

## Main results

* `Polynomial.exists_ne_zero_forall_norm_eval_C_mul_le`: the small multiple.
-/

public section

namespace Polynomial

/-- **A small multiple of a polynomial.** For a polynomial `P` over a nontrivially normed field, a
compact set `K` and `ρ > 0`, there is a constant `t ≠ 0` such that `t P` and its derivative are
bounded by `ρ` on `K`. -/
theorem exists_ne_zero_forall_norm_eval_C_mul_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : Polynomial 𝕜) {K : Set 𝕜} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t : 𝕜, t ≠ 0 ∧ ∀ z ∈ K, ‖(C t * P).eval z‖ ≤ ρ ∧ ‖(C t * P).derivative.eval z‖ ≤ ρ := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn P.continuous.continuousOn
  obtain ⟨A', hA'⟩ := hK.exists_bound_of_continuousOn P.derivative.continuous.continuousOn
  have hB : 0 < max (max A A') 1 := lt_max_of_lt_right one_pos
  obtain ⟨t, ht0, ht⟩ := NormedField.exists_norm_lt 𝕜 (div_pos hρ hB)
  have key {q : 𝕜} (hq : ‖q‖ ≤ max (max A A') 1) : ‖t * q‖ ≤ ρ := by
    rw [norm_mul]
    exact (mul_le_mul ht.le hq (norm_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hB.ne')
  refine ⟨t, norm_pos_iff.1 ht0, fun z hz ↦ ?_⟩
  simp only [derivative_C_mul, eval_C_mul]
  exact ⟨key ((hA z hz).trans ((le_max_left _ _).trans (le_max_left _ _))),
    key ((hA' z hz).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩

end Polynomial
