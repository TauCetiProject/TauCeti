/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Singular vectors of a quadratic form in a submodule

A vector `v` is singular for a quadratic form `Q` if `Q v = 0`.

## Main results

* `QuadraticMap.polar_eq_zero_of_forall_mem_span_singleton`: over a reduced commutative ring, a
  submodule whose singular vectors are multiples of one singular vector `p` of it is orthogonal to
  `p` for the polar form.
-/

public section

namespace QuadraticMap

/-- **Tangency.** Let `Q` be a quadratic form over a reduced commutative ring, `W` a submodule and
`p ∈ W` a singular vector. If every singular vector of `W` is a multiple of `p`, then `W` is
orthogonal to `p`. -/
theorem polar_eq_zero_of_forall_mem_span_singleton {R M : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M] [Module R M] {Q : QuadraticForm R M} {W : Submodule R M} {p w : M}
    (hpW : p ∈ W) (hp : Q p = 0) (h : ∀ x ∈ W, Q x = 0 → x ∈ R ∙ p) (hw : w ∈ W) :
    polar Q p w = 0 := by
  -- The vector `polar Q p w • w - Q w • p` of `W` is singular, so `polar Q p w • w` is a multiple
  -- of `p`, and pairing it with `p` gives `polar Q p w ^ 2 = 0`.
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 <|
    h (polar Q p w • w - Q w • p) (W.sub_mem (W.smul_mem _ hw) (W.smul_mem _ hpW)) <| by
      rw [apply_sub_smul_of_apply_eq_zero hp, QuadraticMap.map_smul, polar_smul_left,
        polar_comm Q w p]
      simp only [smul_eq_mul]
      ring
  have hw' : polar Q p w • w = (c + Q w) • p := by rw [add_smul, hc, sub_add_cancel]
  have h₀ : polar Q p (polar Q p w • w) = 0 := by
    rw [hw', polar_smul_right, polar_self, hp]
    simp
  exact (pow_eq_zero_iff two_ne_zero).1 (by rwa [pow_two, ← smul_eq_mul, ← polar_smul_right])

end QuadraticMap
