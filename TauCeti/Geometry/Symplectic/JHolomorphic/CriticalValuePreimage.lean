/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface

/-!
# The preimage of the critical values of a polynomial map of the sphere

For a map `u : S → N` from a Riemann surface, the factorization of a closed pseudoholomorphic
curve through a simple one is built off the finite set `B = u⁻¹(u(Crit u))`
(`TauCeti.criticalValuePreimage`), the full preimage of the critical values rather than the
critical set `Crit u` alone. This file computes `B` for polynomial maps of the Riemann sphere.

For a polynomial `p` of degree at least `2`, the critical points of its extension to the Riemann
sphere are `∞` and the roots of `p'`
(`TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`), so `B` consists of `∞`
and of the finite points `z` with `p(z) = p(c)` for some root `c` of `p'`
(`TauCeti.criticalValuePreimage_onePointMap_eval`). Such a `z` need not be critical itself: for
`p = X² (X - 1)` the point `1` has the critical value `p(0) = 0` but `p'(1) = 1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
-/

public section

open OnePoint Polynomial Set

open scoped Manifold

namespace TauCeti

/-- **The preimage of the critical values of a polynomial map of the Riemann sphere.** For a
polynomial `p` of degree at least `2`, the set `B = u⁻¹(u(Crit u))` of its extension `u` to the
Riemann sphere consists of `∞` and of the finite points `z` with `p(z) = p(c)` for some root `c`
of the derivative `p'`. -/
theorem criticalValuePreimage_onePointMap_eval {p : ℂ[X]} (hp : 1 < p.natDegree) :
    criticalValuePreimage 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) ''
        {z | ∃ c, p.derivative.IsRoot c ∧ p.eval c = p.eval z}) := by
  have hp0 : 0 < p.natDegree := zero_lt_one.trans hp
  ext x
  rw [mem_criticalValuePreimage]
  induction x using OnePoint.rec with
  | infty =>
    simp only [mem_insert_iff, true_or, iff_true]
    exact ⟨∞, (RiemannSurface.mfderiv_real_onePointMap_eval_infty_eq_zero_iff hp0).2 hp, rfl⟩
  | coe z =>
    rw [mem_insert_iff, or_iff_right (coe_ne_infty z), coe_injective.mem_set_image]
    constructor
    · rintro ⟨y, hy, hyz⟩
      induction y using OnePoint.rec with
      | infty => simp at hyz
      | coe c =>
        exact ⟨c, (RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff hp0).1 hy,
          by simpa using hyz⟩
    · rintro ⟨c, hc, hcz⟩
      exact ⟨c, (RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff hp0).2 hc,
        by simp [hcz]⟩

end TauCeti
