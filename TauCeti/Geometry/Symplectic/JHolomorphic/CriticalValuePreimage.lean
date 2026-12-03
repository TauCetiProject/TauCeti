/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Polynomial
public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Analysis.Complex.RiemannSurface.CriticalPoint

/-!
# The preimage of the critical values of a polynomial map of the sphere

For a map `u : S → N` from a Riemann surface, the factorization of a closed pseudoholomorphic
curve through a simple one is built off the finite set `B = u⁻¹(u(Crit u))`
(`TauCeti.criticalValuePreimage`), the full preimage of the critical values rather than the
critical set `Crit u` alone. This file computes `B` for polynomial maps of the Riemann sphere.

For a polynomial `p` of degree at least `2`, the critical points of its extension to the Riemann
sphere are `∞` and the roots of `p'`
(`TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`). These are its ramification
points, so `u(Crit u)` is its set of branch values `∞` and the critical values of `p`
(`TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_spherePolynomial`), and `B` consists
of `∞` and of the finite points `z` with `p(z) = p(c)` for some root `c` of `p'`
(`TauCeti.criticalValuePreimage_onePointMap_eval`). Such a `z` need not be critical itself: for
`p = X² (X - 1)` the point `1` has the critical value `p(0) = 0` but `p'(1) = 1`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
-/

public section

open Filter OnePoint Polynomial Set

open TauCeti.RiemannSurface.FiniteHolomorphicMap (branchValues_spherePolynomial
  coe_spherePolynomial mem_branchValues_iff spherePolynomial)

open scoped Manifold

namespace TauCeti

/-- **The preimage of the critical values of a polynomial map of the Riemann sphere.** For a
polynomial `p` of degree at least `2`, the set `B = u⁻¹(u(Crit u))` of its extension `u` to the
Riemann sphere is the preimage under `u` of `∞` and the critical values of `p`: the critical
points of `u` are its ramification points, so `u(Crit u)` is the set of branch values of `u`. -/
theorem criticalValuePreimage_onePointMap_eval {p : ℂ[X]} (hp : 1 < p.natDegree) :
    criticalValuePreimage 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) =
      (OnePoint.map fun z : ℂ ↦ p.eval z) ⁻¹' insert ∞ ((↑) '' p.criticalValues ℂ) := by
  have hp0 : 0 < p.natDegree := zero_lt_one.trans hp
  have hcrit (y : OnePoint ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) y = 0 ↔
        1 < RiemannSurface.localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) y := by
    rw [RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one
      (Eventually.of_forall (RiemannSurface.mdifferentiable_onePointMap_eval hp0))]
    have := RiemannSurface.localMultiplicity_pos (spherePolynomial hp0) y
    rw [coe_spherePolynomial] at this
    omega
  ext x
  rw [mem_criticalValuePreimage, mem_preimage, ← branchValues_spherePolynomial hp,
    mem_branchValues_iff, coe_spherePolynomial]
  exact exists_congr fun y ↦ (and_congr_left' (hcrit y)).trans and_comm

end TauCeti
