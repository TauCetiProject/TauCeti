/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.PrimeCycle
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
import TauCeti.RingTheory.PowerSeries.ColoredEuler
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The Euler product of the Ihara zeta function

Ihara defined the zeta function of a graph as the product `∏_P (1 - u^{ℓ(P)})⁻¹` over its prime
cycles `P`, the rotation classes of primitive cyclically reduced sequences, by analogy with the
Euler product of the Riemann zeta function. Grouping the prime cycles by their length `d`, of
which there are `P_d / d` (`SimpleGraph.primitiveCount`), the factors of degree at most `M` form
the finite product `∏_{d = 1}^{M} (1 - u^d)^{-P_d/d}`. This file shows that on a finite vertex type
it agrees with the Ihara zeta function `ζ(u) = exp (∑ₘ N_m uᵐ / m)` (`SimpleGraph.iharaZeta`)
modulo `u ^ (M + 1)`: the factors of higher degree do not change the coefficients up to `uᴹ`.

Every cyclically reduced sequence is the repetition of a unique primitive one, so
`∑_{d ∣ m} d (P_d / d) = N_m` for `m ≥ 1` (`SimpleGraph.sum_divisors_mul_primitiveCount_div`).
This is the divisor-sum condition under which the exponential of `∑ₘ N_m uᵐ / m` is the integral
Euler product with exponents `P_d / d` (`PowerSeries.subst_exp_eq_map_of_hasProd`), and that
product agrees with its first `M` factors modulo `u ^ (M + 1)`
(`PowerSeries.hasProd_expand_invOneSubPow_zpow_iff`); these first `M` factors form the finite
Euler inverse `TauCeti.finiteEulerInverse`.

The statement of `SimpleGraph.trunc_iharaZeta` is that of B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file `ASGT/ExpanderGraphs/Ihara.lean`.

## Main results

* `SimpleGraph.trunc_iharaZeta`: **the Euler product**: modulo `u ^ (M + 1)`,
  `ζ(u) = ∏_{d = 1}^{M} (1 - u^d)^{-P_d/d}`.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser, 1994, §4.5, p. 58.
* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in
  Advanced Mathematics 128, Cambridge University Press, 2011, Chapter 2.
-/

public section

open Finset PowerSeries

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- **The Euler product of the Ihara zeta function.** For a graph on a finite vertex type, modulo
`u ^ (M + 1)` the Ihara zeta function is `∏_{d = 1}^{M} (1 - u^d)^{-P_d/d}`, where `P_d / d` is the
number of prime cycles of length `d`. -/
theorem trunc_iharaZeta [Finite V] (M : ℕ) :
    trunc (M + 1) G.iharaZeta =
      trunc (M + 1) (∏ d ∈ Icc 1 M, invOfUnit (1 - X ^ d : ℚ⟦X⟧) 1 ^ (G.primitiveCount d / d)) := by
  set e : ℕ → ℤ := fun d ↦ (G.primitiveCount d / d : ℕ)
  obtain ⟨F, hprod⟩ := multipliable_expand_invOneSubPow_zpow e
  -- `ζ` is the image in `ℚ⟦X⟧` of the integral Euler product `F` with exponents `P_d / d`
  have hζ : G.iharaZeta = map (Int.castRingHom ℚ) F := by
    rw [iharaZeta_def, ← subst_exp_eq_map_of_hasProd hprod
      (N := fun m ↦ G.closedNonBacktrackingCount m) fun m hm ↦
        G.sum_divisors_mul_primitiveCount_div hm]
    simp [div_eq_inv_mul]
  -- the finite product is the finite Euler inverse, the image of the first `M` factors of `F`
  have hP : ∏ d ∈ Icc 1 M, invOfUnit (1 - X ^ d : ℚ⟦X⟧) 1 ^ (G.primitiveCount d / d) =
      TauCeti.finiteEulerInverse ℚ (fun d ↦ G.primitiveCount d / d) M := by
    rw [TauCeti.finiteEulerInverse_def, ← Finset.Ico_add_one_right_eq_Icc,
      prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [expand_invOneSubPow_zpow_natCast, add_comm]
  rw [hζ, hP, ← TauCeti.map_finiteEulerInverse (Int.castRingHom ℚ), trunc_eq_trunc_iff]
  intro n hn
  rw [coeff_map, coeff_map]
  have hF : X ^ (M + 1) ∣ F - TauCeti.finiteEulerInverse ℤ (fun d ↦ G.primitiveCount d / d) M := by
    rw [TauCeti.finiteEulerInverse_def]
    exact hasProd_expand_invOneSubPow_zpow_iff.mp hprod M
  replace hF := X_pow_dvd_iff.mp hF n hn
  rw [map_sub, sub_eq_zero] at hF
  rw [hF]

end SimpleGraph
