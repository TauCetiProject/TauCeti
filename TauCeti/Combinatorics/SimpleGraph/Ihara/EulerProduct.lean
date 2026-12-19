/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.PrimeCycle
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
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

The logarithm of the product is `∑_d (P_d / d) ∑_r u^{rd} / r = ∑_m (∑_{d ∣ m} P_d) uᵐ / m` up to
degree `M`, and `∑_{d ∣ m} P_d = N_m` for `m ≥ 1` since every cyclically reduced sequence is the
repetition of a unique primitive one. Two power series with constant coefficient one agree up to
degree `M` exactly when their logarithms do (`PowerSeries.trunc_logOf_eq_trunc_logOf_iff`).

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

/-- For `m ≤ M`, the `m`-th coefficient of the logarithm of `∏_{d = 1}^{M} (1 - u^d)^{-P_d/d}`
is `N_m / m`, which is `0` for `m = 0`. -/
private theorem coeff_logOf_prod_invOfUnit_one_sub_X_pow [Finite V] {M m : ℕ} (hmM : m ≤ M) :
    coeff m (logOf (∏ d ∈ Icc 1 M,
      invOfUnit (1 - X ^ d : ℚ⟦X⟧) 1 ^ (G.primitiveCount d / d))) =
      (G.closedNonBacktrackingCount m : ℚ) / m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (by simp [map_prod]),
      Nat.cast_zero, div_zero]
  have hX (d : ℕ) : (1 - X ^ d : ℚ⟦X⟧) = 1 - C 1 * X ^ d := by rw [map_one, one_mul]
  have hd (d : ℕ) (hd : d ∈ Icc 1 M) : d ≠ 0 := by
    have := (mem_Icc.1 hd).1
    omega
  rw [logOf_prod fun d hd' ↦ by simp [hd d hd'], map_sum]
  rw [Finset.sum_congr rfl fun d hd' ↦ by
    rw [logOf_pow (by simp [hd d hd']), hX, logOf_invOfUnit_one_sub_C_mul_X_pow 1 (hd d hd'),
      map_nsmul, coeff_expand]]
  have hfilter : (Icc 1 M).filter (· ∣ m) = m.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, hm.ne'⟩, fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm, (Nat.le_of_dvd hm h.1).trans hmM⟩, h.1⟩⟩
  rw [← cyclicallyReducedCount_eq hm, (G.cyclicallyReducedCount_eq_sum_primitiveCount hm).1,
    Nat.cast_sum, sum_div]
  simp only [smul_ite, smul_zero]
  rw [← sum_filter, hfilter]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hdm, -⟩ := Nat.mem_divisors.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  have hP := (G.cyclicallyReducedCount_eq_sum_primitiveCount hd0).2
  rw [coeff_mk, one_pow, nsmul_eq_mul, smul_eq_mul, mul_one, Nat.cast_div hP (by positivity),
    Nat.cast_div hdm (by positivity)]
  field_simp

/-- **The Euler product of the Ihara zeta function.** For a graph on a finite vertex type, modulo
`u ^ (M + 1)` the Ihara zeta function is `∏_{d = 1}^{M} (1 - u^d)^{-P_d/d}`, where `P_d / d` is the
number of prime cycles of length `d`. -/
theorem trunc_iharaZeta [Finite V] (M : ℕ) :
    trunc (M + 1) G.iharaZeta =
      trunc (M + 1) (∏ d ∈ Icc 1 M, invOfUnit (1 - X ^ d : ℚ⟦X⟧) 1 ^ (G.primitiveCount d / d)) := by
  rw [← trunc_logOf_eq_trunc_logOf_iff G.constantCoeff_iharaZeta (by simp [map_prod]),
    trunc_eq_trunc_iff, logOf_iharaZeta]
  exact fun m hm ↦ by rw [coeff_mk, G.coeff_logOf_prod_invOfUnit_one_sub_X_pow (by omega)]

end SimpleGraph
