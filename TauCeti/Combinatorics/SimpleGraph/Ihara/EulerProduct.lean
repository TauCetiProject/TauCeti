/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Ihara.PrimeCycle
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Zeta
public import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The Euler product of the Ihara zeta function

Ihara defined the zeta function of a finite graph as a product over its prime cycles,

`ζ(u) = ∏_P (1 - u ^ ℓ(P))⁻¹`,

in analogy with the Euler product of the Riemann zeta function, where `ℓ(P)` is the length of the
prime cycle `P`. This file shows that this product is the zeta function
`SimpleGraph.iharaZeta G = exp (∑ₘ N_m uᵐ / m)` defined from the counts `N_m` of closed
non-backtracking walks.

The prime cycles of length `d` are the rotation classes of the
`P_d = SimpleGraph.primitiveCount G d` primitive cyclically reduced sequences of length `d`;
rotations act freely on these, so there are `P_d / d` of them, and the product is

`ζ(u) = ∏_{d ≥ 1} (1 - u ^ d) ^ (-P_d / d)`.

Taking logarithms, the right side is `∑_d (P_d / d) ∑_r u ^ (r d) / r = ∑_m (∑_{d ∣ m} P_d) uᵐ / m`,
and `∑_{d ∣ m} P_d = N_m` for `m ≥ 1` (`SimpleGraph.cyclicallyReducedCount_eq` and
`SimpleGraph.cyclicallyReducedCount_eq_sum_primitiveCount`), which is the logarithm of `ζ`. The
logarithmic computation is `PowerSeries.subst_exp_eq_map_of_hasProd`, for Euler products with
integer exponents in `ℤ⟦u⟧`.

## Main results

* `SimpleGraph.hasProd_iharaZeta`: `ζ(u) = ∏_{d ≥ 1} (1 - u ^ d) ^ (-P_d / d)`, the infinite
  product converging in the coefficientwise topology of `ℚ⟦u⟧`.
* `SimpleGraph.trunc_iharaZeta`: modulo `u ^ (M + 1)`, `ζ(u)` is the finite product
  `∏_{d = 1}^{M} (1 - u ^ d) ^ (-P_d / d)`.

## References

* Y. Ihara, *On discrete subgroups of the two by two projective linear group over p-adic fields*,
  J. Math. Soc. Japan 18 (1966), 219–235.
* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser, 1994, §4.4, p. 58.
* A. Terras, *Zeta Functions of Graphs: A Stroll through the Garden*, Cambridge Studies in
  Advanced Mathematics 128, Cambridge University Press, 2011, Chapter 2.
-/

public section

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology

namespace SimpleGraph

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- For `n ≥ 1`, `N_n = ∑_{d ∣ n} d (P_d / d)`: the closed non-backtracking walks of length `n`
are counted by the exponents `P_d / d` of the Euler product. -/
private theorem sum_divisors_mul_primitiveCount_div {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (d : ℤ) * ((G.primitiveCount d / d : ℕ) : ℤ) =
      (G.closedNonBacktrackingCount n : ℤ) := by
  rw [← G.cyclicallyReducedCount_eq (Nat.pos_of_ne_zero hn),
    (G.cyclicallyReducedCount_eq_sum_primitiveCount (Nat.pos_of_ne_zero hn)).1, Nat.cast_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← Nat.cast_mul, Nat.mul_div_cancel'
    (G.cyclicallyReducedCount_eq_sum_primitiveCount (Nat.pos_of_mem_divisors hd)).2]

/-- The Ihara zeta function is the image in `ℚ⟦u⟧` of the integral Euler product
`∏_{d ≥ 1} (1 - u ^ d) ^ (-P_d / d)` in `ℤ⟦u⟧`. -/
private theorem exists_hasProd_map_eq_iharaZeta :
    ∃ F : ℤ⟦X⟧, HasProd (fun d : ℕ+ ↦
        expand d d.ne_zero ↑(invOneSubPow ℤ 1 ^ ((G.primitiveCount d / d : ℕ) : ℤ))) F ∧
      map (Int.castRingHom ℚ) F = G.iharaZeta := by
  obtain ⟨F, hF⟩ := multipliable_expand_invOneSubPow_zpow
    fun d ↦ ((G.primitiveCount d / d : ℕ) : ℤ)
  refine ⟨F, hF, ?_⟩
  -- The exponents are passed explicitly: unifying them with `e ↑d` would unfold `primitiveCount`.
  rw [← subst_exp_eq_map_of_hasProd (e := fun d ↦ ((G.primitiveCount d / d : ℕ) : ℤ)) hF
    fun n hn ↦ G.sum_divisors_mul_primitiveCount_div hn, iharaZeta_def]
  congr 1
  ext n
  simp [div_eq_inv_mul]

/-- **The Euler product of the Ihara zeta function.** For a finite graph,
`ζ(u) = ∏_{d ≥ 1} (1 - u ^ d) ^ (-P_d / d)` in `ℚ⟦u⟧`, the product converging coefficientwise.
Here `P_d / d` (`SimpleGraph.primitiveCount`) is the number of prime cycles of length `d`, so this
is Ihara's product `∏_P (1 - u ^ ℓ(P))⁻¹` over the prime cycles `P`. -/
theorem hasProd_iharaZeta :
    HasProd (fun d : ℕ+ ↦ invOfUnit (1 - X ^ (d : ℕ)) 1 ^ (G.primitiveCount d / d))
      G.iharaZeta := by
  obtain ⟨F, hF, hFζ⟩ := G.exists_hasProd_map_eq_iharaZeta
  rw [← hFζ]
  convert hF.map (map (Int.castRingHom ℚ))
    (WithPiTopology.continuous_map continuous_of_discreteTopology) using 1
  ext1 d
  rw [Function.comp_apply, map_expand, map_invOneSubPow_zpow, expand_invOneSubPow_zpow_natCast]

/-- **The Euler product of the Ihara zeta function, truncated.** For a finite graph and every
`M`, modulo `u ^ (M + 1)` the zeta function is the finite product
`ζ(u) = ∏_{d = 1}^{M} (1 - u ^ d) ^ (-P_d / d)`, where `P_d / d` (`SimpleGraph.primitiveCount`) is
the number of prime cycles of length `d`. -/
theorem trunc_iharaZeta (M : ℕ) :
    trunc (M + 1) G.iharaZeta =
      trunc (M + 1) (∏ d ∈ Icc 1 M, invOfUnit (1 - X ^ d) 1 ^ (G.primitiveCount d / d)) := by
  obtain ⟨F, hF, hFζ⟩ := G.exists_hasProd_map_eq_iharaZeta
  -- Exponents passed explicitly, as in `exists_hasProd_map_eq_iharaZeta`.
  have h := map_dvd (map (Int.castRingHom ℚ))
    ((hasProd_expand_invOneSubPow_zpow_iff (e := fun d ↦ ((G.primitiveCount d / d : ℕ) : ℤ))).1
      hF M)
  rw [map_pow, map_X, map_sub, hFζ, map_prod] at h
  simp only [map_expand, map_invOneSubPow_zpow] at h
  simp only [expand_invOneSubPow_zpow_natCast] at h
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine trunc_eq_trunc_iff.2 fun n hn ↦ sub_eq_zero.1 ?_
  simpa [add_comm 1] using X_pow_dvd_iff.1 h n hn

end SimpleGraph
