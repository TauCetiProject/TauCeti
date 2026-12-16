/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Jacobi sum `J(χ, χ)` and the quadratic character

Let `F` be a finite field of odd characteristic with quadratic character `η`, and let `χ` be a
nontrivial multiplicative character of `F` with values in an integral domain. This file proves
`χ(4) J(χ, χ) = J(χ, η)` by the substitution `u = 1 - 2x`, which turns `4 x (1 - x)` into
`1 - u²`.

## Main results

* `TauCeti.apply_four_mul_jacobiSum_self`: `χ(4) J(χ, χ) = J(χ, η)` for `χ ≠ 1`.

## References

Over a prime field `𝔽_p`, the identity is Lemma 4.3 of H.-L. Wu and H. Pan, *On new identities of
Jacobi sums and related cyclotomic matrices*, arXiv:2512.21177, which refers for it to
B. C. Berndt, R. J. Evans and K. S. Williams, *Gauss and Jacobi Sums*, Wiley, New York, 1998,
Theorem 2.1.4. This file proves it over every finite field of odd characteristic.

The identity is a step toward the duplication formula, which K. Conrad states in *Gauss and
Jacobi sums on finite fields and Z/mZ*, Appendix, (A.5), p. 19, as the case `n = 2` of the
Hasse-Davenport product relation (A.6).
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]

/-- **`J(χ, χ)` against `J(χ, η)`**: in a finite field of odd characteristic, a nontrivial
multiplicative character `χ` with values in an integral domain satisfies `χ(4) J(χ, χ) = J(χ, η)`,
with `η` the quadratic character. -/
theorem apply_four_mul_jacobiSum_self (hF : ringChar F ≠ 2) {χ : MulChar F R} (hχ : χ ≠ 1) :
    χ 4 * jacobiSum χ χ = jacobiSum χ ((quadraticChar F).ringHomComp (Int.castRingHom R)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  -- Substitute `u = 1 - 2x`: then `4 x (1 - x) = 1 - u²`.
  have hsub : χ 4 * jacobiSum χ χ = ∑ u : F, χ (1 - u ^ 2) := by
    rw [jacobiSum, mul_sum]
    refine Fintype.sum_bijective (fun x ↦ 1 - 2 * x)
      ((Equiv.subLeft (1 : F)).bijective.comp (mulLeft_bijective₀ 2 h2)) _ _ fun x ↦ ?_
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  -- Group `u` by `v = u²`, which has `1 + η(v)` square roots, and use `∑_v χ(1 - v) = 0`.
  have hsq := sum_comp_mul_sq hF one_ne_zero fun v ↦ χ (1 - v)
  have h0 : ∑ v : F, χ (1 - v) = 0 :=
    (Equiv.sum_comp (Equiv.subLeft 1) χ).trans (MulChar.sum_eq_zero_of_ne_one hχ)
  simp only [one_mul, add_smul, one_smul, zsmul_eq_mul, sum_add_distrib, h0, zero_add] at hsq
  rw [hsub, hsq, jacobiSum_comm, jacobiSum]
  simp only [MulChar.ringHomComp_apply, eq_intCast]

end TauCeti
