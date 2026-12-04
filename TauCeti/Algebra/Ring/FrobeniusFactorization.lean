/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Group.Hom.TwistedNorm

/-!
# Iterated Frobenius factorizations of `x ^ n - 1`

Ring-level multiplicative telescoping for `x ^ p ^ a - 1` and general-exponent factorizations of
`x ^ n - 1` in a commutative ring `R` equipped with an endomorphism `φ : R →+* R` satisfying
`φ x = x ^ p`, `φ τ = x - 1`, and `Associated (x - 1) (τ * e)`.

In the Kisin-module period-matrix basis construction, this factorization relates cyclotomic periods
`[ε] ^ n - 1` to Frobenius iterates of the chart Eisenstein element `E`:

* `RingHom.associated_pow_pow_sub_one_mul_prod`: for `φ x = x ^ p`, `φ τ = x - 1`, and
  `Associated (x - 1) (τ * e)`, `x ^ p ^ a - 1` is associated to
  `τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e`.
* `RingHom.associated_pow_sub_one_mul_prod_of_isUnit_geom_sum`: factoring out the geometric sum for
  `n.divMaxPow p` at `x ^ p ^ padicValNat p n` extends the factorization to arbitrary `n` whenever
  that geometric sum is a unit.

For the Jacobson-radical specialization replacing the geometric-sum unit hypothesis by
`x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R` and `IsUnit ((n.divMaxPow p : ℕ) : R)`, see
`TauCeti.RingTheory.Jacobson.FrobeniusFactorization`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
  (`New.Lift.Chart.associated_teichmuller_pow_p_pow_sub_one`,
  `New.Lift.Chart.associated_teichmuller_pow_sub_one`).
-/

public section

namespace RingHom

variable {R : Type*} [CommRing R]

/-- If `φ` is a ring endomorphism of a commutative ring `R` with `φ x = x ^ p`, `φ τ = x - 1`,
and `Associated (x - 1) (τ * e)`, then `x ^ p ^ a - 1` is associated to
`τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e` for every `a : ℕ`. -/
theorem associated_pow_pow_sub_one_mul_prod (φ : R →+* R) {p : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e)) (a : ℕ) :
    Associated (x ^ p ^ a - 1) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] e) := by
  have hsc : Function.Semiconj (fun m : ℕ ↦ x ^ m - 1) (p * ·) φ := fun m ↦ by
    rw [map_sub, map_pow, map_one, hφx, ← pow_mul]
  have hiter : φ^[a] (x - 1) = x ^ p ^ a - 1 := by
    simpa [mul_left_iterate_apply_one] using (hsc.iterate_right a 1).symm
  rw [← hiter]
  exact φ.toMonoidHom.associated_iterate_mul_prod hφτ hassoc a

/-- General-exponent factorization: under `φ x = x ^ p`, `φ τ = x - 1`, and
`Associated (x - 1) (τ * e)`, if the geometric sum for `n.divMaxPow p` at `x ^ p ^ padicValNat p n`
is a unit, then `x ^ n - 1` is associated to
`τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e`. -/
theorem associated_pow_sub_one_mul_prod_of_isUnit_geom_sum (φ : R →+* R) {p n : ℕ} {x τ e : R}
    (hφx : φ x = x ^ p) (hφτ : φ τ = x - 1) (hassoc : Associated (x - 1) (τ * e))
    (hunit : IsUnit (∑ i ∈ Finset.range (n.divMaxPow p), (x ^ p ^ padicValNat p n) ^ i)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] e) := by
  refine Associated.trans ?_
    (φ.associated_pow_pow_sub_one_mul_prod hφx hφτ hassoc (padicValNat p n))
  have hpow : x ^ n = (x ^ p ^ padicValNat p n) ^ n.divMaxPow p := by
    rw [← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [hpow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ hunit

end RingHom
