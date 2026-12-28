/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Roots
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod

/-!
# Common root powers of polynomials over finite fields

Let `k` be a finite field with `q` elements and `c` a polynomial over `k`. Numbers `l, N, j, e` and
an element `y` of the algebraic closure of `k` form a *common root power* of `c`
(`TauCeti.ThetaLift.IsCommonRootPower`) if

* every root `ξ` of `c` has `ξ ^ e = y`, and `ξ ^ q ^ deg c = ξ`;
* for each `u`, the `(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are pairwise distinct;
* `y ^ x = 1` forces `N ∣ j * x`.

In the application `c` is a label of a descent pair after its roots have been scaled by a root of
unity (`Polynomial.scaleRoots`). The eigenvalues of inertia on a Galois representation are the
images of powers of the roots of `c` under a fixed injective multiplicative character of
`(AlgebraicClosure k)ˣ` into a field of characteristic zero, and `y` corresponds in the same way to
a determinant, the scalar by which the `e`-th power acts. There `l` is the residue characteristic
of the coefficient field of the representation, different from the characteristic of `k`. The
second condition says that the roots stay distinct after any `l ^ u`-th power, which removes the
`l`-parts, so that their images are pairwise incongruent modulo `l`. The third condition bounds
from below the order of `y`: `N` is the order to be detected and `j` an exponent by which it was
multiplied.

## Main definitions

* `TauCeti.ThetaLift.IsCommonRootPower c l N j e y`: `(e, y)` is a common root power of `c`.

## Main results

* `TauCeti.ThetaLift.isCommonRootPower_of_isPrimitivePolynomial`: for a primitive polynomial `c`,
  `e = 1 + q + ⋯ + q ^ (deg c - 1)` and the product `y` of the roots of `c` form a common root
  power when `N ∣ j (q - 1)`, `l` is prime, every prime factor of `deg c` divides `q - 1`, and
  `4 ∣ q - 1` if `deg c` is even.
* `TauCeti.ThetaLift.isCommonRootPower_X_sub_C`: for `X - a`, `e = 1` and `y = a` form a common
  root power when `a ^ x = 1` forces `N ∣ j x`.

## Provenance

Adapted from `New.Selmer.IsCommonRootPower`,
`New.Selmer.IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial` and
`New.Selmer.IsLiftSetting.exists_isCommonRootPower_of_eq_X_sub_one`
(`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean`) of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC). There they are stated for the scaled labels of a lift setting;
here for any polynomial over a finite field.
-/

public section

open Polynomial

namespace TauCeti.ThetaLift

variable {k : Type*} [Field k]

/-- The roots `ξ` of `c` in the algebraic closure of the finite field `k` (with `q` elements) have
the common `e`-th power `y`; each is fixed by `ξ ↦ ξ ^ q ^ deg c`; for each `u` the
`(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are distinct; and `y ^ x = 1` forces `N ∣ j * x`. Here `N` is
an order to be detected in `y` and `j` a multiplier of the exponent; in the application `l` is a
prime, the residue characteristic of the coefficient field of the representation. -/
structure IsCommonRootPower (c : k[X]) (l N j e : ℕ) (y : AlgebraicClosure k) : Prop where
  /-- Each root `ξ` has `ξ ^ e = y`. -/
  pow_eq : ∀ ξ ∈ c.aroots (AlgebraicClosure k), ξ ^ e = y
  /-- Each root is fixed by the `q ^ deg c`-th power. -/
  pow_card_pow_natDegree_eq_self : ∀ ξ ∈ c.aroots (AlgebraicClosure k),
    ξ ^ Nat.card k ^ c.natDegree = ξ
  /-- The `(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are distinct. -/
  injOn_pow : ∀ ξ ∈ c.aroots (AlgebraicClosure k), ∀ u : ℕ,
    (Set.Iio c.natDegree).InjOn fun a ↦ (ξ ^ Nat.card k ^ a) ^ l ^ u
  /-- `y ^ x = 1` forces `N ∣ j * x`. -/
  dvd_of_pow_eq_one : ∀ x : ℕ, y ^ x = 1 → N ∣ j * x

variable [Finite k]

/-- For a primitive polynomial `c` over `k` (with `q` elements), the exponent
`1 + q + ⋯ + q ^ (deg c - 1)` and the product of the roots of `c` form a common root power, if
`N ∣ j (q - 1)`, every prime factor of `deg c` divides `q - 1`, `4 ∣ q - 1` when `deg c` is even,
and `l` is prime. -/
theorem isCommonRootPower_of_isPrimitivePolynomial {c : k[X]} (hc : c.IsPrimitivePolynomial)
    {l N j : ℕ} (hl : l.Prime) (hN : N ∣ j * (Nat.card k - 1))
    (hdvd : ∀ r, r.Prime → r ∣ c.natDegree → r ∣ Nat.card k - 1)
    (h4 : 2 ∣ c.natDegree → 4 ∣ Nat.card k - 1) :
    IsCommonRootPower c l N j (∑ i ∈ Finset.range c.natDegree, Nat.card k ^ i)
      (c.aroots (AlgebraicClosure k)).prod where
  pow_eq ξ hξ := by
    have := Fintype.ofFinite k
    simpa only [Nat.card_eq_fintype_card] using
      TauCeti.FiniteField.pow_geom_sum_eq_prod_aroots hc.irreducible (mem_aroots.1 hξ).2
  pow_card_pow_natDegree_eq_self ξ hξ := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact (TauCeti.FiniteField.pow_card_pow_eq_self_iff hc.irreducible
      (mem_aroots.1 hξ).2).2 dvd_rfl
  injOn_pow ξ hξ u := by
    simpa only [← pow_mul, mul_comm] using
      (hc.isPrimitiveRoot_of_aeval_eq_zero (mem_aroots.1 hξ).2).injOn_Iio_pow_pow_prime_pow u
        Finite.one_lt_card hdvd h4 hl
  dvd_of_pow_eq_one x hx := by
    obtain ⟨ξ, hξ, -⟩ := hc.exists_aeval_eq_zero_isPrimitiveRoot (AlgebraicClosure k)
    exact hN.trans (mul_dvd_mul_left j ((hc.isPrimitiveRoot_prod_aroots hξ).dvd_of_pow_eq_one x hx))

/-- For a linear polynomial `X - a` over `k`, the exponent `1` and the root `a` form a common root
power whenever `a ^ x = 1` forces `N ∣ j * x`. -/
theorem isCommonRootPower_X_sub_C (a : k) (l N j : ℕ) (ha : ∀ x, a ^ x = 1 → N ∣ j * x) :
    IsCommonRootPower (X - C a) l N j 1 (algebraMap k (AlgebraicClosure k) a) where
  pow_eq ξ hξ := by
    rw [aroots_X_sub_C, Multiset.mem_singleton] at hξ
    rw [hξ, pow_one]
  pow_card_pow_natDegree_eq_self ξ hξ := by
    have := Fintype.ofFinite k
    rw [aroots_X_sub_C, Multiset.mem_singleton] at hξ
    rw [hξ, natDegree_X_sub_C, pow_one, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  injOn_pow ξ _ u := by
    rw [natDegree_X_sub_C]
    intro a ha b hb _
    simp_all
  dvd_of_pow_eq_one x hx := ha x <| by
    rwa [← map_pow, (FaithfulSMul.algebraMap_injective k (AlgebraicClosure k)).eq_iff' (map_one _)]
      at hx

end TauCeti.ThetaLift
