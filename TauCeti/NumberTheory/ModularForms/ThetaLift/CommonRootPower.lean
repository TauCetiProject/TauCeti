/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Roots

/-!
# Common root powers of the scaled labels

Let `k` be a finite field with `q` elements and `c` a polynomial over `k`. Numbers `l, N, j, e` and
an element `y` of the algebraic closure of `k` form a *common root power* of `c`
(`TauCeti.ThetaLift.IsCommonRootPower`) if every root `ξ` of `c` has `ξ ^ e = y` and
`ξ ^ q ^ deg c = ξ`, for each `u` the `(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are pairwise distinct,
and `y ^ x = 1` forces `N ∣ j x`. These are the conditions on the roots of the scaled labels of
descent pairs that enter the inertia spectra of the congruences of twisted theta lifts.

## Main definitions

* `TauCeti.ThetaLift.IsCommonRootPower c l N j e y`: `(e, y)` is a common root power of `c`.

## Main results

* `TauCeti.ThetaLift.isCommonRootPower_of_isPrimitivePolynomial`: for a primitive polynomial `c`,
  `e = 1 + q + ⋯ + q ^ (deg c - 1)` and the product `y` of the roots of `c` form a common root
  power when `N ∣ q - 1`, `l` is prime, every prime factor of `deg c` divides `q - 1`, and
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

variable {k : Type*} [Field k] [Finite k]

/-- The roots `ξ` of `c` in the algebraic closure of the finite field `k` (with `q` elements) have
the common `e`-th power `y`; each is fixed by `ξ ↦ ξ ^ q ^ deg c`; for each `u` the
`(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are distinct; and `y ^ x = 1` forces `N ∣ j * x`. -/
structure IsCommonRootPower (c : k[X]) (l N j e : ℕ) (y : AlgebraicClosure k) : Prop where
  /-- Each root `ξ` has `ξ ^ e = y`. -/
  pow_eq : ∀ ξ ∈ c.aroots (AlgebraicClosure k), ξ ^ e = y
  /-- Each root is fixed by the `q ^ deg c`-th power. -/
  pow_card_pow_natDegree : ∀ ξ ∈ c.aroots (AlgebraicClosure k),
    ξ ^ Nat.card k ^ c.natDegree = ξ
  /-- The `(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are distinct. -/
  injOn_pow : ∀ ξ ∈ c.aroots (AlgebraicClosure k), ∀ u : ℕ,
    (Set.Iio c.natDegree).InjOn fun a ↦ (ξ ^ Nat.card k ^ a) ^ l ^ u
  /-- `y ^ x = 1` forces `N ∣ j * x`. -/
  dvd_of_pow_eq_one : ∀ x : ℕ, y ^ x = 1 → N ∣ j * x

/-- For a primitive polynomial `c` over `k` (with `q` elements), the exponent
`1 + q + ⋯ + q ^ (deg c - 1)` and the product of the roots of `c` form a common root power, if
`N ∣ q - 1`, every prime factor of `deg c` divides `q - 1`, `4 ∣ q - 1` when `deg c` is even, and
`l` is prime. -/
theorem isCommonRootPower_of_isPrimitivePolynomial {c : k[X]} (hc : c.IsPrimitivePolynomial)
    {l N : ℕ} (hl : l.Prime) (hN : N ∣ Nat.card k - 1)
    (hdvd : ∀ r, r.Prime → r ∣ c.natDegree → r ∣ Nat.card k - 1)
    (h4 : 2 ∣ c.natDegree → 4 ∣ Nat.card k - 1) (j : ℕ) :
    IsCommonRootPower c l N j (∑ i ∈ Finset.range c.natDegree, Nat.card k ^ i)
      (c.aroots (AlgebraicClosure k)).prod where
  pow_eq ξ hξ := TauCeti.FiniteField.pow_geom_sum_eq_prod_aroots hc.irreducible (mem_aroots.1 hξ).2
  pow_card_pow_natDegree ξ hξ := by
    have := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact (TauCeti.FiniteField.pow_card_pow_eq_self_iff hc.irreducible
      (mem_aroots.1 hξ).2).2 dvd_rfl
  injOn_pow ξ hξ u := hc.injOn_pow_card_pow_pow_prime_pow (mem_aroots.1 hξ).2 hdvd h4 hl u
  dvd_of_pow_eq_one x hx := by
    obtain ⟨ξ, hξ, -⟩ := hc.exists_aeval_eq_zero_isPrimitiveRoot
    exact (hN.trans ((hc.isPrimitiveRoot_prod_aroots hξ).dvd_of_pow_eq_one x hx)).mul_left j

/-- For a linear polynomial `X - a` over `k`, the exponent `1` and the root `a` form a common root
power whenever `a ^ x = 1` forces `N ∣ j * x`. -/
theorem isCommonRootPower_X_sub_C (a : k) (l N j : ℕ) (ha : ∀ x, a ^ x = 1 → N ∣ j * x) :
    IsCommonRootPower (X - C a) l N j 1 (algebraMap k (AlgebraicClosure k) a) where
  pow_eq ξ hξ := by
    rw [aroots_X_sub_C, Multiset.mem_singleton] at hξ
    rw [hξ, pow_one]
  pow_card_pow_natDegree ξ hξ := by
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
