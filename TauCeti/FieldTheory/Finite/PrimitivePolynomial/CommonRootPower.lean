/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Roots

/-!
# Common root powers of polynomials over finite fields

Let `k` be a finite field with `q` elements and `c` a polynomial over `k`. Numbers `l, N, j, e` and
an element `y` of the algebraic closure of `k` form a *common root power* of `c`
(`Polynomial.IsCommonRootPower`) if every root `ξ` of `c` has `ξ ^ e = y` and
`ξ ^ q ^ deg c = ξ`, for each `u` the `(ξ ^ q ^ a) ^ l ^ u`, `a < deg c`, are pairwise distinct,
and `y ^ x = 1` forces `N ∣ j x`. These are the conditions on the roots of the scaled labels that
enter the inertia spectra of the congruences of twisted theta lifts.

## Main definitions

* `Polynomial.IsCommonRootPower c l N j e y`: `(e, y)` is a common root power of `c`.

## Main results

* `Polynomial.IsPrimitivePolynomial.exists_isCommonRootPower`: a primitive polynomial has a
  common root power, the product of its roots, when `N ^ 2 ∣ q - 1`, `l` is prime, every prime
  factor of `deg c` divides `q - 1`, and `4 ∣ q - 1` if `deg c` is even.
* `Polynomial.exists_isCommonRootPower_X_sub_C`: `X - a` has the common root power `a` when
  `a ^ x = 1` forces `N ∣ j x`.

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

namespace Polynomial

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

/-- A primitive polynomial `c` over `k` (with `q` elements) has a common root power: the product
of its roots, of order `q - 1`, if `N ^ 2 ∣ q - 1`, every prime factor of `deg c` divides `q - 1`,
`4 ∣ q - 1` when `deg c` is even, and `l` is prime. -/
theorem IsPrimitivePolynomial.exists_isCommonRootPower {c : k[X]} (hc : c.IsPrimitivePolynomial)
    {l N : ℕ} (hl : l.Prime) (hN : N ^ 2 ∣ Nat.card k - 1)
    (hdvd : ∀ r, r.Prime → r ∣ c.natDegree → r ∣ Nat.card k - 1)
    (h4 : 2 ∣ c.natDegree → 4 ∣ Nat.card k - 1) (j : ℕ) :
    ∃ e y, IsCommonRootPower c l N j e y := by
  have := Fintype.ofFinite k
  simp only [Nat.card_eq_fintype_card] at hN hdvd h4
  have h_prod := hc.isPrimitiveRoot_prod_aroots
  refine ⟨∑ i ∈ Finset.range c.natDegree, Nat.card k ^ i, _,
    { pow_eq := fun ξ hξ ↦ hc.pow_geom_sum_eq_prod_aroots (mem_aroots.1 hξ).2
      pow_card_pow_natDegree := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ hξ u ↦ by
        simpa only [Nat.card_eq_fintype_card] using
          hc.injOn_pow_card_pow_pow_prime_pow (mem_aroots.1 hξ).2 hdvd h4 hl u
      dvd_of_pow_eq_one := fun x hx ↦ ?_ }⟩
  · rw [Nat.card_eq_fintype_card]
    exact (TauCeti.FiniteField.pow_card_pow_eq_self_iff hc.irreducible
      (mem_aroots.1 hξ).2).2 dvd_rfl
  · have hx' := h_prod.dvd_of_pow_eq_one x hx
    rw [Nat.card_eq_fintype_card] at hx'
    exact ((dvd_pow_self N two_ne_zero).trans (hN.trans hx')).mul_left j

/-- A linear polynomial `X - a` over `k` has a common root power, its root `a` itself, whenever
`a ^ x = 1` forces `N ∣ j * x`. -/
theorem exists_isCommonRootPower_X_sub_C (a : k) (l N j : ℕ) (ha : ∀ x, a ^ x = 1 → N ∣ j * x) :
    ∃ e y, IsCommonRootPower (X - C a) l N j e y := by
  have := Fintype.ofFinite k
  refine ⟨1, algebraMap k (AlgebraicClosure k) a,
    { pow_eq := fun ξ hξ ↦ ?_
      pow_card_pow_natDegree := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ _ u ↦ ?_
      dvd_of_pow_eq_one := fun x hx ↦ ha x ?_ }⟩
  · rw [aroots_X_sub_C, Multiset.mem_singleton] at hξ
    rw [hξ, pow_one]
  · rw [aroots_X_sub_C, Multiset.mem_singleton] at hξ
    rw [hξ, natDegree_X_sub_C, pow_one, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  · rw [natDegree_X_sub_C]
    intro a ha b hb _
    simp_all
  · rwa [← map_pow, (FaithfulSMul.algebraMap_injective k (AlgebraicClosure k)).eq_iff' (map_one _)]
      at hx

end Polynomial
