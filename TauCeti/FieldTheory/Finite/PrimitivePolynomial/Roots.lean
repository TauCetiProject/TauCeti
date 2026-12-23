/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Basic
public import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Roots of primitive polynomials

Let `K` be a finite field with `q` elements and `p` a primitive polynomial of degree `r` over `K`
(`Polynomial.IsPrimitivePolynomial`): monic, irreducible, with a root of order `q ^ r - 1`.

* `Polynomial.IsPrimitivePolynomial.exists_aeval_eq_zero_isPrimitiveRoot`: `p` has a root in
  `AlgebraicClosure K` that is a primitive `(q ^ r - 1)`-th root of unity.
* `Polynomial.IsPrimitivePolynomial.scaleRoots`: if `a` is an `M`-th root of unity in `K` and
  `M ^ 2 ∣ q - 1`, then `p.scaleRoots a`, whose roots are those of `p` times `a`, is primitive.
* `Polynomial.IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots`: the product of the roots of `p`
  is `ξ ^ (1 + q + ⋯ + q ^ (r - 1))` for each root `ξ`.
* `Polynomial.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots`: the product of the roots of `p`
  is a primitive `(q - 1)`-th root of unity.

## Provenance

Adapted from `New.IsPrimitivePolynomial.exists_primitiveRoot`,
`New.IsPrimitivePolynomial.scaleRoots`, `New.IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots` and
`New.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots`
(`src/New/UpperBound/Objects/LabelsAndIndexTypes.lean`) of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here for Tau Ceti's `Polynomial.IsPrimitivePolynomial`.
-/

public section

open Finset

namespace Polynomial

variable {K : Type*} [Field K] {p : K[X]}

/-- A primitive polynomial of degree `r` over `K` (with `q` elements) has a root in the algebraic
closure that is a primitive `(q ^ r - 1)`-th root of unity. -/
theorem IsPrimitivePolynomial.exists_aeval_eq_zero_isPrimitiveRoot
    (hp : p.IsPrimitivePolynomial) :
    ∃ ξ : AlgebraicClosure K, aeval ξ p = 0 ∧
      IsPrimitiveRoot ξ (Nat.card K ^ p.natDegree - 1) := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p
    (degree_pos_of_irreducible hp.irreducible).ne'
  exact ⟨ξ, hξ,
    IsPrimitiveRoot.iff_orderOf.mpr ((isPrimitivePolynomial_iff_orderOf_eq hξ).1 hp).2.2⟩

variable [Finite K]

/-- A primitive polynomial `p` over `K` (with `q` elements) has `2 ≤ q ^ deg p`. -/
theorem IsPrimitivePolynomial.two_le_card_pow (hp : p.IsPrimitivePolynomial) :
    2 ≤ Nat.card K ^ p.natDegree :=
  one_lt_pow₀ Finite.one_lt_card
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)).ne'

/-- Let `p` be primitive over `K` (with `q` elements). If `a` is an `M`-th root of unity in `K` and
`M ^ 2` divides `q - 1`, then `p.scaleRoots a` is primitive: its root `a ξ` has the order
`q ^ deg p - 1` of the root `ξ` of `p`, since every prime dividing the order of `a` divides
`(q ^ deg p - 1) / ord a`. -/
theorem IsPrimitivePolynomial.scaleRoots (hp : p.IsPrimitivePolynomial) (a : Kˣ) {M : ℕ}
    (ha : (a : K) ^ M = 1) (hM : M ^ 2 ∣ Nat.card K - 1) :
    (p.scaleRoots a).IsPrimitivePolynomial := by
  obtain ⟨ξ, h_root, h_prim⟩ := hp.exists_aeval_eq_zero_isPrimitiveRoot
  set b : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) a with hb
  have h_root' : aeval (b * ξ) (p.scaleRoots a) = 0 := scaleRoots_aeval_eq_zero h_root
  refine (isPrimitivePolynomial_iff_orderOf_eq h_root').2
    ⟨(monic_scaleRoots_iff _).2 hp.monic, hp.irreducible.scaleRoots a.isUnit, ?_⟩
  rw [natDegree_scaleRoots, h_prim.eq_orderOf]
  refine (Commute.all _ ξ).orderOf_mul_eq_right_of_forall_prime_mul_dvd
    (h_prim.isOfFinOrder (Nat.sub_ne_zero_of_lt hp.two_le_card_pow)) fun ℓ _ hℓ ↦ ?_
  -- `ℓ * ord b ∣ (ord b) ^ 2 ∣ M ^ 2 ∣ q - 1 ∣ ord ξ`
  calc ℓ * orderOf b ∣ orderOf b ^ 2 := by simpa [sq] using mul_dvd_mul_right hℓ (orderOf b)
    _ ∣ M ^ 2 := pow_dvd_pow_of_dvd (orderOf_dvd_of_pow_eq_one (by simp [hb, ← map_pow, ha])) 2
    _ ∣ Nat.card K - 1 := hM
    _ ∣ Nat.card K ^ p.natDegree - 1 := Nat.sub_one_dvd_pow_sub_one _ _
    _ = orderOf ξ := h_prim.eq_orderOf

/-- With `q = |K|`, the product of the roots of a primitive polynomial `p` in the algebraic closure
is `ξ ^ (1 + q + ⋯ + q ^ (deg p - 1))` for each root `ξ`. -/
theorem IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots (hp : p.IsPrimitivePolynomial)
    {ξ : AlgebraicClosure K} (hξ : aeval ξ p = 0) :
    ξ ^ ∑ i ∈ range p.natDegree, Nat.card K ^ i = (p.aroots (AlgebraicClosure K)).prod := by
  have : Fintype K := Fintype.ofFinite K
  rw [TauCeti.FiniteField.aroots_eq_map_pow_card_pow hp.irreducible hξ, ← prod_pow_eq_pow_sum,
    prod_eq_multiset_prod, range_val, Nat.card_eq_fintype_card]

/-- The product of the roots of a primitive polynomial over `K` (with `q` elements) is a primitive
`(q - 1)`-th root of unity: the norm of a generator is a generator. -/
theorem IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hp : p.IsPrimitivePolynomial) :
    IsPrimitiveRoot (p.aroots (AlgebraicClosure K)).prod (Nat.card K - 1) := by
  obtain ⟨ξ, hξ, h_prim⟩ := hp.exists_aeval_eq_zero_isPrimitiveRoot
  rw [← hp.pow_geom_sum_eq_prod_aroots hξ]
  exact h_prim.pow (Nat.sub_pos_of_lt hp.two_le_card_pow)
    (geom_sum_mul_of_one_le Nat.card_pos _).symm

end Polynomial
