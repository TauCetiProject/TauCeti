/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Basic
public import TauCeti.FieldTheory.Finite.PrimitiveRootOrbit
public import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Roots of primitive polynomials

Let `K` be a finite field with `q` elements and `p` a primitive polynomial of degree `r` over `K`
(`Polynomial.IsPrimitivePolynomial`): monic, irreducible, with a root of order `q ^ r - 1`.

* `Polynomial.IsPrimitivePolynomial.isPrimitiveRoot_of_aeval_eq_zero`: every root of `p` in a
  nontrivial commutative `K`-algebra is a primitive `(q ^ r - 1)`-th root of unity, and
  `Polynomial.IsPrimitivePolynomial.exists_aeval_eq_zero_isPrimitiveRoot`: `p` has such a root in
  `AlgebraicClosure K`.
* `Polynomial.IsPrimitivePolynomial.scaleRoots`: if `a` is an `M`-th root of unity in `K` and
  `M ^ 2 ∣ q - 1`, then `p.scaleRoots a`, whose roots are those of `p` times `a`, is primitive.
* `TauCeti.FiniteField.pow_geom_sum_eq_prod_aroots`: for an irreducible `p` and a root `ξ` in a
  domain, the product of the roots of `p` is `ξ ^ (1 + q + ⋯ + q ^ (r - 1))`.
* `Polynomial.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots`: the product of the roots of `p`
  in a domain containing a root is a primitive `(q - 1)`-th root of unity.
* `Polynomial.IsPrimitivePolynomial.injOn_pow_card_pow_pow_prime_pow`: if every prime factor of
  `r` divides `q - 1` (and `4 ∣ q - 1` when `r` is even), then for a root `ξ`, a prime `l` and any
  `u`, the `(ξ ^ q ^ a) ^ l ^ u`, `a < r`, are pairwise distinct.

## Provenance

Adapted from `New.IsPrimitivePolynomial.exists_primitiveRoot`,
`New.IsPrimitivePolynomial.scaleRoots`, `New.IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots` and
`New.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots`
(`src/New/UpperBound/Objects/LabelsAndIndexTypes.lean`) and the `injOn_pow` step of
`New.Selmer.IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial`
(`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean`) of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here for Tau Ceti's `Polynomial.IsPrimitivePolynomial` and
for roots in any domain.
-/

public section

open Finset Polynomial

namespace Polynomial

variable {K : Type*} [Field K] {p : K[X]}

/-- Every root of a primitive polynomial of degree `r` over `K` (with `q` elements) in a nontrivial
commutative `K`-algebra is a primitive `(q ^ r - 1)`-th root of unity. -/
theorem IsPrimitivePolynomial.isPrimitiveRoot_of_aeval_eq_zero (hp : p.IsPrimitivePolynomial)
    {L : Type*} [CommRing L] [Nontrivial L] [Algebra K L] {ξ : L} (hξ : aeval ξ p = 0) :
    IsPrimitiveRoot ξ (Nat.card K ^ p.natDegree - 1) :=
  IsPrimitiveRoot.iff_orderOf.mpr ((isPrimitivePolynomial_iff_orderOf_eq hξ).1 hp).2.2

/-- A primitive polynomial of degree `r` over `K` (with `q` elements) has a root in the algebraic
closure that is a primitive `(q ^ r - 1)`-th root of unity. -/
theorem IsPrimitivePolynomial.exists_aeval_eq_zero_isPrimitiveRoot
    (hp : p.IsPrimitivePolynomial) :
    ∃ ξ : AlgebraicClosure K, aeval ξ p = 0 ∧
      IsPrimitiveRoot ξ (Nat.card K ^ p.natDegree - 1) := by
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) p
    (degree_pos_of_irreducible hp.irreducible).ne'
  exact ⟨ξ, hξ, hp.isPrimitiveRoot_of_aeval_eq_zero hξ⟩

variable [Finite K]

/-- A primitive polynomial `p` over `K` (with `q` elements) has `2 ≤ q ^ deg p`. -/
theorem IsPrimitivePolynomial.two_le_card_pow (hp : p.IsPrimitivePolynomial) :
    2 ≤ Nat.card K ^ p.natDegree :=
  one_lt_pow₀ Finite.one_lt_card
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)).ne'

/-- Let `p` be primitive over `K` (with `q` elements). If `a` is an `M`-th root of unity in `K` and
`M ^ 2` divides `q - 1`, then `p.scaleRoots a` is primitive. -/
theorem IsPrimitivePolynomial.scaleRoots (hp : p.IsPrimitivePolynomial) (a : Kˣ) {M : ℕ}
    (ha : (a : K) ^ M = 1) (hM : M ^ 2 ∣ Nat.card K - 1) :
    (p.scaleRoots a).IsPrimitivePolynomial := by
  -- The root `a ξ` has the order `q ^ deg p - 1` of the root `ξ` of `p`, since every prime
  -- dividing the order of `a` divides `(q ^ deg p - 1) / ord a`.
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

end Polynomial

namespace TauCeti.FiniteField

variable {K : Type*} [Field K] [Finite K] {p : K[X]}

/-- With `q = |K|`, the product of the roots of an irreducible polynomial `p` over `K` in a domain
`L` containing a root `ξ` is `ξ ^ (1 + q + ⋯ + q ^ (deg p - 1))`. -/
theorem pow_geom_sum_eq_prod_aroots {L : Type*} [CommRing L] [IsDomain L] [Algebra K L]
    (hp : Irreducible p) {ξ : L} (hξ : aeval ξ p = 0) :
    ξ ^ ∑ i ∈ range p.natDegree, Nat.card K ^ i = (p.aroots L).prod := by
  have : Fintype K := Fintype.ofFinite K
  rw [aroots_eq_map_pow_card_pow hp hξ, ← prod_pow_eq_pow_sum, prod_eq_multiset_prod, range_val,
    Nat.card_eq_fintype_card]

end TauCeti.FiniteField

namespace Polynomial

variable {K : Type*} [Field K] [Finite K] {p : K[X]}

/-- The product of the roots of a primitive polynomial over `K` (with `q` elements) in a domain
containing a root is a primitive `(q - 1)`-th root of unity. -/
theorem IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hp : p.IsPrimitivePolynomial)
    {L : Type*} [CommRing L] [IsDomain L] [Algebra K L] {ξ : L} (hξ : aeval ξ p = 0) :
    IsPrimitiveRoot (p.aroots L).prod (Nat.card K - 1) := by
  rw [← TauCeti.FiniteField.pow_geom_sum_eq_prod_aroots hp.irreducible hξ]
  exact (hp.isPrimitiveRoot_of_aeval_eq_zero hξ).pow (Nat.sub_pos_of_lt hp.two_le_card_pow)
    (geom_sum_mul_of_one_le Nat.card_pos _).symm

/-- Let `p` be primitive of degree `r` over `K` with `q` elements, where every prime factor of `r`
divides `q - 1`, and `4 ∣ q - 1` if `r` is even. For a root `ξ` of `p` in a domain, a prime `l`
and any `u`, the elements `(ξ ^ q ^ a) ^ l ^ u`, `a < r`, are pairwise distinct. -/
theorem IsPrimitivePolynomial.injOn_pow_card_pow_pow_prime_pow (hp : p.IsPrimitivePolynomial)
    {L : Type*} [CommRing L] [IsDomain L] [Algebra K L] {ξ : L} (hξ : aeval ξ p = 0)
    (hdvd : ∀ r, r.Prime → r ∣ p.natDegree → r ∣ Nat.card K - 1)
    (h4 : 2 ∣ p.natDegree → 4 ∣ Nat.card K - 1) {l : ℕ} (hl : l.Prime) (u : ℕ) :
    (Set.Iio p.natDegree).InjOn fun a ↦ (ξ ^ Nat.card K ^ a) ^ l ^ u := by
  have : Fintype K := Fintype.ofFinite K
  simp only [Nat.card_eq_fintype_card] at hdvd h4 ⊢
  have h_prim : IsPrimitiveRoot ξ (Fintype.card K ^ p.natDegree - 1) := by
    simpa only [Nat.card_eq_fintype_card] using hp.isPrimitiveRoot_of_aeval_eq_zero hξ
  -- `ξ ^ l ^ u` still has a minimal polynomial of degree `r`, and the `(ξ ^ q ^ a) ^ l ^ u` are
  -- its Frobenius conjugates.
  have h_deg := TauCeti.FiniteField.natDegree_minpoly_pow_prime_pow u hdvd h4 hl h_prim
  have h_int : IsIntegral K (ξ ^ l ^ u) := IsIntegral.pow ⟨p, hp.monic, hξ⟩ _
  have h_inj := TauCeti.FiniteField.pow_card_pow_injOn_of_aeval_eq_zero
    (minpoly.irreducible h_int) (minpoly.aeval K (ξ ^ l ^ u))
  rw [h_deg, Finset.coe_range, Nat.card_eq_fintype_card] at h_inj
  intro a ha b hb hab
  refine h_inj ha hb ?_
  simpa only [← pow_mul, mul_comm] using hab

end Polynomial
