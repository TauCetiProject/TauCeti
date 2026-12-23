/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Distances from roots of unity to one

In an ultrametric normed field, primitive roots of the same order have the same distance
from one, so factoring the cyclotomic polynomial at one computes a power of that distance
(`IsPrimitiveRoot.norm'_sub_one_eq` and `IsPrimitiveRoot.norm'_sub_one_pow_totient`, in
`TauCeti.RingTheory.RootsOfUnity.Ultrametric`). In prime order `p`, this gives
`‖ζ - 1‖ ^ (p - 1) = ‖p‖`, the identity used to compute the radius of cyclotomic translations in
p-adic analysis.

More generally, the cyclotomic polynomial of order `p ^ (k + 1)` takes the value `p` at one, and
that of an order other than one and a prime power takes the value one. So a primitive root of
order `p ^ (k + 1)` satisfies `‖ζ - 1‖ ^ φ(p ^ (k + 1)) = ‖p‖`, and one whose order is neither
one nor a prime power lies at distance one from one. If moreover `‖p‖ < 1`, every other prime has
norm one, and these combine into the lower bound `‖p‖ ≤ ‖ζ - 1‖ ^ (p - 1)` for every root of unity
`ζ ≠ 1`. Over `ℚ_[p]` and its extensions, where `‖p‖ = p⁻¹`, this is the classical bound
`|ζ - 1| ≥ p ^ (-1 / (p - 1))`: the open ball of that radius about one contains no root of unity
other than one. This is the cyclotomic input to the congruence argument of Borel showing that
arithmetic groups have neat subgroups of finite index (see Milne, Proposition 3.5).

The factorization and the enumeration of primitive roots are Mathlib's
`Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots` and
`IsPrimitiveRoot.card_primitiveRoots`; the values at one are Mathlib's
`Polynomial.eval_one_cyclotomic_prime_pow` and `Polynomial.eval_one_cyclotomic_of_not_isPrimePow`.

A square root `i` of `-1` is a fourth root of unity, so it has norm one in any normed ring whose
norm is multiplicative (`TauCeti.norm_eq_one_of_sq_eq_neg_one`), and in a nonarchimedean normed
field it lies in the valuation ring (`TauCeti.mem_integer_of_sq_eq_neg_one`).

## Main results

* `IsPrimitiveRoot.norm'_sub_one_pow_totient` (in `TauCeti.RingTheory.RootsOfUnity.Ultrametric`):
  `‖ζ - 1‖ ^ φ(n)` is the norm of the value of the `n`th cyclotomic polynomial at one, and
  `IsPrimitiveRoot.norm'_sub_one_pow_totient_prime_pow`: in order `p ^ (k + 1)` it is `‖p‖`.
* `IsPrimitiveRoot.norm_sub_one_eq_one_of_ne_pow`: if `‖p‖ < 1`, a primitive root whose order is
  not a power of `p` lies at distance one from one.
* `IsPrimitiveRoot.norm_natCast_le_norm_sub_one_pow`: if `‖p‖ < 1`, then
  `‖p‖ ≤ ‖ζ - 1‖ ^ (p - 1)` for every primitive root of order `n ≠ 1`.
* `IsOfFinOrder.eq_one_of_norm_sub_one_pow_lt`: a root of unity with
  `‖ζ - 1‖ ^ (p - 1) < ‖p‖` is one.
* `TauCeti.norm_sub_eq_one_of_forall_pow_prime_pow_ne`: if `‖ℓ‖ < 1` for a prime `ℓ` and `x, y`
  have finite order, then `‖x - y‖ = 1` as soon as `x ^ ℓ ^ u ≠ y ^ ℓ ^ u` for every `u`.
* `TauCeti.norm_eq_one_of_sq_eq_neg_one`, `TauCeti.mem_integer_of_sq_eq_neg_one`: a square root
  of `-1` has norm one and lies in the valuation ring.

## Provenance

`TauCeti.norm_sub_eq_one_of_forall_pow_prime_pow_ne` is adapted from
`New.Selmer.norm_pow_sub_pow_eq_one`
(`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean`) of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from two powers of one element of `PadicAlgCl ℓ` to two
elements of finite order in an ultrametric normed field.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §3, Proposition 3.5.
-/

public section

namespace IsPrimitiveRoot

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {n : ℕ} [NeZero n] {ζ ξ : K}

/-- In prime order, the `(p - 1)`st power of the distance from a primitive root to one
is the norm of `p`. This includes order two and requires no completeness hypothesis. -/
theorem norm_sub_one_pow_prime_sub_one {p : ℕ} [Fact p.Prime]
    (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = ‖(p : K)‖ := by
  simpa [Nat.totient_prime (Fact.out : p.Prime), Polynomial.eval_one_cyclotomic_prime]
    using hζ.norm'_sub_one_pow_totient (NeZero.ne p)

/-- A primitive root whose order is neither one nor a prime power lies at distance one from
one, since the cyclotomic polynomial of such an order takes the value one at one. -/
theorem norm_sub_one_eq_one_of_not_isPrimePow (hζ : IsPrimitiveRoot ζ n) (hn1 : n ≠ 1)
    (hn : ¬IsPrimePow n) : ‖ζ - 1‖ = 1 := by
  have h := hζ.norm'_sub_one_pow_totient (NeZero.ne n)
  rw [Polynomial.eval_one_cyclotomic_of_not_isPrimePow hn1 hn, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.totient_pos.2 (NeZero.pos n)).ne').1 h

/-- If a prime `p` has norm less than one, a primitive root whose order is not a power of `p`
lies at distance one from one. This covers both a nontrivial order prime to `p` and an order
with a nontrivial part prime to `p`. -/
theorem norm_sub_one_eq_one_of_ne_pow {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (hζ : IsPrimitiveRoot ζ n) (hn : ∀ k, n ≠ p ^ k) : ‖ζ - 1‖ = 1 := by
  by_cases hpow : IsPrimePow n
  · obtain ⟨q, k, hq, hk, rfl⟩ := hpow
    have hq' : q.Prime := Nat.prime_iff.mpr hq
    have : Fact q.Prime := ⟨hq'⟩
    have hqp : q ≠ p := by
      rintro rfl
      exact hn k rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have h := hζ.norm'_sub_one_pow_totient_prime_pow
    rw [IsUltrametricDist.norm_natCast_eq_one_of_coprime hpK
      ((Nat.coprime_primes hp hq').2 hqp.symm)] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.totient_pos.2 (NeZero.pos _)).ne').1 h
  · exact hζ.norm_sub_one_eq_one_of_not_isPrimePow (fun h ↦ hn 0 (by simpa using h)) hpow

/-- **Distance of roots of unity from one.** If a prime `p` has norm less than one, every
primitive root of unity `ζ` of order `n ≠ 1` satisfies `‖p‖ ≤ ‖ζ - 1‖ ^ (p - 1)`. When `‖p‖ = p⁻¹`,
as over `ℚ_[p]` and its extensions, this says `‖ζ - 1‖ ≥ p ^ (-1 / (p - 1))`. -/
theorem norm_natCast_le_norm_sub_one_pow {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1)
    (hζ : IsPrimitiveRoot ζ n) (hn1 : n ≠ 1) : ‖(p : K)‖ ≤ ‖ζ - 1‖ ^ (p - 1) := by
  by_cases hpow : ∃ k, n = p ^ k
  · obtain ⟨k, rfl⟩ := hpow
    have hk : k ≠ 0 := by
      rintro rfl
      exact hn1 (pow_zero p)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
    have : Fact p.Prime := ⟨hp⟩
    have hle : ‖ζ - 1‖ ≤ 1 := Subring.mem_unitClosedBall.1 <| sub_mem
      (Subring.mem_unitClosedBall.2 (hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le) (one_mem _)
    rw [← hζ.norm'_sub_one_pow_totient_prime_pow, Nat.totient_prime_pow_succ hp]
    exact pow_le_pow_of_le_one (norm_nonneg _) hle
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos k))
  · rw [hζ.norm_sub_one_eq_one_of_ne_pow hp hpK (not_exists.mp hpow), one_pow]
    exact hpK.le

end IsPrimitiveRoot

/-- **Roots of unity near one are trivial.** If a prime `p` has norm less than one, the only
root of unity `ζ` with `‖ζ - 1‖ ^ (p - 1) < ‖p‖` is `1`. When `‖p‖ = p⁻¹` the condition says
that `ζ` lies in the open ball of radius `p ^ (-1 / (p - 1))` about one. -/
theorem IsOfFinOrder.eq_one_of_norm_sub_one_pow_lt {K : Type*} [NormedField K]
    [IsUltrametricDist K] {p : ℕ} (hp : p.Prime) (hpK : ‖(p : K)‖ < 1) {ζ : K}
    (hζ : IsOfFinOrder ζ) (h : ‖ζ - 1‖ ^ (p - 1) < ‖(p : K)‖) : ζ = 1 := by
  have : NeZero (orderOf ζ) := ⟨hζ.orderOf_pos.ne'⟩
  by_contra hne
  exact ((IsPrimitiveRoot.orderOf ζ).norm_natCast_le_norm_sub_one_pow hp hpK
    (by rwa [Ne, orderOf_eq_one_iff])).not_gt h

namespace TauCeti

/-- A square root `i` of `-1` in a normed ring with multiplicative norm has norm one. -/
theorem norm_eq_one_of_sq_eq_neg_one {R : Type*} [NormedRing R] [NormMulClass R] [NormOneClass R]
    {i : R} (hi : i ^ 2 = -1) : ‖i‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).mp (by rw [← norm_pow, hi, norm_neg,
    norm_one])

/-- A square root `i` of `-1` in a nonarchimedean normed field lies in its valuation ring. -/
theorem mem_integer_of_sq_eq_neg_one {K : Type*} [NormedField K] [IsUltrametricDist K] {i : K}
    (hi : i ^ 2 = -1) : i ∈ (NormedField.valuation (K := K)).integer := by
  rw [Valuation.mem_integer_iff, NormedField.valuation_apply, ← NNReal.coe_le_one, coe_nnNorm,
    norm_eq_one_of_sq_eq_neg_one hi]

/-- Let `K` be an ultrametric normed field in which the prime `ℓ` has norm `< 1`, and `x, y ∈ K`
of finite order. If `x` and `y` stay distinct after raising to every power `ℓ ^ u`, then
`‖x - y‖ = 1`. -/
theorem norm_sub_eq_one_of_forall_pow_prime_pow_ne {K : Type*} [NormedField K]
    [IsUltrametricDist K] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓK : ‖(ℓ : K)‖ < 1) {x y : K}
    (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) (h_ne : ∀ u : ℕ, x ^ ℓ ^ u ≠ y ^ ℓ ^ u) :
    ‖x - y‖ = 1 := by
  have hy1 : ‖y‖ = 1 := hy.norm_eq_one
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy1]; exact one_ne_zero)
  -- `z = x / y` is a root of unity whose order is not a power of `ℓ`.
  set z := x / y with hz_def
  have hz : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨orderOf x * orderOf y,
    Nat.mul_pos hx.orderOf_pos hy.orderOf_pos, by
      rw [hz_def, div_pow, pow_mul, pow_orderOf_eq_one, one_pow, mul_comm, pow_mul,
        pow_orderOf_eq_one, one_pow, div_one]⟩
  have : NeZero (orderOf z) := ⟨hz.orderOf_pos.ne'⟩
  have h1 : ‖z - 1‖ = 1 := IsPrimitiveRoot.norm_sub_one_eq_one_of_ne_pow hℓ hℓK
    (IsPrimitiveRoot.orderOf z) fun u hu ↦ h_ne u <| by
      have h := pow_orderOf_eq_one z
      rwa [hu, hz_def, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy0)] at h
  rw [show x - y = (z - 1) * y by rw [sub_mul, one_mul, div_mul_cancel₀ _ hy0], norm_mul, h1, hy1,
    one_mul]

end TauCeti
