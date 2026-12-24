/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Index
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
public import TauCeti.FieldTheory.FunctionField.Zeta.Basic
-- Proof-only: a divisor of degree one forces exact constants.
import TauCeti.FieldTheory.FunctionField.Divisor.ConstantField

/-!
# Effective divisors counted by divisor class

Let `F / k` be an algebraic function field over a finite field `k` with `q` elements, and let
`q'` be the number of elements of its full constant field. The coefficients
`A_n = effectiveDivisorCount k F n` of the zeta series count the effective divisors of degree
`n`. Grouping them by divisor class, a class `c` of degree `n ≥ 0` contains
`(q ^ ℓ(c) - 1) / (q' - 1)` effective divisors (`TauCeti.Divisor.natCard_pow_dimClass_sub_one`),
so

`(q' - 1) · A_n = ∑_{c : deg c = n} (q ^ ℓ(c) - 1)`,

a finite sum because there are only finitely many classes of each degree.

Above the canonical degree Riemann–Roch makes the summands constant: if the constant field is
exact and `n ≥ 2g - 1`, every class of degree `n` has `ℓ(c) = n + 1 - g`. The classes of degree
`n` are as many as the class number `h` when some divisor has degree `n`, that is, when the index
of `F` divides `n`, so then

`(q - 1) · A_n = h · (q ^ (n + 1 - g) - 1)`.

Over a finite field the index is one (F. K. Schmidt), so this holds for every `n ≥ 2g - 1`; that
theorem is not used here, and the divisibility is kept as a hypothesis. These formulas are the
input for the rationality of the zeta series: the classes of degree at most `2g - 2` contribute
a polynomial and the classes of larger degree two geometric series. Both counting identities
also hold, with both sides zero, over an infinite constant field, and are stated without a
finiteness hypothesis.

An elliptic function field has genus one, exact constants and index one, so for it
`(q - 1) · A_n = h · (q ^ n - 1)` for every `n ≥ 1`. For `n = 1` this is `A_1 = h`, matching
the bijection between the rational places and `Cl⁰(F)`, as `A_1` is the number of rational
places.

## Main results

* `TauCeti.effectiveDivisorCount_eq_finsum`: `A_n` is the sum over the divisor classes of degree
  `n` of the number of effective divisors in each.
* `TauCeti.natCard_algebraicClosure_sub_one_mul_effectiveDivisorCount`:
  `(q' - 1) · A_n = ∑_{deg c = n} (q ^ ℓ(c) - 1)`.
* `TauCeti.natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le`:
  `(q - 1) · A_n = h · (q ^ (n + 1 - g) - 1)` for `n ≥ 2g - 1` divisible by the index.
* `TauCeti.IsEllipticFunctionField.natCard_sub_one_mul_effectiveDivisorCount`:
  `(q - 1) · A_n = h · (q ^ n - 1)` for an elliptic function field and `n ≥ 1`.
* `TauCeti.IsEllipticFunctionField.placeCount_one_eq_classNumber`: an elliptic function field
  has as many rational places as its class number.

## References

* P. Roquette, *Class field theory in characteristic p, its origin and development*, §4.3.3,
  p. 27 (grouping the effective divisors by classes).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1.
-/

public section

namespace TauCeti

open AlgebraicGeometry Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The effective divisors of degree `n`, grouped by class**: `A_n` is the sum, over the finitely
many divisor classes of degree `n`, of the number of effective divisors in each class. -/
theorem effectiveDivisorCount_eq_finsum (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    effectiveDivisorCount k F n = ∑ᶠ c ∈ ⇑(degreeClass hF) ⁻¹' {(n : ℤ)},
      {E : Divisor k F | 0 ≤ E ∧ (Place.orderSystem hF).divisorClass E = c}.ncard := by
  classical
  have hcls := finite_preimage_degreeClass_singleton hF (finite_ker_degreeClass hF) n
  have heff := (finite_setOf_nonneg_degree_le hF n).subset
    (t := {D : Divisor k F | 0 ≤ D ∧ degree D = (n : ℤ)}) fun _ hD ↦ ⟨hD.1, hD.2.le⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hcls, effectiveDivisorCount_def,
    ← heff.coe_toFinset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := (Place.orderSystem hF).divisorClass)
      (t := hcls.toFinset) fun D hD ↦ by
        rw [Set.Finite.coe_toFinset] at hD
        simpa using hD.2]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hc
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext E
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  -- A divisor in a class of degree `n` has degree `n`.
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [← hc, ← h.2, degreeClass_divisorClass]

/-- **Effective divisor counts as a sum over divisor classes**: with `q` and `q'` the numbers of
elements of `k` and of the full constant field,

`(q' - 1) · A_n = ∑_{c : deg c = n} (q ^ ℓ(c) - 1)`.

Over an exact constant field `q' = q`, and this is `A_n = ∑_c (q ^ ℓ(c) - 1) / (q - 1)`. Over an
infinite constant field both sides are zero. -/
theorem natCard_algebraicClosure_sub_one_mul_effectiveDivisorCount (hF : IsFunctionField k F)
    (n : ℕ) :
    (Nat.card (algebraicClosure k F) - 1) * effectiveDivisorCount k F n =
      ∑ᶠ c ∈ ⇑(degreeClass hF) ⁻¹' {(n : ℤ)}, (Nat.card k ^ dimClass hF c - 1) := by
  rcases finite_or_infinite k with hk | hk
  · have hcls := finite_preimage_degreeClass_singleton hF (finite_ker_degreeClass hF) n
    rw [effectiveDivisorCount_eq_finsum hF, finsum_mem_eq_finite_toFinset_sum _ hcls,
      finsum_mem_eq_finite_toFinset_sum _ hcls, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ (natCard_pow_dimClass_sub_one hF c).symm
  · have : Infinite (algebraicClosure k F) :=
      Infinite.of_injective _ (algebraMap k (algebraicClosure k F)).injective
    rw [Nat.card_eq_zero_of_infinite (α := algebraicClosure k F), Nat.card_eq_zero_of_infinite,
      zero_tsub, zero_mul]
    exact (finsum_mem_eq_zero_of_forall_eq_zero fun c _ ↦
      Nat.sub_eq_zero_of_le (zero_pow_le_one _)).symm

/-- **Effective divisor counts in large degree**: over an exact constant field with `q` elements,
if `n ≥ 2g - 1` and the index of `F` divides `n`, then

`(q - 1) · A_n = h · (q ^ (n + 1 - g) - 1)`,

where `h` is the class number. Every class of degree `n` has `ℓ = n + 1 - g` by Riemann–Roch,
and there are `h` of them. Over a finite field the index is one (F. K. Schmidt), so the
divisibility always holds; it is assumed here. Over an infinite constant field both sides are
zero. -/
theorem natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ n) (hdvd : (index k F : ℤ) ∣ n) :
    (Nat.card k - 1) * effectiveDivisorCount k F n =
      classNumber hF * (Nat.card k ^ (n + 1 - genus k F) - 1) := by
  rcases finite_or_infinite k with hk | hk
  swap
  · rw [Nat.card_eq_zero_of_infinite, zero_tsub, zero_mul,
      Nat.sub_eq_zero_of_le (zero_pow_le_one _), mul_zero]
  have hcls := finite_preimage_degreeClass_singleton hF (finite_ker_degreeClass hF) n
  obtain ⟨D, hD⟩ := (index_dvd_iff_exists_degree_eq hF).mp hdvd
  have hq : Nat.card (algebraicClosure k F) = Nat.card k := by
    have := hF.finiteDimensional_algebraicClosure
    rw [Module.natCard_eq_pow_finrank (K := k),
      isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex, pow_one]
  have hdim : ∀ c ∈ ⇑(degreeClass hF) ⁻¹' {(n : ℤ)}, dimClass hF c = n + 1 - genus k F := by
    intro c hc
    obtain ⟨E, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    rw [Set.mem_preimage, Set.mem_singleton_iff, degreeClass_divisorClass] at hc
    have h := dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
      (D := E) (by rw [hc]; exact hn)
    rw [dimClass_divisorClass]
    omega
  have hsum := natCard_algebraicClosure_sub_one_mul_effectiveDivisorCount hF n
  rw [hq] at hsum
  rw [hsum, finsum_mem_congr rfl fun c hc ↦ by rw [hdim c hc],
    finsum_mem_eq_finite_toFinset_sum _ hcls, Finset.sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ hcls, ← Nat.card_coe_set_eq,
    natCard_preimage_degreeClass_singleton hF hD]

/-- **Effective divisor counts of an elliptic function field**: for `n ≥ 1`,

`(q - 1) · A_n = h · (q ^ n - 1)`,

since an elliptic function field has genus one, exact constants and index one. -/
theorem IsEllipticFunctionField.natCard_sub_one_mul_effectiveDivisorCount
    (hF : IsFunctionField k F) (he : IsEllipticFunctionField k F) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.card k - 1) * effectiveDivisorCount k F n = classNumber hF * (Nat.card k ^ n - 1) := by
  have h := natCard_sub_one_mul_effectiveDivisorCount_of_two_mul_genus_sub_one_le hF
    (isIntegrallyClosedIn_of_exists_divisor_degree_eq_one he.exists_divisor_degree_eq_one)
    (n := n) (by rw [he.genus_eq_one]; omega)
    (by rw [index_eq_one_iff.mpr he.exists_divisor_degree_eq_one]; exact one_dvd _)
  rwa [he.genus_eq_one, Nat.add_sub_cancel] at h

/-- **An elliptic function field has `h` rational places**: the places of degree one are in
bijection with `Cl⁰(F)` (`TauCeti.Place.degreeOneEquivDegreeZeroClassGroup`). By
`TauCeti.effectiveDivisorCount_one` this is also `A_1 = h`, the case `n = 1` of
`TauCeti.IsEllipticFunctionField.natCard_sub_one_mul_effectiveDivisorCount`. -/
theorem IsEllipticFunctionField.placeCount_one_eq_classNumber (hF : IsFunctionField k F)
    (he : IsEllipticFunctionField k F) : placeCount k F 1 = classNumber hF := by
  obtain ⟨P₀, hP₀⟩ := he.exists_place_degree_eq_one hF
    (isIntegrallyClosedIn_of_exists_divisor_degree_eq_one he.exists_divisor_degree_eq_one)
  rw [placeCount_def, classNumber_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Place.degreeOneEquivDegreeZeroClassGroup hF he.genus_eq_one hP₀)

end TauCeti
