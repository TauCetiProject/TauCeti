/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.Polynomial.Order.Irreducible
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Irreducible polynomials of prescribed order

An irreducible polynomial has the order of any of its roots. When the characteristic does
not divide `e`, the irreducibles of order `e` are precisely the factors of the `e`-th cyclotomic
polynomial. Over a finite field of size `q`, they all have degree the order of `q` modulo `e`.
Their number in a given positive degree, weighted by that degree, is thus either `φ e` or zero.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Theorems 3.3 and 3.5 and
  Corollary 3.4, pp. 84–85.
-/

public section

namespace Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] {f : K[X]}

/-- For an irreducible polynomial with nonzero constant term over a field of size `q`,
its degree divides `n` precisely when its order divides `q ^ n - 1`. -/
theorem natDegree_dvd_iff_order_dvd_card_pow_sub_one [Finite K] (hf : Irreducible f)
    (hc : f.coeff 0 ≠ 0) {n : ℕ} :
    f.natDegree ∣ n ↔ f.order ∣ Nat.card K ^ n - 1 := by
  classical
  let := Fintype.ofFinite K
  let := Fintype.fieldOfDomain K
  have hX : IsCoprime f X := by
    rw [hf.coprime_iff_not_dvd, hf.dvd_comm irreducible_X, X_dvd_iff]
    exact hc
  have hpow : X ^ Nat.card K ^ n - X = (X ^ (Nat.card K ^ n - 1) - 1) * (X : K[X]) := by
    rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (pow_pos Nat.card_pos _), one_mul]
  rw [hf.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, hpow, ← dvd_X_pow_sub_one_iff_order_dvd]
  exact hX.dvd_mul_right_iff

/-- The order of an irreducible polynomial of degree `m` with nonzero constant term divides
`q ^ m - 1`. For infinite fields the right side is zero. -/
theorem order_dvd_card_pow_sub_one (hf : Irreducible f) (hc : f.coeff 0 ≠ 0) :
    f.order ∣ Nat.card K ^ f.natDegree - 1 := by
  cases finite_or_infinite K
  · exact (natDegree_dvd_iff_order_dvd_card_pow_sub_one hf hc).mp dvd_rfl
  · rw [Nat.card_eq_zero_of_infinite]
    by_cases hd : f.natDegree = 0 <;> simp [hd]

/-- Over a field with `q` elements, the degree of an irreducible polynomial with nonzero
constant coefficient is the multiplicative order of `q` modulo the polynomial's order. -/
theorem natDegree_eq_orderOf_card [Finite K] (hf : Irreducible f) (hc : f.coeff 0 ≠ 0) :
    f.natDegree = orderOf (Nat.card K : ZMod f.order) := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [natDegree_dvd_iff_order_dvd_card_pow_sub_one hf hc, orderOf_dvd_iff_pow_eq_one,
    ← Nat.cast_pow, eq_comm (a := (_ : ZMod f.order)), ← Nat.cast_one (R := ZMod f.order),
    ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' (pow_pos Nat.card_pos _)]

open UniqueFactorizationMonoid

/-- **The number of monic irreducibles of a given order.** Over a field of size `q`, the
number of degree-`m` monic irreducibles of order `e` with nonzero constant term, multiplied
by `m > 0`, is `φ e` if `m` is the order of `q` modulo `e`, and zero otherwise. -/
theorem natDegree_mul_ncard_order_eq (K : Type*) [CommRing K] [IsDomain K] [Finite K] {m : ℕ}
    (hm : 0 < m) (e : ℕ) :
    m * {f ∈ monicIrreduciblesOfDegree K m | f.coeff 0 ≠ 0 ∧ f.order = e}.ncard =
      if m = orderOf (Nat.card K : ZMod e) then e.totient else 0 := by
  classical
  let := Fintype.ofFinite K
  let := Fintype.fieldOfDomain K
  split_ifs with h
  · have hcop := (ZMod.isUnit_iff_coprime (Nat.card K) e).mp
      (orderOf_ne_zero_iff.mp (h ▸ hm.ne')).isUnit
    have : NeZero (e : K) := by
      exact ⟨(ne_zero_or_ne_zero_of_nat_coprime hcop).resolve_left
        (by rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]; simp)⟩
    let S := (normalizedFactors (cyclotomic e K)).toFinset
    have hS (g : K[X]) : g ∈ S ↔ Irreducible g ∧ g.Monic ∧ g.order = e := by
      unfold S
      rw [Multiset.mem_toFinset,
        Polynomial.mem_normalizedFactors_iff (cyclotomic_ne_zero e K)]
      exact and_congr_right fun hi ↦ and_congr_right fun _ ↦ (order_eq_iff_dvd_cyclotomic hi).symm
    have hc (g : K[X]) (hg : g ∈ S) : g.coeff 0 ≠ 0 := by
      rw [Ne, ← Polynomial.order_eq_zero_iff, ((hS g).mp hg).2.2]
      exact (NeZero.of_neZero_natCast K).out
    have hd (g : K[X]) (hg : g ∈ S) : g.natDegree = m := by
      obtain ⟨hi, _, ho⟩ := (hS g).mp hg
      rw [natDegree_eq_orderOf_card hi (hc g hg), ho, h]
    have heq : {f ∈ monicIrreduciblesOfDegree K m | f.coeff 0 ≠ 0 ∧ f.order = e} = ↑S := by
      ext g
      rw [Set.mem_ofPred_eq, mem_monicIrreduciblesOfDegree_iff, Finset.mem_coe]
      refine ⟨fun ⟨⟨hmo, hi, _⟩, _, ho⟩ ↦ (hS g).mpr ⟨hi, hmo, ho⟩, fun hg ↦ ?_⟩
      obtain ⟨hi, hmo, ho⟩ := (hS g).mp hg
      exact ⟨⟨hmo, hi, hd g hg⟩, hc g hg, ho⟩
    rw [heq, Set.ncard_coe_finset, mul_comm, ← Finset.sum_const_nat hd,
      sum_natDegree_toFinset_normalizedFactors (squarefree_cyclotomic e K), natDegree_cyclotomic]
  · have hempty : {f ∈ monicIrreduciblesOfDegree K m | f.coeff 0 ≠ 0 ∧ f.order = e} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro g ⟨hg, hc, ho⟩
      obtain ⟨_, hi, hd⟩ := mem_monicIrreduciblesOfDegree_iff.mp hg
      exact h (by rw [← hd, natDegree_eq_orderOf_card hi hc, ho])
    rw [hempty, Set.ncard_empty, mul_zero]

end Polynomial
