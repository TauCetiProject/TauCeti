/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Exponent
public import TauCeti.RingTheory.RootsOfUnity.PPower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The odd primary parts of `w_i(F)`

Let `F` be a field, `ℓ` an odd prime different from the characteristic of `F`, and `i ≠ 0` an
integer. Put `r = [F(μ_ℓ) : F]`, and let `ℓ ^ a` be the largest order of a root of unity of
`ℓ`-power order in `F(μ_ℓ)`, assuming there is one. Then the `ℓ`-primary part of
`W_i(F) = H⁰(F, ℚ/ℤ(i))` has order `ℓ ^ (a + v_ℓ(i))` if `r` divides `i`, and is trivial otherwise.

The extension `F(μ_{ℓ^ν}) / F` is cyclic, as `ℓ` is odd, and has degree `r ℓ ^ (ν - a)` for
`ν ≥ a`. The formula follows from the exponent criterion
`TauCeti.WInvariant.torsionBy_le_iff_exponent_dvd`, as `r` divides `ℓ - 1`. For `ℓ = 2` the Galois
groups need not be cyclic, and the formula fails. If `F(μ_ℓ)` contains all roots of unity of
`ℓ`-power order, the `ℓ`-primary part is infinite or trivial, see
`TauCeti.WInvariant.infinite_primary` and `TauCeti.WInvariant.primary_eq_bot_iff`.

For a number field `F`, the exponent `a` is the exponent of `ℓ` in the number of roots of unity of
`F(μ_ℓ)`. If the cyclotomic polynomial `Φ_{ℓ ^ 2}` is irreducible over `F`, for instance if `F` is a
number field with discriminant prime to `ℓ`, such as `ℚ`, then `r = ℓ - 1` and `a = 1`. This
determines `w_i(F)` for a number field `F` up to the primary parts at `2` and at the primes dividing
the discriminant.

## Main results

* `TauCeti.WInvariant.torsionBy_prime_pow_le_iff`: for `ν ≥ 1`, `W_i(F)` contains the `ℓ ^ ν`-th
  roots of unity exactly when `r ℓ ^ (ν - a)` divides `i`.
* `TauCeti.WInvariant.natCard_primary_of_odd`: the order of the `ℓ`-primary part of `W_i(F)`.
* `TauCeti.WInvariant.natCard_primary_eq_ite_natCard_pPowerRootsOfUnity`: the same order, in terms
  of the number of roots of unity of `ℓ`-power order of `F(μ_ℓ)`.
* `TauCeti.WInvariant.natCard_primary_of_irreducible_cyclotomic`: the case where `Φ_{ℓ ^ 2}` is
  irreducible over `F`.
* `TauCeti.WInvariant.natCard_primary_of_numberField`,
  `TauCeti.WInvariant.natCard_primary_of_coprime_discr`, `TauCeti.WInvariant.natCard_primary_rat`:
  the cases of a number field, of a number field with discriminant prime to `ℓ`, and of `ℚ`.
* `TauCeti.WInvariant.primary_eq_bot_iff_of_coprime_discr`: for a number field with discriminant
  prime to `ℓ`, the `ℓ`-primary part is trivial exactly when `ℓ - 1` does not divide `i`.
* `TauCeti.WInvariant.dvd_wInvariant_iff_of_coprime_discr`: for such a field, `ℓ` divides `w_i(F)`
  exactly when `ℓ - 1` divides `i`.
* `TauCeti.wInvariant_eq_prod_primary_mul_prod_of_coprime_discr`: the product formula for `w_i(F)`
  for a number field `F`, in terms of the primary parts at `2` and at the primes dividing the
  discriminant.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.2 and
  Example 2.1.2.
-/

public section

open NumberField.Units Polynomial

namespace TauCeti

namespace WInvariant

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Normal F K] {i : ℤ} {ℓ : ℕ}
  [Fact ℓ.Prime]

/-- Let `ℓ` be an odd prime and `E` an `ℓ`-th cyclotomic extension of `F` with a primitive
`ℓ ^ a`-th but no primitive `ℓ ^ (a + 1)`-th root of unity. For `ν ≥ 1`, the `ℓ ^ ν`-th roots of
unity all lie in `W_i(F)` exactly when `[E : F] * ℓ ^ (ν - a)` divides `i`. -/
theorem torsionBy_prime_pow_le_iff (hℓ : ℓ ≠ 2) (E : Type*) [Field E] [Algebra F E]
    [IsCyclotomicExtension {ℓ} F E] {a : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (ℓ ^ a))
    (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (ℓ ^ (a + 1))) {ν : ℕ} (hν : ν ≠ 0)
    [HasEnoughRootsOfUnity K (ℓ ^ ν)] :
    Submodule.torsionBy ℤ _ ((ℓ ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ((Module.finrank F E * ℓ ^ (ν - a) : ℕ) : ℤ) ∣ i := by
  have hp : ℓ.Prime := Fact.out
  have : IsCyclotomicExtension {ℓ ^ 1} F E := by rwa [pow_one]
  have : IsCyclic (ZMod (ℓ ^ ν))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hp hℓ ν
  have : NeZero (ℓ ^ ν) := ⟨pow_ne_zero ν hp.ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (ℓ ^ ν)
  let L := IntermediateField.adjoin F {ξ}
  have : IsCyclotomicExtension {ℓ ^ ν} F L := hξ.intermediateField_adjoin_isCyclotomicExtension F
  have := IsCyclotomicExtension.isCyclic_aut (n := ℓ ^ ν) F L
  exact torsionBy_prime_pow_le_iff_of_isCyclic hp one_ne_zero (absurd · hℓ)
    (Nat.one_le_iff_ne_zero.2 hν) E hζ hmax L

/-- **The odd primary parts of `W_i(F)`.** Let `ℓ` be an odd prime and `E` an `ℓ`-th cyclotomic
extension of `F` with a primitive `ℓ ^ a`-th but no primitive `ℓ ^ (a + 1)`-th root of unity. For
`i ≠ 0`, the `ℓ`-primary part of `W_i(F)` has order `ℓ ^ (a + v_ℓ(i))` if `[E : F]` divides `i`, and
is trivial otherwise. -/
theorem natCard_primary_of_odd [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (E : Type*)
    [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] {a : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (ℓ ^ (a + 1)))
    (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if (Module.finrank F E : ℤ) ∣ i then ℓ ^ (a + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  split_ifs with h
  · -- The degree `[E : F]` divides `ℓ - 1`, so it is prime to `ℓ`.
    have hcop : (Module.finrank F E).Coprime ℓ := by
      have hdvd := IsCyclotomicExtension.finrank_dvd_totient (n := ℓ) F E
      rw [Nat.totient_prime hp] at hdvd
      exact ((Nat.coprime_self_sub_left hp.one_le).2 (Nat.coprime_one_left ℓ)).coprime_dvd_left hdvd
    have ha : a ≠ 0 := IsCyclotomicExtension.ne_zero_of_forall_not_isPrimitiveRoot F hmax
    refine natCard_primary_eq_pow_add_padicValInt hi fun m _ ↦ ?_
    rw [torsionBy_prime_pow_le_iff hℓ E hζ hmax (by omega), Nat.add_sub_cancel_left, Nat.cast_mul]
    exact ⟨(dvd_mul_left _ _).trans, (hcop.pow_right m).isCoprime.mul_dvd h⟩
  · have : HasEnoughRootsOfUnity K ℓ := by simpa using ‹∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)› 1
    rw [(primary_eq_bot_iff E).2 h, Nat.card_unique]

/-- **The odd primary parts of `w_i(F)` in terms of the roots of unity of `F(μ_ℓ)`.** Let `ℓ` be an
odd prime different from the characteristic of `F` such that `K` contains all roots of unity of
`ℓ`-power order. Let `E = F(μ_ℓ)` and `i ≠ 0`. The `ℓ`-primary part of `W_i(F)` has order
`#μ_{ℓ^∞}(E) * ℓ ^ v_ℓ(i)` if `[E : F]` divides `i`, and is trivial otherwise. If `μ_{ℓ^∞}(E)` is
infinite and `[E : F]` divides `i`, both sides are `0`. -/
theorem natCard_primary_eq_ite_natCard_pPowerRootsOfUnity [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (hℓ : ℓ ≠ 2) (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) = if (Module.finrank F E : ℤ) ∣ i then
      Nat.card (pPowerRootsOfUnity ℓ E) * ℓ ^ padicValInt ℓ i else 1 := by
  have hp : ℓ.Prime := Fact.out
  by_cases hE : ∃ n, ∀ ζ : E, ¬ IsPrimitiveRoot ζ (ℓ ^ n)
  · obtain ⟨a, ha, hmax⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (fun h ↦ h 1 (by simp)) hE
    obtain ⟨ζ, hζ⟩ := not_forall_not.1 ha
    rw [natCard_primary_of_odd hℓ E hζ hmax hi, pow_add,
      pPowerRootsOfUnity_eq_rootsOfUnity_of_forall_not_isPrimitiveRoot hp hmax,
      hζ.card_rootsOfUnity]
  · have : Infinite (pPowerRootsOfUnity ℓ E) :=
      not_finite_iff_infinite.1 ((finite_pPowerRootsOfUnity_iff hp).not.2 hE)
    have : HasEnoughRootsOfUnity K ℓ := by simpa using ‹∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)› 1
    push Not at hE
    split_ifs with h
    · have := infinite_primary (K := K) E hE h
      rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite, zero_mul]
    · rw [(primary_eq_bot_iff E).2 h, Nat.card_unique]

/-- **The odd primary parts of `w_i(F)` when `Φ_{ℓ ^ 2}` is irreducible over `F`.** Let `ℓ` be an
odd prime such that the cyclotomic polynomial `Φ_{ℓ ^ 2}` is irreducible over `F`. For `i ≠ 0`, the
`ℓ`-primary part of `W_i(F)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial
otherwise. -/
theorem natCard_primary_of_irreducible_cyclotomic
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (h : Irreducible (cyclotomic (ℓ ^ 2) F))
    (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  have h1 : Irreducible (cyclotomic ℓ F) := by
    simpa using irreducible_cyclotomic_pow_mono ℓ (by norm_num : 1 ≤ 2) h
  have : NeZero (ℓ : F) := ⟨natCast_ne_zero_of_irreducible_cyclotomic hℓ h1⟩
  let E := CyclotomicField ℓ F
  have : IsCyclotomicExtension {ℓ} F E := CyclotomicField.isCyclotomicExtension _ _
  have hE : Module.finrank F E = ℓ - 1 := by
    rw [IsCyclotomicExtension.finrank E h1, Nat.totient_prime hp]
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot F E (Set.mem_singleton ℓ) hp.ne_zero
  have hmax := IsCyclotomicExtension.not_isPrimitiveRoot_of_finrank_mul_totient_lt (m := ℓ) h (by
    rw [Module.finrank_self, one_mul, Nat.totient_prime_pow_succ hp, pow_one, Nat.totient_prime hp]
    exact lt_mul_left (Nat.sub_pos_of_lt hp.one_lt) hp.one_lt) E
  rw [natCard_primary_of_odd hℓ E (a := 1) (by simpa using hζ) hmax hi, hE]

/-- **The odd primary parts of `w_i(F)` for a number field `F`.** Let `ℓ` be an odd prime,
`E = F(μ_ℓ)` and `i ≠ 0`. The `ℓ`-primary part of `W_i(F)` has order `ℓ ^ (a + v_ℓ(i))` if `[E : F]`
divides `i`, where `ℓ ^ a` is the exact power of `ℓ` dividing the number of roots of unity of `E`,
and is trivial otherwise. -/
theorem natCard_primary_of_numberField [NumberField F] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (hℓ : ℓ ≠ 2) (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {ℓ} F E] (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) = if (Module.finrank F E : ℤ) ∣ i then
      ℓ ^ ((torsionOrder E).factorization ℓ + padicValInt ℓ i) else 1 := by
  have : NumberField E := IsCyclotomicExtension.numberField {ℓ} F E
  have key {m : ℕ} := NumberField.Units.exists_isPrimitiveRoot_pow_iff_le_factorization (K := E)
    (Fact.out : ℓ.Prime) (m := m)
  obtain ⟨ζ, hζ⟩ := key.2 le_rfl
  exact natCard_primary_of_odd hℓ E hζ (fun ξ hξ ↦ Nat.not_succ_le_self _ (key.1 ⟨ξ, hξ⟩)) hi

/-- **When the `ℓ`-primary part vanishes, for a number field unramified at `ℓ`.** Let `F` be a
number field whose discriminant is prime to the prime `ℓ`. The `ℓ`-primary part of `W_i(F)` is
trivial exactly when `ℓ - 1` does not divide `i`. -/
theorem primary_eq_bot_iff_of_coprime_discr [NumberField F] [HasEnoughRootsOfUnity K ℓ]
    (hd : (NumberField.discr F).natAbs.Coprime ℓ) :
    primary F K i ℓ = ⊥ ↔ ¬ ((ℓ - 1 : ℕ) : ℤ) ∣ i := by
  let E := CyclotomicField ℓ F
  have : IsCyclotomicExtension {ℓ} F E := CyclotomicField.isCyclotomicExtension _ _
  rw [primary_eq_bot_iff E, IsCyclotomicExtension.finrank_eq_totient F E ℓ hd,
    Nat.totient_prime Fact.out]

/-- **The prime divisors of `w_i(F)`, for a number field unramified at `ℓ`.** Let `F` be a number
field whose discriminant is prime to the prime `ℓ`. Then `ℓ` divides `w_i(F)` exactly when `ℓ - 1`
divides `i`. This includes `ℓ = 2`, and also `i = 0`. -/
theorem dvd_wInvariant_iff_of_coprime_discr [NumberField F] [HasEnoughRootsOfUnity K ℓ]
    (hd : (NumberField.discr F).natAbs.Coprime ℓ) :
    ℓ ∣ wInvariant F K i ↔ ((ℓ - 1 : ℕ) : ℤ) ∣ i := by
  by_cases hfin : Finite (WInvariant F K i)
  · let E := CyclotomicField ℓ F
    have : IsCyclotomicExtension {ℓ} F E := CyclotomicField.isCyclotomicExtension _ _
    have hcyc : IsCyclic (ZMod ℓ)ˣ := ZMod.isCyclic_units_prime Fact.out
    have := IsCyclotomicExtension.isCyclic_aut (n := ℓ) F E
    have := IsCyclotomicExtension.isGalois {ℓ} F E
    rw [dvd_wInvariant_iff E, IsCyclic.exponent_eq_card, IsGalois.card_aut_eq_finrank,
      IsCyclotomicExtension.finrank_eq_totient F E ℓ hd, Nat.totient_prime Fact.out]
  · -- If `W_i(F)` is infinite, then `i = 0` and `w_i(F) = 0`.
    obtain rfl : i = 0 := by_contra fun hi ↦ hfin (finite_of_numberField F K hi)
    have : Infinite (WInvariant F K 0) := not_finite_iff_infinite.1 hfin
    rw [wInvariant_def, Nat.card_eq_zero_of_infinite]
    simp

/-- **The odd primary parts of `w_i(F)` for a number field unramified at `ℓ`.** Let `ℓ` be an odd
prime, `F` a number field whose discriminant is prime to `ℓ`, and `i ≠ 0`. The `ℓ`-primary part of
`W_i(F)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_of_coprime_discr [NumberField F] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (hd : (NumberField.discr F).natAbs.Coprime ℓ) (hℓ : ℓ ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 := by
  have : NeZero (ℓ ^ 2) := ⟨pow_ne_zero 2 (Fact.out : ℓ.Prime).ne_zero⟩
  let E := CyclotomicField (ℓ ^ 2) F
  have : IsCyclotomicExtension {ℓ ^ 2} F E := CyclotomicField.isCyclotomicExtension _ _
  exact natCard_primary_of_irreducible_cyclotomic hℓ
    (IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank F E
      (IsCyclotomicExtension.finrank_eq_totient F E (ℓ ^ 2) (hd.pow_right 2)).ge) hi

/-- **The odd primary parts of `w_i(ℚ)`.** For an odd prime `ℓ` and `i ≠ 0`, the `ℓ`-primary part of
`W_i(ℚ)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_rat (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary ℚ K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 :=
  natCard_primary_of_irreducible_cyclotomic hℓ (cyclotomic.irreducible_rat (NeZero.pos _)) hi

end WInvariant

/-- **The product formula for `w_i(F)`.** Let `F` be a number field and `S` a finite set of primes
that contains `2` and all primes dividing the discriminant of `F`. Then `w_i(F)` is the product of
the orders of the `ℓ`-primary parts for `ℓ ∈ S` and of the powers `ℓ ^ (1 + v_ℓ(i))` for the primes
`ℓ ∉ S` such that `ℓ - 1` divides `i`. For `i ≠ 0`, these primes satisfy `ℓ ≤ |i| + 1`. For `i = 0`
both sides are `0`, as the `2`-primary part is infinite. -/
theorem wInvariant_eq_prod_primary_mul_prod_of_coprime_discr {F K : Type*} [Field F] [NumberField F]
    [Field K] [Algebra F K] [Normal F K] [∀ n : ℕ+, HasEnoughRootsOfUnity K n] {i : ℤ}
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) (h2 : 2 ∈ S)
    (hd : ∀ ℓ, ℓ.Prime → ℓ ∉ S → (NumberField.discr F).natAbs.Coprime ℓ) :
    wInvariant F K i = (∏ ℓ ∈ S, Nat.card (WInvariant.primary F K i ℓ)) *
      ∏ ℓ ∈ Finset.range (i.natAbs + 2) with ℓ.Prime ∧ ℓ ∉ S ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i,
        ℓ ^ (1 + padicValInt ℓ i) := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  obtain rfl | hi := eq_or_ne i 0
  · -- The group `W_0(F)` contains all roots of unity of two-power order.
    have hinf : Infinite (WInvariant.primary F K 0 2) := by
      rw [← not_finite_iff_infinite, WInvariant.finite_primary_iff]
      simp [WInvariant.zero_eq_top]
    have := Infinite.of_injective _ (WInvariant.primary F K 0 2).subtype_injective
    rw [wInvariant_def, Nat.card_eq_zero_of_infinite,
      Finset.prod_eq_zero h2 Nat.card_eq_zero_of_infinite, zero_mul]
  have := WInvariant.finite_of_numberField F K hi
  rw [wInvariant_eq_prod_primary_of_forall_notMem (S := S ∪ Finset.filter
    (fun ℓ : ℕ ↦ ℓ.Prime ∧ ℓ ∉ S ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i) (Finset.range (i.natAbs + 2))),
    Finset.prod_union (Finset.disjoint_right.2 fun ℓ hℓ ↦ (Finset.mem_filter.1 hℓ).2.2.1)]
  · congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨-, hp, hℓS, hdvd⟩ := Finset.mem_filter.1 hℓ
    have : Fact ℓ.Prime := ⟨hp⟩
    rw [WInvariant.natCard_primary_of_coprime_discr (hd ℓ hp hℓS)
      (ne_of_mem_of_not_mem h2 hℓS).symm hi, ite_eq_left hdvd]
  · intro ℓ hℓ
    exact (Finset.mem_union.1 hℓ).elim (hS ℓ) fun hℓ ↦ (Finset.mem_filter.1 hℓ).2.1
  · intro ℓ hp hℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, not_or, not_and] at hℓ
    have : Fact ℓ.Prime := ⟨hp⟩
    refine (WInvariant.primary_eq_bot_iff_of_coprime_discr (hd ℓ hp hℓ.1)).2
      fun hdvd ↦ hℓ.2 ?_ hp hℓ.1 hdvd
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hi) (Int.natCast_dvd.1 hdvd)
    omega

end TauCeti
