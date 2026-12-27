/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Exponent
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The dyadic primary part of `w_i(F)`

Let `F` be a field and `i ≠ 0` an integer. Put `E = F(μ₄)`, and let `2 ^ a` be the largest order of
a root of unity of two-power order in `E`, assuming there is one. Then `a ≥ 2`. The order of the
`2`-primary part of `W_i(F) = H⁰(F, ℚ/ℤ(i))` is given by the following table, whose rows are read
from the top.

* `-1` is a square in `F`: `2 ^ (a + v₂(i))`;
* `i` is odd: `2`;
* `F` is exceptional: `2 ^ (a + v₂(i))`;
* `F` is not exceptional: `2 ^ (a + v₂(i) - 1)`.

By the exponent criterion `TauCeti.WInvariant.torsionBy_le_iff_exponent_dvd` the order is determined
by the exponents of the groups `Gal(F(μ_{2^ν}) / F)`. For `ν ≥ 2` such a group has order
`[E : F] 2 ^ (ν - a)`. If `F` is not exceptional, it is cyclic, so its exponent is its order. If `F`
is exceptional, it is not cyclic for `ν > a`, and its exponent is half its order.

For a number field `F`, the exponent `a` is the exponent of `2` in the number of roots of unity of
`F(μ₄)`. For `F = ℚ` one has `a = 2`.

## Main results

* `TauCeti.WInvariant.natCard_primary_two_of_isSquare_neg_one`,
  `TauCeti.WInvariant.natCard_primary_two_of_odd`,
  `TauCeti.WInvariant.natCard_primary_two_of_isExceptional`,
  `TauCeti.WInvariant.natCard_primary_two_of_not_isExceptional`: the four rows of the table.
* `TauCeti.WInvariant.natCard_primary_two_of_numberField`: the table for a number field.
* `TauCeti.WInvariant.natCard_primary_two_rat`: the `2`-primary part of `W_i(ℚ)` has order `2` for
  odd `i`, and `2 ^ (2 + v₂(i))` for even `i ≠ 0`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.3 and
  Example 2.1.2.
-/

public section

open NumberField.Units

namespace TauCeti.WInvariant

/-- An even integer `i ≠ 0` has positive dyadic valuation. -/
private theorem one_le_padicValInt_two {i : ℤ} (hi : i ≠ 0) (h : Even i) : 1 ≤ padicValInt 2 i :=
  ((padicValInt_dvd_iff 1 i).1 (by simpa using h.two_dvd)).resolve_left hi

/-- A fourth cyclotomic extension contains a primitive fourth root of unity, so if it has no
primitive `2 ^ (a + 1)`-th root of unity, then `a ≥ 2`. -/
private theorem two_le_of_forall_not_isPrimitiveRoot (F E : Type*) [Field F] [Field E] [Algebra F E]
    [IsCyclotomicExtension {4} F E] {a : ℕ} (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) :
    2 ≤ a :=
  have : IsCyclotomicExtension {2 ^ 2} F E := by rwa [show 2 ^ 2 = 4 by norm_num]
  IsCyclotomicExtension.le_of_forall_not_isPrimitiveRoot F hmax

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Normal F K] {i : ℤ}

/-- **The dyadic part in odd weight.** If `-1` is not a square in `F` and `i` is odd, the
`2`-primary part of `W_i(F)` has order `2`: it consists of `1` and `-1`. -/
theorem natCard_primary_two_of_odd [HasEnoughRootsOfUnity K 4] (h : ¬ IsSquare (-1 : F))
    (hi : Odd i) : Nat.card (primary F K i 2) = 2 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 4
  have h4 : NeZero ((4 : ℕ) : F) := by
    have := hζ.neZero'
    exact NeZero.nat_of_neZero (algebraMap F K)
  -- The primitive square root of unity `ζ ^ 2 = -1` lies in `W_i(F)`.
  have h2 := hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)
  refine (natCard_primary_eq_pow (N := 1) ?_ ?_).trans (pow_one 2)
  · rw [pow_one, torsionBy_le_iff_forall_zpow_apply_eq h2, hζ.sq_eq_neg_one]
    simp
  -- The Galois group of `F(μ₄) / F` has order `2`, which does not divide `i`.
  · have : IsCyclotomicExtension {4} F (CyclotomicField 4 F) :=
      CyclotomicField.isCyclotomicExtension 4 F
    have : IsCyclic (ZMod 4)ˣ := ZMod.isCyclic_units_four
    have := IsCyclotomicExtension.isCyclic_aut (n := 4) F (CyclotomicField 4 F)
    rw [show 2 ^ (1 + 1) = 4 by norm_num, torsionBy_le_iff_finrank_dvd (CyclotomicField 4 F),
      IsCyclotomicExtension.finrank_four_eq_two h, Nat.cast_ofNat, ← even_iff_two_dvd,
      Int.not_even_iff_odd]
    exact hi

section FourthRoots

variable (E : Type*) [Field E] [Algebra F E] [IsCyclotomicExtension {4} F E] {a : ℕ} {ζ : E}

/-- Let `F` be a field that is not exceptional and `E` a fourth cyclotomic extension of `F` with a
primitive `2 ^ a`-th but no primitive `2 ^ (a + 1)`-th root of unity. For `ν ≥ 2`, the `2 ^ ν`-th
roots of unity all lie in `W_i(F)` exactly when `[E : F] * 2 ^ (ν - a)` divides `i`. -/
theorem torsionBy_two_pow_le_iff_of_not_isExceptional (hF : ¬ IsExceptional F)
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) {ν : ℕ}
    (hν : 2 ≤ ν) [HasEnoughRootsOfUnity K (2 ^ ν)] :
    Submodule.torsionBy ℤ _ ((2 ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ((Module.finrank F E * 2 ^ (ν - a) : ℕ) : ℤ) ∣ i := by
  have : IsCyclotomicExtension {2 ^ 2} F E := by rwa [show 2 ^ 2 = 4 by norm_num]
  have : NeZero ((2 ^ ν : ℕ) : F) := by
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (2 ^ ν)
    have := hξ.neZero'
    exact NeZero.nat_of_neZero (algebraMap F K)
  have : IsCyclotomicExtension {2 ^ ν} F (CyclotomicField (2 ^ ν) F) :=
    CyclotomicField.isCyclotomicExtension _ _
  have : IsCyclic Gal(CyclotomicField (2 ^ ν) F/F) :=
    not_imp_comm.1 (IsExceptional.of_not_isCyclic ν _) hF
  rw [torsionBy_le_iff_finrank_dvd (CyclotomicField (2 ^ ν) F),
    IsCyclotomicExtension.finrank_prime_pow_eq_finrank_mul_pow_sub (ν := ν) Nat.prime_two
      two_ne_zero (by norm_num) hν hζ hmax]

/-- Let `F` be an exceptional field and `E` a fourth cyclotomic extension of `F` with a primitive
`2 ^ a`-th but no primitive `2 ^ (a + 1)`-th root of unity. For `ν > a`, the `2 ^ ν`-th roots of
unity all lie in `W_i(F)` exactly when `2 ^ (ν - a)` divides `i`. -/
theorem torsionBy_two_pow_le_iff_of_isExceptional (hF : IsExceptional F)
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) {ν : ℕ}
    (hν : a < ν) [HasEnoughRootsOfUnity K (2 ^ ν)] :
    Submodule.torsionBy ℤ _ ((2 ^ ν : ℕ) : ℤ) ≤ WInvariant F K i ↔
      ((2 ^ (ν - a) : ℕ) : ℤ) ∣ i := by
  have := hF.charZero
  rw [torsionBy_le_iff_exponent_dvd (CyclotomicField (2 ^ ν) F), hF.exponent_aut E hζ hmax hν]

variable [∀ n, HasEnoughRootsOfUnity K (2 ^ n)]

/-- **The dyadic part over a field containing `√-1`.** Let `-1` be a square in `F`, and let `E` be a
fourth cyclotomic extension of `F`, of degree one, with a primitive `2 ^ a`-th but no primitive
`2 ^ (a + 1)`-th root of unity. For `i ≠ 0`, the `2`-primary part of `W_i(F)` has order
`2 ^ (a + v₂(i))`. -/
theorem natCard_primary_two_of_isSquare_neg_one (hF : IsSquare (-1 : F))
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1)))
    (hi : i ≠ 0) : Nat.card (primary F K i 2) = 2 ^ (a + padicValInt 2 i) := by
  have ha := two_le_of_forall_not_isPrimitiveRoot F E hmax
  refine natCard_primary_eq_pow_add_padicValInt hi fun m _ ↦ ?_
  rw [torsionBy_two_pow_le_iff_of_not_isExceptional E (IsExceptional.not_of_sqrt_neg_one_mem hF) hζ
    hmax (by omega), (IsCyclotomicExtension.finrank_four_eq_one_iff F E).2 hF, one_mul,
    Nat.add_sub_cancel_left]

/-- **The dyadic part over an exceptional field, in even weight.** Let `F` be exceptional and `E` a
fourth cyclotomic extension of `F` with a primitive `2 ^ a`-th but no primitive `2 ^ (a + 1)`-th
root of unity. For even `i ≠ 0`, the `2`-primary part of `W_i(F)` has order `2 ^ (a + v₂(i))`. -/
theorem natCard_primary_two_of_isExceptional (hF : IsExceptional F)
    (hζ : IsPrimitiveRoot ζ (2 ^ a)) (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1)))
    (hi : i ≠ 0) (h2 : Even i) : Nat.card (primary F K i 2) = 2 ^ (a + padicValInt 2 i) := by
  have hv : 1 ≤ padicValInt 2 i := one_le_padicValInt_two hi h2
  refine natCard_primary_eq_pow_add_padicValInt hi fun m hm ↦ ?_
  rw [torsionBy_two_pow_le_iff_of_isExceptional E hF hζ hmax (by omega), Nat.add_sub_cancel_left]

/-- **The dyadic part over a field that is not exceptional, in even weight.** Let `F` be a field
that is not exceptional and in which `-1` is not a square, for instance `ℚ(√-2)`. Let `E` be a
fourth cyclotomic extension of `F` with a primitive `2 ^ a`-th but no primitive `2 ^ (a + 1)`-th
root of unity. For even `i ≠ 0`, the `2`-primary part of `W_i(F)` has order
`2 ^ (a + v₂(i) - 1)`. -/
theorem natCard_primary_two_of_not_isExceptional (hF : ¬ IsExceptional F)
    (hF' : ¬ IsSquare (-1 : F)) (hζ : IsPrimitiveRoot ζ (2 ^ a))
    (hmax : ∀ ξ : E, ¬ IsPrimitiveRoot ξ (2 ^ (a + 1))) (hi : i ≠ 0) (h2 : Even i) :
    Nat.card (primary F K i 2) = 2 ^ (a + padicValInt 2 i - 1) := by
  have ha := two_le_of_forall_not_isPrimitiveRoot F E hmax
  have hv : 1 ≤ padicValInt 2 i := one_le_padicValInt_two hi h2
  rw [show a + padicValInt 2 i - 1 = a - 1 + padicValInt 2 i by omega]
  refine natCard_primary_eq_pow_add_padicValInt hi fun m hm ↦ ?_
  rw [torsionBy_two_pow_le_iff_of_not_isExceptional E hF hζ hmax (by omega),
    IsCyclotomicExtension.finrank_four_eq_two hF', ← pow_succ',
    show a - 1 + m - a + 1 = m by omega]

open Classical in
/-- **The dyadic part of `w_i(F)` for a number field `F`.** Let `E = F(μ₄)` and let `2 ^ a` be the
exact power of `2` dividing the number of roots of unity of `E`. For `i ≠ 0`, the order of the
`2`-primary part of `W_i(F)` is `2 ^ (a + v₂(i))` if `-1` is a square in `F`. Otherwise it is `2`
for odd `i`, and for even `i` it is `2 ^ (a + v₂(i))` if `F` is exceptional and
`2 ^ (a + v₂(i) - 1)` if `F` is not exceptional. -/
theorem natCard_primary_two_of_numberField [NumberField F] (hi : i ≠ 0) :
    Nat.card (primary F K i 2) =
      if IsSquare (-1 : F) then 2 ^ ((torsionOrder E).factorization 2 + padicValInt 2 i)
      else if Odd i then 2
      else if IsExceptional F then 2 ^ ((torsionOrder E).factorization 2 + padicValInt 2 i)
      else 2 ^ ((torsionOrder E).factorization 2 + padicValInt 2 i - 1) := by
  have : NumberField E := IsCyclotomicExtension.numberField {4} F E
  have key {m : ℕ} := NumberField.Units.exists_isPrimitiveRoot_pow_iff_le_factorization (K := E)
    Nat.prime_two (m := m)
  obtain ⟨ζ, hζ⟩ := key.2 le_rfl
  have hmax (ξ : E) : ¬ IsPrimitiveRoot ξ (2 ^ ((torsionOrder E).factorization 2 + 1)) :=
    fun hξ ↦ Nat.not_succ_le_self _ (key.1 ⟨ξ, hξ⟩)
  split_ifs with h1 h2 h3
  · exact natCard_primary_two_of_isSquare_neg_one E h1 hζ hmax hi
  · have : HasEnoughRootsOfUnity K 4 := by simpa using ‹∀ n, HasEnoughRootsOfUnity K (2 ^ n)› 2
    exact natCard_primary_two_of_odd h1 h2
  · exact natCard_primary_two_of_isExceptional E h3 hζ hmax hi (Int.not_odd_iff_even.1 h2)
  · exact natCard_primary_two_of_not_isExceptional E h3 h1 hζ hmax hi (Int.not_odd_iff_even.1 h2)

end FourthRoots

/-- **The dyadic part of `w_i(ℚ)`.** For `i ≠ 0`, the `2`-primary part of `W_i(ℚ)` has order `2` if
`i` is odd, and `2 ^ (2 + v₂(i))` if `i` is even. -/
theorem natCard_primary_two_rat (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]
    [∀ n, HasEnoughRootsOfUnity K (2 ^ n)] (hi : i ≠ 0) :
    Nat.card (primary ℚ K i 2) = if Odd i then 2 else 2 ^ (2 + padicValInt 2 i) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfac : (torsionOrder (CyclotomicField 4 ℚ)).factorization 2 = 2 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 4), ite_eq_left (by decide),
      show 4 = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  rw [natCard_primary_two_of_numberField (CyclotomicField 4 ℚ) hi, ite_eq_right,
    ite_eq_left IsExceptional.rat, hfac]
  exact fun h ↦ IsExceptional.not_of_sqrt_neg_one_mem h .rat

end TauCeti.WInvariant
