/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Exponent
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Units.Torsion.Basic

/-!
# The odd primary parts of `w_i(F)`

Let `F` be a field, `ℓ` an odd prime and `i ≠ 0` an integer. Put `r = [F(μ_ℓ) : F]`, and let
`ℓ ^ a` be the largest order of a root of unity of `ℓ`-power order in `F(μ_ℓ)`, assuming there is
one. Then the `ℓ`-primary part of `W_i(F) = H⁰(F, ℚ/ℤ(i))` has order `ℓ ^ (a + v_ℓ(i))` if `r`
divides `i`, and is trivial otherwise.

The extension `F(μ_{ℓ^ν}) / F` is cyclic, as `ℓ` is odd, and has degree `r ℓ ^ (ν - a)` for
`ν ≥ a`. The formula follows from the exponent criterion
`TauCeti.WInvariant.torsionBy_le_iff_exponent_dvd`, as `r` divides `ℓ - 1`. For `ℓ = 2` the Galois
groups need not be cyclic, and the formula fails. If `F(μ_ℓ)` contains all roots of unity of
`ℓ`-power order, the `ℓ`-primary part is infinite or trivial, see
`TauCeti.WInvariant.infinite_primary` and `TauCeti.WInvariant.primary_eq_bot_iff`.

For a number field `F`, the exponent `a` is the exponent of `ℓ` in the number of roots of unity of
`F(μ_ℓ)`. If the discriminant of `F` is prime to `ℓ`, for instance for `F = ℚ`, one has `r = ℓ - 1`
and `a = 1`.

## Main results

* `TauCeti.WInvariant.torsionBy_prime_pow_le_iff`: for `ν ≥ 1`, `W_i(F)` contains the `ℓ ^ ν`-th
  roots of unity exactly when `r ℓ ^ (ν - a)` divides `i`.
* `TauCeti.WInvariant.natCard_primary_of_odd`: the order of the `ℓ`-primary part of `W_i(F)`.
* `TauCeti.WInvariant.natCard_primary_of_numberField`,
  `TauCeti.WInvariant.natCard_primary_of_coprime_discr`, `TauCeti.WInvariant.natCard_primary_rat`:
  the cases of a number field, of a number field with discriminant prime to `ℓ`, and of `ℚ`.
* `TauCeti.WInvariant.primary_eq_bot_iff_of_coprime_discr`: for a number field with discriminant
  prime to `ℓ`, the `ℓ`-primary part is trivial exactly when `ℓ - 1` does not divide `i`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.2 and
  Example 2.1.2.
-/

public section

open NumberField.Units

namespace TauCeti.WInvariant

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

/-- **The odd primary parts of `w_i(F)` for a number field unramified at `ℓ`.** Let `ℓ` be an odd
prime, `F` a number field whose discriminant is prime to `ℓ`, and `i ≠ 0`. The `ℓ`-primary part of
`W_i(F)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_of_coprime_discr [NumberField F] [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)]
    (hd : (NumberField.discr F).natAbs.Coprime ℓ) (hℓ : ℓ ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary F K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 := by
  have hp : ℓ.Prime := Fact.out
  let E := CyclotomicField ℓ F
  have : IsCyclotomicExtension {ℓ} F E := CyclotomicField.isCyclotomicExtension _ _
  have : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have hE : Module.finrank F E = ℓ - 1 := by
    rw [IsCyclotomicExtension.finrank_eq_totient F E ℓ hd, Nat.totient_prime hp]
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta ℓ F E) (ℓ ^ 1) := by
    rw [pow_one]
    exact IsCyclotomicExtension.zeta_spec ℓ F E
  -- A primitive `ℓ ^ 2`-th root of unity has degree `ℓ * (ℓ - 1)` over `F`.
  have hmax (ξ : E) : ¬ IsPrimitiveRoot ξ (ℓ ^ (1 + 1)) := fun hξ ↦ by
    have : NeZero (ℓ ^ (1 + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have := hξ.intermediateField_adjoin_isCyclotomicExtension F
    have h : Module.finrank F (IntermediateField.adjoin F {ξ}) ≤ Module.finrank F E :=
      Submodule.finrank_le (IntermediateField.adjoin F {ξ}).toSubalgebra.toSubmodule
    rw [IsCyclotomicExtension.finrank_eq_totient F _ (ℓ ^ (1 + 1)) (hd.pow_right _),
      Nat.totient_prime_pow_succ hp, pow_one, hE] at h
    exact hp.one_lt.not_ge (Nat.le_of_mul_le_mul_right (by rwa [one_mul])
      (Nat.sub_pos_of_lt hp.one_lt))
  rw [natCard_primary_of_odd hℓ E hζ hmax hi, hE]

/-- **The odd primary parts of `w_i(ℚ)`.** For an odd prime `ℓ` and `i ≠ 0`, the `ℓ`-primary part of
`W_i(ℚ)` has order `ℓ ^ (1 + v_ℓ(i))` if `ℓ - 1` divides `i`, and is trivial otherwise. -/
theorem natCard_primary_rat (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K]
    [∀ n, HasEnoughRootsOfUnity K (ℓ ^ n)] (hℓ : ℓ ≠ 2) (hi : i ≠ 0) :
    Nat.card (primary ℚ K i ℓ) =
      if ((ℓ - 1 : ℕ) : ℤ) ∣ i then ℓ ^ (1 + padicValInt ℓ i) else 1 :=
  natCard_primary_of_coprime_discr (by simp) hℓ hi

end TauCeti.WInvariant
