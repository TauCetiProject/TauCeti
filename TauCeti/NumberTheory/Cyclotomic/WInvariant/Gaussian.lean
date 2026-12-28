/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Int

/-!
# The numbers `w_i(ℚ(i))`

Let `F` be a fourth cyclotomic extension of `ℚ`, that is, the Gaussian field `ℚ(i)`. This file
computes the `2`-primary part of `W_i(F) = H⁰(F, ℚ/ℤ(i))` for `i ≠ 0`. It has order
`2 ^ (2 + v₂(i))`, in odd weight as well, as `F` contains a square root of `-1`. The discriminant of
`F` is prime to every odd prime `ℓ`, so the `ℓ`-primary part has the same order as over `ℚ`, see
`TauCeti.WInvariant.natCard_primary_of_coprime_discr`. In weight `2` this gives `w_2(F) = 24`.

## Main results

* `TauCeti.WInvariant.natCard_primary_two_of_isCyclotomicExtension_four`: the order of the
  `2`-primary part of `W_i(ℚ(i))`.
* `TauCeti.wInvariant_two_of_isCyclotomicExtension_four`: `w_2(ℚ(i)) = 24`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Proposition 2.3.
-/

public section

namespace TauCeti

variable (F K : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {4} ℚ F] [Field K]
  [Algebra F K] [Normal F K]

namespace WInvariant

variable {i : ℤ}

/-- For `i ≠ 0`, the `2`-primary part of `W_i(ℚ(i))` has order `2 ^ (2 + v₂(i))`. -/
theorem natCard_primary_two_of_isCyclotomicExtension_four
    [∀ n, HasEnoughRootsOfUnity K (2 ^ n)] (hi : i ≠ 0) :
    Nat.card (primary F K i 2) = 2 ^ (2 + padicValInt 2 i) := by
  let E := CyclotomicField 4 F
  have : IsCyclotomicExtension {4} F E := CyclotomicField.isCyclotomicExtension 4 F
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 F E) (2 ^ 2) :=
    IsCyclotomicExtension.zeta_spec 4 F E
  have hsq : IsSquare (-1 : F) := IsCyclotomicExtension.isSquare_neg_one ℚ F
  refine natCard_primary_two_of_isSquare_neg_one E hsq hζ (fun ξ hξ ↦ ?_) hi
  -- `E = ℚ(i)` has degree `2 < φ(8)`.
  have h := hξ.lcm_totient_le_finrank_rat hξ
  rw [← Module.finrank_mul_finrank ℚ F E, finrank_eq_two_of_isCyclotomicExtension_four,
    (IsCyclotomicExtension.finrank_four_eq_one_iff F E).2 hsq] at h
  exact absurd h (by decide)

end WInvariant

/-- **`w_2(ℚ(i)) = 24`.** -/
theorem wInvariant_two_of_isCyclotomicExtension_four [∀ n : ℕ+, HasEnoughRootsOfUnity K n] :
    wInvariant F K 2 = 24 := by
  have := WInvariant.finite_of_numberField F K two_ne_zero
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  have hd {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : (NumberField.discr F).natAbs.Coprime ℓ :=
    IsCyclotomicExtension.Rat.coprime_natAbs_discr F (m := 4) <|
      ((Nat.coprime_primes Nat.prime_two hℓ).2 h2.symm).pow_left 2
  rw [wInvariant_eq_prod_primary_of_forall_notMem (S := {2, 3})
    (by simp [Nat.prime_two, Nat.prime_three]), Finset.prod_pair (by norm_num),
    WInvariant.natCard_primary_two_of_isCyclotomicExtension_four F K two_ne_zero,
    WInvariant.natCard_primary_of_coprime_discr (hd Nat.prime_three (by norm_num)) (by norm_num)
      two_ne_zero, ite_eq_left (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 0) (by norm_num) (by norm_num)]
  · norm_num
  -- For a prime `ℓ ≥ 5`, the number `ℓ - 1` does not divide `2`.
  intro ℓ hℓ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine (WInvariant.primary_eq_bot_iff_of_coprime_discr (hd hℓ hmem.1)).2 fun h ↦ ?_
  have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 h)
  have := hℓ.two_le
  omega

end TauCeti
