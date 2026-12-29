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
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Rat
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic

/-!
# The numbers `w_i(ℚ(i))`

Let `F` be a fourth cyclotomic extension of `ℚ`, that is, the Gaussian field `ℚ(i)`. This file
computes the order `w_i(F)` of the group `W_i(F) = H⁰(F, ℚ/ℤ(i))` for `i ≠ 0`:

`w_i(F) = 2 ^ (2 + v₂(i)) * ∏ ℓ ^ (1 + v_ℓ(i))`,

where the product runs over the odd primes `ℓ` such that `ℓ - 1` divides `i`. The `2`-primary part
has order `2 ^ (2 + v₂(i))` in odd weight as well, as `F` contains a square root of `-1`. The
discriminant of `F` is prime to every odd prime `ℓ`, so the `ℓ`-primary part has the same order as
over `ℚ`. In particular `w_i(F) = w_i(ℚ)` for even `i ≠ 0`, for example `w_2(F) = 24`.

## Main results

* `TauCeti.WInvariant.natCard_primary_two_of_isCyclotomicExtension_four`: the order of the
  `2`-primary part of `W_i(ℚ(i))`.
* `TauCeti.wInvariant_of_isCyclotomicExtension_four`: the product formula for `w_i(ℚ(i))`.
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

variable [∀ n : ℕ+, HasEnoughRootsOfUnity K n]

/-- **The numbers `w_i(ℚ(i))` for `i ≠ 0`.** The number `w_i(ℚ(i))` is the product of
`2 ^ (2 + v₂(i))` and of the powers `ℓ ^ (1 + v_ℓ(i))` for the odd primes `ℓ` such that `ℓ - 1`
divides `i`. These primes satisfy `ℓ ≤ |i| + 1`. -/
theorem wInvariant_of_isCyclotomicExtension_four {i : ℤ} (hi : i ≠ 0) :
    wInvariant F K i = 2 ^ (2 + padicValInt 2 i) *
      ∏ ℓ ∈ Finset.range (i.natAbs + 2) with ℓ.Prime ∧ ℓ ≠ 2 ∧ ((ℓ - 1 : ℕ) : ℤ) ∣ i,
        ℓ ^ (1 + padicValInt ℓ i) := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity K n :=
    ‹∀ n : ℕ+, HasEnoughRootsOfUnity K n› ⟨n, NeZero.pos n⟩
  have hd (ℓ : ℕ) (hℓ : ℓ.Prime) (h2 : ℓ ∉ ({2} : Finset ℕ)) :
      (NumberField.discr F).natAbs.Coprime ℓ :=
    IsCyclotomicExtension.Rat.coprime_natAbs_discr F (m := 4) <|
      ((Nat.coprime_primes Nat.prime_two hℓ).2 (by simpa [eq_comm] using h2)).pow_left 2
  simp only [wInvariant_eq_prod_primary_mul_prod_of_coprime_discr (by simp [Nat.prime_two])
    (Finset.mem_singleton_self 2) hd, Finset.prod_singleton, Finset.mem_singleton,
    WInvariant.natCard_primary_two_of_isCyclotomicExtension_four F K hi]

/-- **`w_2(ℚ(i)) = 24`**, the same value as for `ℚ`. -/
theorem wInvariant_two_of_isCyclotomicExtension_four : wInvariant F K 2 = 24 := by
  rw [wInvariant_of_isCyclotomicExtension_four F K two_ne_zero,
    ← wInvariant_rat_of_even (AlgebraicClosure ℚ) two_ne_zero even_two, wInvariant_rat_two]

end TauCeti
