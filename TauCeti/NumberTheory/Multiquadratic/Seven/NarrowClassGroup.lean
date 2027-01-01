/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.SumTwoSquares
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers

/-!
# The narrow class group of `ℚ(√7)`

Let `K = ℚ(√7)` be presented by an algebraic integer `θ` with `θ² = 7`, and write `J = [θ]⁺`
for the narrow class of the principal ideal `(θ)`. A prime `p ≡ 3 (mod 4)` dividing the
fundamental discriminant forces `J` to lie outside the principal genus, hence `J ≠ 1`, no unit of
`𝓞 K` to have norm `-1`, and the narrow class number to be twice the ordinary class number. The
field `ℚ(√7)` is one instance: its discriminant `28` is divisible by the prime `7 ≡ 3 (mod 4)`.
Thus `J` is not a square.

## Main results

* `TauCeti.Multiquadratic.not_isSquare_mkPrincipal_gen_of_minpoly_eq_X_sq_sub_seven`:
  `J` is not a square.
* `TauCeti.Multiquadratic.norm_ne_neg_one_of_minpoly_eq_X_sq_sub_seven`:
  no algebraic integer has norm `-1`.
* `card_narrowClassGroup_eq_two_mul_card_classGroup_of_minpoly_eq_X_sq_sub_seven`:
  `h⁺ = 2 h`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), §2, pp. 950–951, and §4, p. 960.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- **The narrow class of `(√7)` is not a square.** Let `K` be a number field and `θ` an algebraic
integer with `minpoly ℤ θ = X² − 7` (`hmin`), and suppose `θ` generates `K` over `ℚ` (`hgen`). The
discriminant of `K = ℚ(√7)` is `28`, which is divisible by the prime `7 ≡ 3 (mod 4)`, so the narrow
class `[θ]⁺` of the ideal `(θ)` is not a square in the narrow class group. -/
theorem not_isSquare_mkPrincipal_gen_of_minpoly_eq_X_sq_sub_seven
    (hmin : minpoly ℤ θ = X ^ 2 - C (7 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ¬ IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) := by
  rw [isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three hmin hgen
    (Int.squarefree_natCast.mpr Nat.prime_seven.squarefree) (by norm_num)]
  intro h
  exact h 7 Nat.prime_seven (by
    rw [fundamentalDiscriminant_of_mod_four_ne_one (by decide : (7 : ℤ) % 4 ≠ 1)]
    norm_num) (by decide)

/-- **No algebraic integer of `ℚ(√7)` has norm `-1`.** Let `K` be a number field and `θ` an
algebraic integer with `minpoly ℤ θ = X² − 7` (`hmin`), and suppose `θ` generates `K` over `ℚ`
(`hgen`). Every algebraic integer `z` of `K = ℚ(√7)` has field norm different from `-1`, since the
prime `7 ≡ 3 (mod 4)` divides the radicand `7`. -/
theorem norm_ne_neg_one_of_minpoly_eq_X_sq_sub_seven
    (hmin : minpoly ℤ θ = X ^ 2 - C (7 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (z : 𝓞 K) : Algebra.norm ℚ (z : K) ≠ -1 :=
  TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd (p := 7) hmin hgen
    (Int.squarefree_natCast.mpr Nat.prime_seven.squarefree) (by decide) dvd_rfl z

/-- **The narrow class number of `ℚ(√7)` is twice its class number.** Let `K` be a number field and
`θ` an algebraic integer with `minpoly ℤ θ = X² − 7` (`hmin`), and suppose `θ` generates `K` over
`ℚ` (`hgen`). No unit of `K = ℚ(√7)` has norm `-1`, so the kernel of `Cl⁺(K) → Cl(K)` has order `2`
and the narrow class number is twice the ordinary class number. -/
theorem card_narrowClassGroup_eq_two_mul_card_classGroup_of_minpoly_eq_X_sq_sub_seven
    (hmin : minpoly ℤ θ = X ^ 2 - C (7 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Nat.card (NarrowClassGroup K) = 2 * Nat.card (ClassGroup (𝓞 K)) :=
  card_narrowClassGroup_eq_two_mul_card_classGroup_of_dvd_of_mod_four_eq_three hmin hgen
    (Int.squarefree_natCast.mpr Nat.prime_seven.squarefree) (by norm_num) (p := 7) (by
      rw [fundamentalDiscriminant_of_mod_four_ne_one (by decide : (7 : ℤ) % 4 ≠ 1)]
      norm_num) (by decide)

end TauCeti.Multiquadratic
