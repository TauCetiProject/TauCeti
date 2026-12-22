/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminants
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.NumberTheory.Pell.Negative

/-!
# The narrow class group of `ℚ(√34)`

The real quadratic field `K = ℚ(√34)` separates two conditions on the narrow class `J = [θ]⁺` of
the principal ideal `(θ)`, `θ² = 34`, that genus theory alone cannot tell apart: `J` lies in the
principal genus, but it is not trivial.

Its discriminant `136 = 8 · 17` has only positive prime-discriminant factors, so every genus
character takes the value `1` on `J`, and by the principal genus theorem `J` is a square
(`TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff`). Consequently every homomorphism
`Cl⁺(K) →* ℤˣ` descends to the ordinary class group, and the ordinary `2`-rank is `t - 1 = 1`.

Nevertheless `J ≠ 1`, so that `Cl⁺(K) ≠ Cl(K)`. The class `J` is trivial exactly when some unit of
`𝓞 K = ℤ[√34]` has norm `-1`, that is, when the negative Pell equation `x² - 34 y² = -1` is soluble.
It is not, although `-1 = (3/5)² - 34 · (1/5)²` is the norm of an element of `K` and no prime
`p ≡ 3 (mod 4)` divides `34`. The Pell solution `35 + 6 √34` rules it out by descent: a solution
would have to satisfy `2 · 34 · y² ≤ 35 + 1` with `y > 0`
(`Pell.Solution₁.not_exists_sq_sub_mul_sq_eq_neg_one_of_y_sq_lt`). Hence the narrow class
number of `ℚ(√34)` is twice its class number.

## Main results

* `TauCeti.Multiquadratic.not_exists_sq_sub_thirty_four_mul_sq_eq_neg_one`: `x² - 34 y² = -1` has
  no integer solution.
* `TauCeti.Multiquadratic.norm_ne_neg_one_of_minpoly_eq_X_sq_sub_thirty_four`: no algebraic
  integer of `ℚ(√34)` has norm `-1`.
* `TauCeti.Multiquadratic.mkPrincipal_gen_ne_one_of_minpoly_eq_X_sq_sub_thirty_four` and
  `TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_of_minpoly_eq_X_sq_sub_thirty_four`: `J ≠ 1`,
  but `J` is a square.
* `card_narrowClassGroup_eq_two_mul_card_classGroup_of_minpoly_eq_X_sq_sub_thirty_four`:
  `h⁺ = 2 h`.
* `TauCeti.Multiquadratic.existsUnique_comp_toClassGroup_eq_of_minpoly_eq_X_sq_sub_thirty_four`:
  every real character of `Cl⁺(K)` descends uniquely to `Cl(K)`.
* `TauCeti.Multiquadratic.twoRank_eq_one_of_minpoly_eq_X_sq_sub_thirty_four`: `Cl(K)` has
  `2`-rank `1`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), §2, p. 951, and §4, p. 960.
* K. Conrad, *Pell's equation, II*, §3, Theorem 3.3.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

/-- **The negative Pell equation `x² - 34 y² = -1` has no integer solution.** The Pell solution
`35 + 6 √34` has `6² < 2 · (35 - 1)`, so descent along it rules out every solution. -/
theorem not_exists_sq_sub_thirty_four_mul_sq_eq_neg_one :
    ¬∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1 :=
  (Pell.Solution₁.mk (d := 34) 35 6 (by norm_num)).not_exists_sq_sub_mul_sq_eq_neg_one_of_y_sq_lt
    (by rw [Pell.Solution₁.x_mk, Pell.Solution₁.y_mk]; norm_num)

private theorem squarefree_thirty_four : Squarefree (34 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  simpa using (Nat.squarefree_mul (by decide : Nat.Coprime 2 17)).mpr
    ⟨(by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 17).squarefree⟩

private theorem isPrimeDiscriminant_of_mem_eight_seventeen :
    ∀ P ∈ ({8, 17} : Finset ℤ), IsPrimeDiscriminant P := by
  intro P hP
  fin_cases hP
  · exact isPrimeDiscriminant_eight
  · simpa [oddPrimeDiscriminant_of_mod_four_eq_one (by norm_num : 17 % 4 = 1)]
      using isPrimeDiscriminant_oddPrimeDiscriminant (p := 17) (by decide) (by decide)

private theorem prod_eight_seventeen :
    ∏ P ∈ ({8, 17} : Finset ℤ), P = fundamentalDiscriminant (34 : ℤ) := by
  rw [Finset.prod_pair (by decide : (8 : ℤ) ≠ 17),
    fundamentalDiscriminant_of_mod_four_ne_one (by decide : (34 : ℤ) % 4 ≠ 1)]
  norm_num

/-- **No algebraic integer of `ℚ(√34)` has norm `-1`.** The ring of integers is `ℤ[√34]`, whose
norm form is `x² - 34 y²`, and `x² - 34 y² = -1` has no integer solution. -/
theorem norm_ne_neg_one_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (z : 𝓞 K) : Algebra.norm ℚ (z : K) ≠ -1 := fun hz => by
  obtain ⟨A, B, hAB⟩ := exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one hmin hgen
    squarefree_thirty_four (by decide) z
  refine not_exists_sq_sub_thirty_four_mul_sq_eq_neg_one ⟨A, B, hAB.trans ?_⟩
  exact_mod_cast (Algebra.coe_norm_int z).trans hz

/-- **The narrow class of `(√34)` is not trivial.** No unit of `𝓞 K = ℤ[√34]` has norm `-1`, so
the narrow class `[θ]⁺` of the principal ideal `(θ)`, `θ² = 34`, is not `1`. -/
theorem mkPrincipal_gen_ne_one_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) ≠ 1 := fun h => by
  obtain ⟨u, hu⟩ :=
    (NarrowClassGroup.mkPrincipal_gen_eq_one_iff_exists_norm_eq_neg_one hmin hgen
      (by norm_num)).mp h
  exact norm_ne_neg_one_of_minpoly_eq_X_sq_sub_thirty_four hmin hgen _ hu

/-- **The narrow class of `(√34)` is a square.** Both prime discriminants `8` and `17` of the
discriminant `136` are positive, so the narrow class `[θ]⁺`, `θ² = 34`, lies in the principal
genus, although it is not trivial
(`TauCeti.Multiquadratic.mkPrincipal_gen_ne_one_of_minpoly_eq_X_sq_sub_thirty_four`). -/
theorem isSquare_mkPrincipal_gen_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) :=
  (isSquare_mkPrincipal_gen_iff isPrimeDiscriminant_of_mem_eight_seventeen prod_eight_seventeen
    hmin hgen squarefree_thirty_four (by norm_num)).mpr (by simp)

/-- **The narrow class number of `ℚ(√34)` is twice its class number.** No unit of `𝓞 K = ℤ[√34]`
has norm `-1`, so the kernel of `Cl⁺(K) → Cl(K)` has order `2`. -/
theorem card_narrowClassGroup_eq_two_mul_card_classGroup_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Nat.card (NarrowClassGroup K) = 2 * Nat.card (ClassGroup (𝓞 K)) :=
  TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
    hmin hgen (by norm_num) fun u => norm_ne_neg_one_of_minpoly_eq_X_sq_sub_thirty_four hmin hgen _

/-- **Every real character of the narrow class group of `ℚ(√34)` descends to the class group.**
Each homomorphism `χ : Cl⁺(K) →* ℤˣ` factors uniquely through `Cl⁺(K) → Cl(K)`, because it kills
the square `[θ]⁺`, although `Cl⁺(K) → Cl(K)` is not injective. -/
theorem existsUnique_comp_toClassGroup_eq_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (χ : NarrowClassGroup K →* ℤˣ) :
    ∃! ψ : ClassGroup (𝓞 K) →* ℤˣ, ψ.comp NarrowClassGroup.toClassGroup = χ :=
  NarrowClassGroup.existsUnique_comp_toClassGroup_eq_of_isSquare hmin hgen
    (isSquare_mkPrincipal_gen_of_minpoly_eq_X_sq_sub_thirty_four hmin hgen) χ

/-- **`ℚ(√34)` has class-group `2`-rank `1`.** Its discriminant `136 = 8 · 17` has only positive
prime-discriminant factors, so the `2`-rank is `t - 1 = 1`, with `t = 2` ramified primes. This
does not follow from `twoRank_eq_ncard_ramifiedPrimes_sub_one_of_exists_norm_eq_neg_one`, since no
unit of `𝓞 K = ℤ[√34]` has norm `-1`, although `-1` is a norm from the field
(`TauCeti.Multiquadratic.norm_ne_neg_one_of_minpoly_eq_X_sq_sub_thirty_four`). -/
theorem twoRank_eq_one_of_minpoly_eq_X_sq_sub_thirty_four
    (hmin : minpoly ℤ θ = X ^ 2 - C (34 : ℤ)) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ClassGroup.twoRank (𝓞 K) = 1 := by
  have hncard : (ramifiedPrimes K).ncard = 2 := by
    rw [ncard_ramifiedPrimes_eq_card hmin hgen squarefree_thirty_four
      isPrimeDiscriminant_of_mem_eight_seventeen prod_eight_seventeen,
      Finset.card_pair (by decide : (8 : ℤ) ≠ 17)]
  have hrank := (twoRank_eq_ncard_ramifiedPrimes_sub_one_iff
    isPrimeDiscriminant_of_mem_eight_seventeen prod_eight_seventeen hmin hgen
    squarefree_thirty_four (by norm_num)).mpr (by simp)
  rw [hrank, hncard]

end TauCeti.Multiquadratic
