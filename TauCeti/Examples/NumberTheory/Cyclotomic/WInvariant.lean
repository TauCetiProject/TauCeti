/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.LocalField
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.GaussianField
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.Examples.NumberTheory.Cyclotomic.Exceptional
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Gaussian
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Rat
import TauCeti.NumberTheory.Padics.PadicVal.Int
import TauCeti.RingTheory.RootsOfUnity.Eighth

/-!
# Checks for the numbers `w_i(F)`

* The `3`-primary parts of `W_1(ℚ)`, `W_2(ℚ)` and `W_6(ℚ)` have orders `1`, `3` and `9`: the first
  tests the divisibility condition `ℓ - 1 ∣ i`, the last the contribution of `v_ℓ(i)`.
* The number `w_2(ℚ)` is divisible by `8`. The group `Gal(ℚ(μ₈) / ℚ)` has order `4` and exponent
  `2`, so at `ℓ = 2` the exponent of the Galois group cannot be replaced by its order.
* In weight zero, `W_0(ℚ)` contains the `n`-th roots of unity for every `n ≠ 0`.
* `w_1(ℚ) = 2`, `w_2(ℚ) = 24`, `w_4(ℚ) = 240`, `w_6(ℚ) = 504` and `w_10(ℚ) = 264`. The last value is
  not divisible by `5`, as `5 - 1` does not divide `10`; Weibel's *K-book*, Chapter VI,
  Example 2.1.2, prints `1320`.
* `W_1(ℚ(i))` and `W_2(ℚ(i))` have `2`-primary parts of orders `4` and `8`. Moreover
  `w_2(ℚ(i)) = 24` and `w_3(ℚ(i)) = 4`.
* `W_1(ℚ(√-2))` and `W_2(ℚ(√-2))` have `2`-primary parts of orders `2` and `8`. As `ℚ(√-2, i)`
  contains the eighth roots of unity, the formula for exceptional fields would give `16` for `W_2`.
* For the `p`-adic numbers, `w_2(ℚ_3) = (3² - 1) · 3 = 24`, and `w_2(ℚ_p) = p² - 1` for `p ≥ 5`.
  The `3`-primary part of `W_6(ℚ_3)` has order `9`, and the `p`-primary part of `W_1(ℚ_p)` is
  trivial for `p` odd.
* For an unramified extension `L` of `ℚ_p`, the `p`-primary part of `W_2(L)` has the same order as
  for `ℚ_p`, namely `8` if `p = 2`, `3` if `p = 3` and `1` if `p ≥ 5`.
* `w_2(ℚ_2) = (2² - 1) · 8 = 24`, and the `2`-primary part of `W_1(ℚ_2)` has order `2`.
* `W_2(ℚ_2(√2))` and `W_2(ℚ_2(√-2))` have `2`-primary parts of orders `16` and `8`. Only the first
  field is exceptional, although both are ramified quadratic extensions of `ℚ_2` whose fourth
  cyclotomic extension is `ℚ_2(μ₈)`.
-/

public section

open TauCeti.WInvariant TauCeti.Examples.CyclotomicExceptional ValuativeRel

namespace TauCeti.Examples.WInvariant

/-- The `3`-primary part of `W_1(ℚ)` is trivial, as `3 - 1` does not divide `1`. -/
theorem natCard_primary_one_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 1 3) = 1 := by
  rw [natCard_primary_rat _ (by norm_num) one_ne_zero, ite_eq_right (by norm_num)]

/-- The `3`-primary part of `W_2(ℚ)` has order `3`. -/
theorem natCard_primary_two_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 2 3) = 3 := by
  rw [natCard_primary_rat _ (by norm_num) two_ne_zero, ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]

private theorem padicValInt_three_six : padicValInt 3 6 = 1 := by
  rw [show (6 : ℤ) = 3 * 2 by norm_num, padicValInt.mul (by norm_num) (by norm_num),
    show padicValInt 3 3 = 1 from padicValInt_self,
    padicValInt.eq_zero_of_not_dvd (by norm_num)]

/-- The `3`-primary part of `W_6(ℚ)` has order `9`, as `3` divides `6`. -/
theorem natCard_primary_six_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 6 3) = 9 := by
  rw [natCard_primary_rat _ (by norm_num) (by norm_num), ite_eq_left (by norm_num),
    padicValInt_three_six]
  norm_num

/-- The number `w_2(ℚ)` is divisible by `8`, as `Gal(ℚ(μ₈) / ℚ)` has exponent `2`. -/
theorem eight_dvd_wInvariant_two : 8 ∣ wInvariant ℚ (AlgebraicClosure ℚ) 2 := by
  have := finite_of_numberField ℚ (AlgebraicClosure ℚ) (i := 2) two_ne_zero
  have : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  -- The square of every unit modulo `8` is `1`.
  rw [dvd_wInvariant_iff (CyclotomicField 8 ℚ), Group.exponent_dvd_iff_forall_zpow_eq_one]
  intro σ
  refine (IsCyclotomicExtension.zeta_spec 8 ℚ (CyclotomicField 8 ℚ)).autToPow_injective ℚ ?_
  rw [map_zpow, map_one]
  exact (by decide : ∀ u : (ZMod 8)ˣ, u ^ (2 : ℤ) = 1) _

/-- The group `W_0(ℚ)` contains all `n`-th roots of unity. -/
theorem torsionBy_le_zero (n : ℕ) [NeZero n] :
    Submodule.torsionBy ℤ _ (n : ℤ) ≤ WInvariant ℚ (AlgebraicClosure ℚ) 0 :=
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  torsionBy_le_of_exponent_dvd (CyclotomicField n ℚ) (dvd_zero _)

section Rat

/-- `w_1(ℚ) = 2`. -/
theorem wInvariant_rat_one : wInvariant ℚ (AlgebraicClosure ℚ) 1 = 2 :=
  wInvariant_rat_of_odd _ odd_one

/-- `w_{-2}(ℚ) = w_2(ℚ) = 24`: negative weights are allowed. -/
theorem wInvariant_rat_neg_two : wInvariant ℚ (AlgebraicClosure ℚ) (-2) = 24 := by
  rw [wInvariant_neg, TauCeti.wInvariant_rat_two]

/-- `w_4(ℚ) = 240 = 2 ^ 4 * 3 * 5`. -/
theorem wInvariant_rat_four : wInvariant ℚ (AlgebraicClosure ℚ) 4 = 240 := by
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 5} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 2) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 0) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 5) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- `w_6(ℚ) = 504 = 2 ^ 3 * 3 ^ 2 * 7`. -/
theorem wInvariant_rat_six : wInvariant ℚ (AlgebraicClosure ℚ) 6 = 504 := by
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 7} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 7) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- `w_10(ℚ) = 264 = 2 ^ 3 * 3 * 11`. The prime `5` does not occur, as `5 - 1` does not divide
`10`. -/
theorem wInvariant_rat_ten : wInvariant ℚ (AlgebraicClosure ℚ) 10 = 264 := by
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 11} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 3) (v := 0) (by norm_num) (by norm_num),
    padicValInt_eq_of_dvd_of_not_dvd (p := 11) (v := 0) (by norm_num) (by norm_num)]
  norm_num

end Rat

section Gaussian

/-- The field `ℚ(i)`. -/
local notation "ℚi" => GaussianField

/-- The `2`-primary part of `W_1(ℚ(i))` has order `4`. -/
theorem natCard_primary_gaussian_one_two :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) 1 2) = 4 := by
  rw [natCard_primary_two_of_isCyclotomicExtension_four _ _ one_ne_zero, padicValInt.one]
  norm_num

/-- The `2`-primary part of `W_2(ℚ(i))` has order `8`. -/
theorem natCard_primary_gaussian_two_two :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) 2 2) = 8 := by
  rw [natCard_primary_two_of_isCyclotomicExtension_four _ _ two_ne_zero,
    padicValInt_eq_of_dvd_of_not_dvd (v := 1) (by norm_num) (by norm_num)]
  norm_num

/-- `w_3(ℚ(i)) = 4`: the formula for `ℚ(i)` holds in odd weight too, where `w_3(ℚ) = 2`. -/
theorem wInvariant_gaussian_three : wInvariant ℚi (AlgebraicClosure ℚi) 3 = 4 := by
  rw [wInvariant_of_isCyclotomicExtension_four _ _ (by norm_num),
    show Finset.filter _ _ = ∅ by decide, Finset.prod_empty,
    padicValInt.eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- `w_2(ℚ(i)) = 24`. -/
theorem wInvariant_gaussian_two : wInvariant ℚi (AlgebraicClosure ℚi) 2 = 24 :=
  wInvariant_two_of_isCyclotomicExtension_four _ _

end Gaussian

section SqrtNegTwo

/-- `-2` is not a square, so `QuadraticAlgebra ℚ (-2) 0` is the number field `ℚ(√-2)`. -/
local instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- The field `ℚ(√-2)`. -/
local notation "ℚ√-2" => QuadraticAlgebra ℚ (-2) 0

private theorem finrank_sqrtNegTwo : Module.finrank ℚ ℚ√-2 = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

/-- The `2`-primary part of `W_1(ℚ(√-2))` has order `2`. -/
theorem natCard_primary_sqrtNegTwo_one_two :
    Nat.card (primary ℚ√-2 (AlgebraicClosure ℚ√-2) 1 2) = 2 :=
  natCard_primary_two_of_odd not_isSquare_neg_one_sqrtNegTwo odd_one

/-- The `2`-primary part of `W_2(ℚ(√-2))` has order `8`. The largest order of a root of unity of
two-power order in `ℚ(√-2, i)` is `8`, and `ℚ(√-2)` is not exceptional. -/
theorem natCard_primary_sqrtNegTwo_two_two :
    Nat.card (primary ℚ√-2 (AlgebraicClosure ℚ√-2) 2 2) = 8 := by
  let E := CyclotomicField 4 ℚ√-2
  have : IsCyclotomicExtension {4} ℚ√-2 E := CyclotomicField.isCyclotomicExtension 4 ℚ√-2
  obtain ⟨x, hx⟩ := (IsCyclotomicExtension.isSquare_neg_one ℚ√-2 E).exists_sq
  obtain ⟨s, hs⟩ := (isSquare_neg_two.map (algebraMap ℚ√-2 E)).exists_sq
  rw [map_neg, map_ofNat] at hs
  have hζ : IsPrimitiveRoot ((1 + x) / s) (2 ^ 3) :=
    isPrimitiveRoot_one_add_div_of_sq_eq_neg_one_of_sq_eq_neg_two hx.symm hs.symm
  -- `E` has degree `4 < φ(16)`.
  have hmax (ξ : E) : ¬ IsPrimitiveRoot ξ (2 ^ (3 + 1)) := fun hξ ↦ by
    have h := hξ.lcm_totient_le_finrank_rat hξ
    rw [← Module.finrank_mul_finrank ℚ ℚ√-2 E, finrank_sqrtNegTwo,
      IsCyclotomicExtension.finrank_four_eq_two not_isSquare_neg_one_sqrtNegTwo E] at h
    exact absurd h (by decide)
  rw [natCard_primary_two_of_not_isExceptional E
    (IsExceptional.not_of_sqrt_neg_two_mem isSquare_neg_two) not_isSquare_neg_one_sqrtNegTwo hζ hmax
    two_ne_zero even_two, padicValInt_eq_of_dvd_of_not_dvd (v := 1) (by norm_num) (by norm_num)]
  norm_num

end SqrtNegTwo

section LocalField

/-- The number `w_2(ℚ_3)` is `(3 ^ 2 - 1) * 3 = 24`. -/
theorem wInvariant_two_ratPadic_three : wInvariant ℚ_[3] (AlgebraicClosure ℚ_[3]) 2 = 24 := by
  rw [wInvariant_ratPadic _ (by norm_num), ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- For `p ≥ 5` the number `w_2(ℚ_p)` is `p ^ 2 - 1`, as `p - 1` does not divide `2`. -/
theorem wInvariant_two_ratPadic {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    wInvariant ℚ_[p] (AlgebraicClosure ℚ_[p]) 2 = p ^ 2 - 1 := by
  have h : ¬ ((p - 1 : ℕ) : ℤ) ∣ 2 := fun h ↦ by
    have := Int.le_of_dvd two_pos h
    omega
  rw [wInvariant_ratPadic _ (by omega), ite_eq_right h]
  simp

/-- The `3`-primary part of `W_6(ℚ_3)` has order `9`, as for `ℚ`. -/
theorem natCard_primary_six_ratPadic_three :
    Nat.card (primary ℚ_[3] (AlgebraicClosure ℚ_[3]) 6 3) = 9 := by
  rw [natCard_primary_ratPadic _ (by norm_num) (by norm_num), ite_eq_left (by norm_num),
    padicValInt_three_six]
  norm_num

/-- The `p`-primary part of `W_1(ℚ_p)` is trivial for `p` odd: `ℚ_p` contains no root of unity of
order `p`. -/
theorem natCard_primary_one_ratPadic {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (primary ℚ_[p] (AlgebraicClosure ℚ_[p]) 1 p) = 1 := by
  rw [natCard_primary_ratPadic _ hp2 one_ne_zero, ite_eq_right]
  have := hp.out.two_le
  exact fun h ↦ hp2 (by have := Int.le_of_dvd one_pos h; omega)

private theorem padicValInt_two_two : padicValInt 2 2 = 1 :=
  padicValInt_self

/-- The number `w_2(ℚ_2)` is `(2 ^ 2 - 1) * 8 = 24`. -/
theorem wInvariant_two_ratPadic_two : wInvariant ℚ_[2] (AlgebraicClosure ℚ_[2]) 2 = 24 := by
  rw [wInvariant_ratPadic_two, ite_eq_right (by decide), padicValInt_two_two]
  norm_num

/-- The `2`-primary part of `W_1(ℚ_2)` has order `2`. -/
theorem natCard_primary_one_ratPadic_two :
    Nat.card (primary ℚ_[2] (AlgebraicClosure ℚ_[2]) 1 2) = 2 := by
  rw [natCard_primary_two_ratPadic _ one_ne_zero, ite_eq_left odd_one]

/-- For an unramified extension `L` of `ℚ_p`, the `p`-primary part of `W_2(L)` has order `8` if
`p = 2`, order `3` if `p = 3`, and is trivial if `p ≥ 5`. -/
theorem natCard_primary_two_of_isUnramified {p : ℕ} [hp : Fact p.Prime] (L : Type*)
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra ℚ_[p] L] [ValuativeExtension ℚ_[p] L] [IsUnramified ℚ_[p] L] (K : Type*) [Field K]
    [Algebra L K] [Normal L K] [∀ n, HasEnoughRootsOfUnity K (p ^ n)] :
    Nat.card (primary L K 2 p) = if p = 2 then 8 else if p = 3 then 3 else 1 := by
  have hL : Irreducible (p : 𝒪[L]) := by
    simpa using IsUnramified.irreducible_algebraMap (L := L) (Padic.irreducible_natCast_self p)
  split_ifs with h2 h3
  · subst h2
    rw [natCard_primary_two_of_irreducible_two (by exact_mod_cast hL) two_ne_zero,
      ite_eq_right (by decide), padicValInt_two_two]
    norm_num
  · subst h3
    rw [natCard_primary_of_irreducible_natCast h2 hL two_ne_zero, ite_eq_left (by norm_num),
      padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]
  · rw [natCard_primary_of_irreducible_natCast h2 hL two_ne_zero, ite_eq_right]
    intro hdvd
    have := Int.le_of_dvd two_pos hdvd
    have := hp.out.two_le
    omega

section SqrtTwoPadic

/-- `2` is not a square in `ℚ_2`, so `QuadraticAlgebra ℚ_[2] 2 0` is the field `ℚ_2(√2)`. -/
local instance factNotIsSquareTwoPadic : Fact (¬ IsSquare (2 : ℚ_[2])) :=
  ⟨not_isSquare_two_ratPadic⟩

/-- The field `ℚ_2(√2)`. -/
local notation "ℚ₂√2" => QuadraticAlgebra ℚ_[2] 2 0

/-- The `2`-primary part of `W_2(ℚ_2(√2))` has order `16`. The largest order of a root of unity of
two-power order in `ℚ_2(√2, i)` is `8`, and `ℚ_2(√2)` is exceptional. -/
theorem natCard_primary_sqrtTwoPadic_two_two :
    Nat.card (primary ℚ₂√2 (AlgebraicClosure ℚ₂√2) 2 2) = 16 := by
  have : CharZero ℚ₂√2 := charZero_of_injective_algebraMap (algebraMap ℚ_[2] ℚ₂√2).injective
  have hF : Module.finrank ℚ_[2] ℚ₂√2 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  let E := CyclotomicField 4 ℚ₂√2
  have : IsCyclotomicExtension {4} ℚ₂√2 E := CyclotomicField.isCyclotomicExtension 4 ℚ₂√2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ 3) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot_eight E (.inl isSquare_two_sqrtTwoPadic)
  rw [natCard_primary_two_of_isExceptional E isExceptional_sqrtTwoPadic hζ
    (not_isPrimitiveRoot_sixteen_of_finrank_eq_two hF E) two_ne_zero even_two, padicValInt_two_two]
  norm_num

end SqrtTwoPadic

section SqrtNegTwoPadic

/-- `-2` is not a square in `ℚ_2`, so `QuadraticAlgebra ℚ_[2] (-2) 0` is the field `ℚ_2(√-2)`. -/
local instance factNotIsSquareNegTwoPadic : Fact (¬ IsSquare (-2 : ℚ_[2])) :=
  ⟨not_isSquare_neg_two_ratPadic⟩

/-- The field `ℚ_2(√-2)`. -/
local notation "ℚ₂√-2" => QuadraticAlgebra ℚ_[2] (-2) 0

/-- The `2`-primary part of `W_2(ℚ_2(√-2))` has order `8`. The largest order of a root of unity of
two-power order in `ℚ_2(√-2, i)` is `8`, as for `ℚ_2(√2)`, but `ℚ_2(√-2)` is not exceptional. -/
theorem natCard_primary_sqrtNegTwoPadic_two_two :
    Nat.card (primary ℚ₂√-2 (AlgebraicClosure ℚ₂√-2) 2 2) = 8 := by
  have : CharZero ℚ₂√-2 := charZero_of_injective_algebraMap (algebraMap ℚ_[2] ℚ₂√-2).injective
  have hF : Module.finrank ℚ_[2] ℚ₂√-2 = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have h2 := isSquare_neg_two_sqrtNegTwoPadic
  let E := CyclotomicField 4 ℚ₂√-2
  have : IsCyclotomicExtension {4} ℚ₂√-2 E := CyclotomicField.isCyclotomicExtension 4 ℚ₂√-2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ 3) :=
    IsCyclotomicExtension.exists_isPrimitiveRoot_eight E (.inr h2)
  rw [natCard_primary_two_of_not_isExceptional E (IsExceptional.not_of_sqrt_neg_two_mem h2)
    (not_isSquare_neg_one_of_finrank_eq_two hF (.inr h2)) hζ
    (not_isPrimitiveRoot_sixteen_of_finrank_eq_two hF E) two_ne_zero even_two, padicValInt_two_two]
  norm_num

end SqrtNegTwoPadic

end LocalField

end TauCeti.Examples.WInvariant
