/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Cyclotomic.WInvariant.OddPrimary
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.WInvariant.DyadicPrimary
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Finite
import TauCeti.NumberTheory.Cyclotomic.WInvariant.Rat
import TauCeti.RingTheory.RootsOfUnity.Basic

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
* `W_1(ℚ(i))` and `W_2(ℚ(i))` have `2`-primary parts of orders `4` and `8`, and `w_2(ℚ(i)) = 24`.
* `W_1(ℚ(√-2))` and `W_2(ℚ(√-2))` have `2`-primary parts of orders `2` and `8`. As `ℚ(√-2, i)`
  contains the eighth roots of unity, the formula for exceptional fields would give `16` for `W_2`.
-/

public section

open TauCeti.WInvariant

namespace TauCeti.Examples.WInvariant

/-- The `3`-primary part of `W_1(ℚ)` is trivial, as `3 - 1` does not divide `1`. -/
theorem natCard_primary_one_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 1 3) = 1 := by
  rw [natCard_primary_rat _ (by norm_num) one_ne_zero, ite_eq_right (by norm_num)]

/-- The `3`-primary part of `W_2(ℚ)` has order `3`. -/
theorem natCard_primary_two_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 2 3) = 3 := by
  rw [natCard_primary_rat _ (by norm_num) two_ne_zero, ite_eq_left (by norm_num),
    padicValInt.eq_zero_of_not_dvd (by norm_num), add_zero, pow_one]

/-- The `3`-primary part of `W_6(ℚ)` has order `9`, as `3` divides `6`. -/
theorem natCard_primary_six_three : Nat.card (primary ℚ (AlgebraicClosure ℚ) 6 3) = 9 := by
  have h : padicValInt 3 6 = 1 := by
    rw [show (6 : ℤ) = 3 * 2 by norm_num, padicValInt.mul (by norm_num) (by norm_num),
      show padicValInt 3 3 = 1 from padicValInt_self,
      padicValInt.eq_zero_of_not_dvd (by norm_num)]
  rw [natCard_primary_rat _ (by norm_num) (by norm_num), ite_eq_left (by norm_num), h]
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

/-- The value `v` of the `p`-adic valuation at `i`, checked by divisibility. -/
private theorem padicValInt_eq {p v : ℕ} [Fact p.Prime] {i : ℤ} (h : (p : ℤ) ^ v ∣ i)
    (h' : ¬ (p : ℤ) ^ (v + 1) ∣ i) : padicValInt p i = v := by
  have hi : i ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  rw [padicValInt_dvd_iff, or_iff_right hi] at h h'
  omega

section Rat

/-- `w_1(ℚ) = 2`. -/
theorem wInvariant_rat_one : wInvariant ℚ (AlgebraicClosure ℚ) 1 = 2 :=
  wInvariant_rat_of_odd _ odd_one

/-- `w_2(ℚ) = 24 = 2 ^ 3 * 3`. -/
theorem wInvariant_rat_two : wInvariant ℚ (AlgebraicClosure ℚ) 2 = 24 := by
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide), show Finset.filter _ _ = {3} by decide,
    Finset.prod_singleton, padicValInt_eq (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq (p := 3) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- `w_{-2}(ℚ) = 24`: negative weights are allowed. -/
theorem wInvariant_rat_neg_two : wInvariant ℚ (AlgebraicClosure ℚ) (-2) = 24 := by
  rw [wInvariant_neg, wInvariant_rat_two]

/-- `w_4(ℚ) = 240 = 2 ^ 4 * 3 * 5`. -/
theorem wInvariant_rat_four : wInvariant ℚ (AlgebraicClosure ℚ) 4 = 240 := by
  have := Fact.mk Nat.prime_five
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 5} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq (p := 2) (v := 2) (by norm_num) (by norm_num),
    padicValInt_eq (p := 3) (v := 0) (by norm_num) (by norm_num),
    padicValInt_eq (p := 5) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- `w_6(ℚ) = 504 = 2 ^ 3 * 3 ^ 2 * 7`. -/
theorem wInvariant_rat_six : wInvariant ℚ (AlgebraicClosure ℚ) 6 = 504 := by
  have := Fact.mk Nat.prime_seven
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 7} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq (p := 3) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq (p := 7) (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- `w_10(ℚ) = 264 = 2 ^ 3 * 3 * 11`. The prime `5` does not occur, as `5 - 1` does not divide
`10`. -/
theorem wInvariant_rat_ten : wInvariant ℚ (AlgebraicClosure ℚ) 10 = 264 := by
  have := Fact.mk Nat.prime_eleven
  rw [wInvariant_rat_of_even _ (by norm_num) (by decide),
    show Finset.filter _ _ = {3, 11} by decide, Finset.prod_pair (by norm_num),
    padicValInt_eq (p := 2) (v := 1) (by norm_num) (by norm_num),
    padicValInt_eq (p := 3) (v := 0) (by norm_num) (by norm_num),
    padicValInt_eq (p := 11) (v := 0) (by norm_num) (by norm_num)]
  norm_num

end Rat

/-- A number field with a primitive `m`-th and a primitive `n`-th root of unity has degree at least
`φ(lcm m n)`. -/
private theorem totient_lcm_le_finrank {E : Type*} [Field E] [NumberField E] {m n : ℕ} [NeZero m]
    [NeZero n] {ζ ξ : E} (hζ : IsPrimitiveRoot ζ m) (hξ : IsPrimitiveRoot ξ n) :
    (m.lcm n).totient ≤ Module.finrank ℚ E :=
  hζ.lcm_totient_le_finrank hξ
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos m) (NeZero.pos n)))

section Gaussian

/-- The field `ℚ(i)`. -/
local notation "ℚi" => CyclotomicField 4 ℚ

private theorem isCyclotomicExtension_four : IsCyclotomicExtension {4} ℚ ℚi :=
  CyclotomicField.isCyclotomicExtension 4 ℚ

private theorem finrank_gaussian : Module.finrank ℚ ℚi = 2 :=
  have := isCyclotomicExtension_four
  IsCyclotomicExtension.finrank_four_eq_two
    (fun h ↦ IsExceptional.not_of_sqrt_neg_one_mem h .rat) _

private theorem isSquare_neg_one_gaussian : IsSquare (-1 : ℚi) := by
  have := isCyclotomicExtension_four
  exact ⟨_, (sq _).symm.trans (IsCyclotomicExtension.zeta_spec 4 ℚ ℚi).sq_eq_neg_one |>.symm⟩

/-- For `i ≠ 0`, the `2`-primary part of `W_i(ℚ(i))` has order `2 ^ (2 + v₂(i))`. -/
theorem natCard_primary_gaussian_two {i : ℤ} (hi : i ≠ 0) :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) i 2) = 2 ^ (2 + padicValInt 2 i) := by
  let E := CyclotomicField 4 ℚi
  have : IsCyclotomicExtension {4} ℚi E := CyclotomicField.isCyclotomicExtension 4 ℚi
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚi E) (2 ^ 2) :=
    IsCyclotomicExtension.zeta_spec 4 ℚi E
  refine natCard_primary_two_of_isSquare_neg_one E isSquare_neg_one_gaussian hζ (fun ξ hξ ↦ ?_) hi
  -- `E = ℚ(i)` has degree `2 < φ(8)`.
  have h := totient_lcm_le_finrank hξ hξ
  rw [← Module.finrank_mul_finrank ℚ ℚi E, finrank_gaussian,
    (IsCyclotomicExtension.finrank_four_eq_one_iff ℚi E).2 isSquare_neg_one_gaussian] at h
  exact absurd h (by decide)

/-- The `2`-primary part of `W_1(ℚ(i))` has order `4`. -/
theorem natCard_primary_gaussian_one_two :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) 1 2) = 4 := by
  rw [natCard_primary_gaussian_two one_ne_zero, padicValInt.one]
  norm_num

/-- The `2`-primary part of `W_2(ℚ(i))` has order `8`. -/
theorem natCard_primary_gaussian_two_two :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) 2 2) = 8 := by
  rw [natCard_primary_gaussian_two two_ne_zero,
    padicValInt_eq (v := 1) (by norm_num) (by norm_num)]
  norm_num

/-- For an odd prime `ℓ`, the extension `ℚ(i, μ_ℓ) / ℚ(i)` has degree `ℓ - 1`. -/
private theorem finrank_gaussian_cyclotomic {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (E : Type*)
    [Field E] [Algebra ℚi E] [IsCyclotomicExtension {ℓ} ℚi E] : Module.finrank ℚi E = ℓ - 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have := isCyclotomicExtension_four
  have : NumberField E := IsCyclotomicExtension.numberField {ℓ} ℚi E
  have hcop : Nat.Coprime 4 ℓ :=
    ((Nat.coprime_primes Nat.prime_two hℓ).2 h2.symm).pow_left 2
  have hle := IsCyclotomicExtension.finrank_le_totient (n := ℓ) ℚi E
  have h := totient_lcm_le_finrank
    ((IsCyclotomicExtension.zeta_spec 4 ℚ ℚi).map_of_injective (algebraMap ℚi E).injective)
    (IsCyclotomicExtension.zeta_spec ℓ ℚi E)
  rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, ← Module.finrank_mul_finrank ℚ ℚi E, finrank_gaussian,
    show Nat.totient 4 = 2 by decide] at h
  rw [Nat.totient_prime hℓ] at h hle
  omega

/-- The `3`-primary part of `W_2(ℚ(i))` has order `3`. -/
theorem natCard_primary_gaussian_two_three :
    Nat.card (primary ℚi (AlgebraicClosure ℚi) 2 3) = 3 := by
  let E := CyclotomicField 3 ℚi
  have : IsCyclotomicExtension {3} ℚi E := CyclotomicField.isCyclotomicExtension 3 ℚi
  have hE : Module.finrank ℚi E = 2 := finrank_gaussian_cyclotomic Nat.prime_three (by norm_num) E
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 3 ℚi E) (3 ^ 1) :=
    IsCyclotomicExtension.zeta_spec 3 ℚi E
  -- `E` has degree `4 < φ(9)`.
  have hmax (ξ : E) : ¬ IsPrimitiveRoot ξ (3 ^ (1 + 1)) := fun hξ ↦ by
    have h := totient_lcm_le_finrank hξ hξ
    rw [← Module.finrank_mul_finrank ℚ ℚi E, finrank_gaussian, hE] at h
    exact absurd h (by decide)
  rw [natCard_primary_of_odd (by norm_num) E hζ hmax two_ne_zero, hE, ite_eq_left (by norm_num),
    padicValInt_eq (v := 0) (by norm_num) (by norm_num)]
  norm_num

/-- **`w_2(ℚ(i)) = 24`.** -/
theorem wInvariant_gaussian_two : wInvariant ℚi (AlgebraicClosure ℚi) 2 = 24 := by
  have := finite_of_numberField ℚi (AlgebraicClosure ℚi) two_ne_zero
  rw [wInvariant_eq_prod_primary_of_forall_notMem (S := {2, 3})
    (by simp [Nat.prime_two, Nat.prime_three]), Finset.prod_pair (by norm_num),
    natCard_primary_gaussian_two_two, natCard_primary_gaussian_two_three]
  · norm_num
  -- For a prime `ℓ ≥ 5` the degree `ℓ - 1` of `ℚ(i, μ_ℓ) / ℚ(i)` does not divide `2`.
  intro ℓ hℓ hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : IsCyclotomicExtension {ℓ} ℚi (CyclotomicField ℓ ℚi) :=
    CyclotomicField.isCyclotomicExtension ℓ ℚi
  rw [primary_eq_bot_iff (CyclotomicField ℓ ℚi), finrank_gaussian_cyclotomic hℓ hmem.1]
  have h2 := hℓ.two_le
  exact fun h ↦ by have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.1 h); omega

end Gaussian

section SqrtNegTwo

/-- `-2` is not a square, so `QuadraticAlgebra ℚ (-2) 0` is the number field `ℚ(√-2)`. -/
local instance factNotIsSquareNegTwo : Fact (¬ IsSquare (-2 : ℚ)) :=
  ⟨not_isSquare_of_neg (by norm_num)⟩

/-- The field `ℚ(√-2)`. -/
local notation "ℚ√-2" => QuadraticAlgebra ℚ (-2) 0

private theorem isSquare_neg_two : IsSquare (-2 : ℚ√-2) :=
  ⟨QuadraticAlgebra.omega, by rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp⟩

/-- A field of characteristic zero containing `√-1` and `√-2` contains a primitive eighth root of
unity. -/
private theorem exists_isPrimitiveRoot_eight {E : Type*} [Field E] [CharZero E]
    (h1 : IsSquare (-1 : E)) (h2 : IsSquare (-2 : E)) : ∃ ζ : E, IsPrimitiveRoot ζ (2 ^ 3) := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  -- The square of `ζ = (1 + x) / (x s)` is `x`.
  have hsq : ((1 + x) / (x * s)) ^ 2 = x := by
    field_simp
    linear_combination (-1 + x * s ^ 2) * hx - x * hs
  have h4 : ((1 + x) / (x * s)) ^ 2 ^ 2 = -1 := by
    rw [show 2 ^ 2 = 2 * 2 by norm_num, pow_mul, hsq, sq, ← hx]
  refine ⟨(1 + x) / (x * s), IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (n := 2) ?_ ?_)⟩
  · rw [h4]
    norm_num
  · rw [pow_succ 2 2, pow_mul, h4, neg_one_sq]

private theorem finrank_sqrtNegTwo : Module.finrank ℚ ℚ√-2 = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

private theorem not_isSquare_neg_one_sqrtNegTwo : ¬ IsSquare (-1 : ℚ√-2) := fun h ↦ by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_eight h isSquare_neg_two
  have h := totient_lcm_le_finrank hζ hζ
  rw [finrank_sqrtNegTwo] at h
  exact absurd h (by decide)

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
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_eight (E := E)
    ⟨_, (sq _).symm.trans (IsCyclotomicExtension.zeta_spec 4 ℚ√-2 E).sq_eq_neg_one |>.symm⟩
    (by simpa only [map_neg, map_ofNat] using isSquare_neg_two.map (algebraMap ℚ√-2 E))
  -- `E` has degree `4 < φ(16)`.
  have hmax (ξ : E) : ¬ IsPrimitiveRoot ξ (2 ^ (3 + 1)) := fun hξ ↦ by
    have h := totient_lcm_le_finrank hξ hξ
    rw [← Module.finrank_mul_finrank ℚ ℚ√-2 E, finrank_sqrtNegTwo,
      IsCyclotomicExtension.finrank_four_eq_two not_isSquare_neg_one_sqrtNegTwo E] at h
    exact absurd h (by decide)
  rw [natCard_primary_two_of_not_isExceptional E
    (IsExceptional.not_of_sqrt_neg_two_mem isSquare_neg_two) not_isSquare_neg_one_sqrtNegTwo hζ hmax
    two_ne_zero even_two, padicValInt_eq (v := 1) (by norm_num) (by norm_num)]
  norm_num

end SqrtNegTwo

end TauCeti.Examples.WInvariant
