/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Expansion
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Graded
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.ValuationClass
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Localization.Int
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Two projectors in `2`-adic valuation: Taylor collections and digits

Let `2` be invertible in `R`, for instance `R = ℤ[1/2]` or `R = ℚ`. The projector `e` of the
completion `R[q]^{n > 0}` onto the odd orders has the Taylor collection which is `1` at the odd
orders and `0` at the even ones. When every factorial is a unit of `R` it is the preimage of this
collection under the rational Taylor isomorphism. Its first four normalized digits are

`1`, `(-1 + q) / 4`, `(1 - q + q²) / 8`, `(-5 + 2q + q² + 4q³) / 32`.

The square of a root of unity of order `m` has order `m / gcd(m, 2)`, which is odd exactly when `m`
is odd or congruent to `2` modulo `4`. So `e(q²) - e(q)` is the projector onto the orders congruent
to `2` modulo `4`. Its first four normalized digits are

`0`, `(1 - q) / 4`, `(-1 + q - q²) / 8`, `(1 - 2q + 3q² - 4q³) / 32`.

The digits are read off modulo `P_4 = Φ₁⁴ Φ₂² Φ₃ Φ₄`: each finite sum `∑_{n < 4} a_n P_n` is one
modulo the factors of the orders in the class and zero modulo the others. Finitely many digits do
not show that a projector over `ℚ` has coefficients in `ℤ[1/2]`. This holds because the projectors
are already defined over `ℤ[1/2]`, and they are compatible with coefficient change. They do not come
from the completion over `ℤ`, which is a domain.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.3, Example 5.7, (338)–(341), p. 66.
-/

public section

open Polynomial TauCeti CycloCompletion PolyFamilyLimit

open scoped Nat

namespace TauCeti.Examples

/-! ### The orders of `2`-adic valuation zero and one -/

/-- The valuation class of the zero tuple for `Δ = 2` consists of the odd orders. -/
theorem mem_valuationOrders_two_zero {n : ℕ} : n ∈ valuationOrders 2 0 ↔ Odd n := by
  rw [mem_valuationOrders_zero two_ne_zero, Nat.coprime_two_right, and_iff_right_iff_imp]
  exact Odd.pos

/-- The valuation class of the tuple one for `Δ = 2` consists of the orders `n ≡ 2 (mod 4)`. -/
theorem mem_valuationOrders_two_one {n : ℕ} : n ∈ valuationOrders 2 1 ↔ n % 4 = 2 := by
  rw [mem_valuationOrders_iff_of_prime Nat.prime_two, Pi.one_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) hn.ne'
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) hn.ne'
  omega

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-! ### The odd-order projector -/

/-- **The Taylor collection of the odd-order projector** is `1` at the odd orders and `0` at the
even ones. -/
@[simp]
theorem iota_oddProjector (m : ℕ+) :
    iota R (oddProjector R) m = if Odd (m : ℕ) then 1 else 0 := by
  classical
  rw [oddProjector_eq_valuationOrdersEquiv_symm_single, iota_valuationOrdersEquiv_symm_single]
  simp only [mem_valuationOrders_two_zero]

/-- The coordinates of the odd-order projector at the orders one, two and three are `1`, `0`
and `1`. -/
example : iota R (oddProjector R) 1 = 1 ∧ iota R (oddProjector R) 2 = 0 ∧
    iota R (oddProjector R) 3 = 1 :=
  ⟨(iota_oddProjector 1).trans (ite_eq_left (by decide)),
    (iota_oddProjector 2).trans (ite_eq_right (by decide)),
    (iota_oddProjector 3).trans (ite_eq_left (by decide))⟩

/-- When every factorial is a unit, for instance over `ℚ`, the odd-order projector is the preimage,
under the rational Taylor isomorphism, of the Taylor collection which is `1` at the odd orders and
`0` at the even ones. -/
theorem iotaEquiv_symm_odd (h : ∀ N : ℕ, IsUnit (N ! : R)) :
    (iotaEquiv R h).symm (fun m ↦ if Odd (m : ℕ) then 1 else 0) = oddProjector R := by
  rw [AlgEquiv.symm_apply_eq, iotaEquiv_apply]
  exact (_root_.funext iota_oddProjector).symm

/-- The odd-order projector is compatible with coefficient change. -/
@[simp]
theorem map_oddProjector {R' : Type*} [CommRing R'] [Invertible (2 : R')] (f : R →+* R') :
    map f {n | 0 < n} (oddProjector R) = oddProjector R' := by
  simp only [oddProjector_eq_valuationOrdersEquiv_symm_single, map_valuationOrdersEquiv_symm_single]

private theorem degree_C_pow_mul_le (k : ℕ) {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (C (⅟2 : R) ^ k * p).degree ≤ n := by
  rw [← C_pow]
  exact degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hp)

private theorem sq_eq : C (⅟2 : R) ^ 2 = 8 * C ⅟2 ^ 5 := by
  have h : (⅟2 : R) ^ 2 = 8 * ⅟2 ^ 5 := by
    linear_combination -((⅟2 : R) ^ 2 * (1 + 2 * ⅟2 + 4 * ⅟2 ^ 2)) * mul_invOf_self (2 : R)
  simpa [C_ofNat] using congrArg C h

private theorem cube_eq : C (⅟2 : R) ^ 3 = 4 * C ⅟2 ^ 5 := by
  have h : (⅟2 : R) ^ 3 = 4 * ⅟2 ^ 5 := by
    linear_combination -((⅟2 : R) ^ 3 * (1 + 2 * ⅟2)) * mul_invOf_self (2 : R)
  simpa [C_ofNat] using congrArg C h

private theorem one_eq : (1 : R[X]) = 32 * C ⅟2 ^ 5 := by
  have h : (1 : R) = 32 * ⅟2 ^ 5 := by
    linear_combination -(1 + 2 * ⅟2 + 4 * ⅟2 ^ 2 + 8 * ⅟2 ^ 3 + 16 * ⅟2 ^ 4 : R) *
      mul_invOf_self (2 : R)
  simpa [C_ofNat] using congrArg C h

/-- **The digits of the odd-order projector.** Its first four normalized digits are `1`,
`(-1 + q) / 4`, `(1 - q + q²) / 8` and `(-5 + 2q + q² + 4q³) / 32`. -/
theorem factorialDigit_oddProjector (n : Fin 4) : (oddProjector R).factorialDigit n =
    ![1, C ⅟2 ^ 2 * (-1 + X), C ⅟2 ^ 3 * (1 - X + X ^ 2),
      C ⅟2 ^ 5 * (-5 + 2 * X + X ^ 2 + 4 * X ^ 3)] n := by
  refine factorialDigit_eq_of_proj_eq_mk_sum (fun n ↦ ?_) ?_ n
  · fin_cases n
    exacts [degree_one_le, degree_C_pow_mul_le 2 (by compute_degree),
      degree_C_pow_mul_le 3 (by compute_degree), degree_C_pow_mul_le 5 (by compute_degree)]
  have hsum : ∑ n : Fin 4, (![1, C ⅟2 ^ 2 * (-1 + X), C ⅟2 ^ 3 * (1 - X + X ^ 2),
      C ⅟2 ^ 5 * (-5 + 2 * X + X ^ 2 + 4 * X ^ 3)] n : R[X]) * factorialPoly R n =
      C ⅟2 ^ 5 * (23 + 15 * X + 5 * X ^ 3 - 18 * X ^ 4 - 3 * X ^ 5 + 8 * X ^ 6 + 3 * X ^ 7 +
        3 * X ^ 8 - 4 * X ^ 9) := by
    simp [Fin.sum_univ_succ, factorialPoly_succ, sq_eq, cube_eq]
    linear_combination one_eq (R := R)
  rw [hsum, oddProjector_eq_valuationOrdersEquiv_symm_single]
  refine CycloCompletion.proj_valuationOrdersEquiv_symm_single (isUnit_of_invertible (2 : R))
    (f := cyclotomic 1 R ^ 4 * cyclotomic 3 R) (g := cyclotomic 2 R ^ 2 * cyclotomic 4 R)
    (mul_mem (cyclotomic_pow_mem_cycloIndex (mem_valuationOrders_two_zero.2 (by decide)) 4)
      (cyclotomic_mem_cycloIndex (mem_valuationOrders_two_zero.2 (by decide))))
    (mul_mem (cyclotomic_pow_mem_cycloIndex (by simp) 2)
      (cyclotomic_mem_cycloIndex (by
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_valuationOrders_two_zero]; decide)))
    (dvd_of_eq (by rw [coe_factorialIndex_four]; ring))
    ⟨-C ⅟2 ^ 5 * (9 + 12 * X + 9 * X ^ 2 + 4 * X ^ 3), ?_⟩
    ⟨C ⅟2 ^ 5 * (23 - 31 * X + 16 * X ^ 2 - 11 * X ^ 3 + 11 * X ^ 4 - 4 * X ^ 5), ?_⟩
  · rw [cyclotomic_one, cyclotomic_three]
    linear_combination -one_eq (R := R)
  · rw [cyclotomic_two, cyclotomic_four]
    ring

/-! ### The projector onto the orders of `2`-adic valuation one -/

variable (R) in
/-- The projector onto the orders `n ≡ 2 (mod 4)`, as the difference `e(q²) - e(q)` for the
odd-order projector `e`: the square of a root of unity has odd order exactly when the order of the
root is odd or twice an odd number. -/
noncomputable def twoModFourProjector : CycloCompletion R {n | 0 < n} :=
  expand R 2 (fun _ _ hm ↦ Nat.div_gcd_pos_of_pos_left 2 hm) (oddProjector R) - oddProjector R

/-- The projector onto the orders `n ≡ 2 (mod 4)` is `e(q²) - e(q)`, for the odd-order projector
`e`. -/
theorem twoModFourProjector_def : twoModFourProjector R =
    expand R 2 (fun _ _ hm ↦ Nat.div_gcd_pos_of_pos_left 2 hm) (oddProjector R) -
      oddProjector R := (rfl)

/-- `e(q²) - e(q)` is the idempotent of the class of `2`-adic valuation one. -/
theorem twoModFourProjector_eq_valuationOrdersEquiv_symm_single : twoModFourProjector R =
    (valuationOrdersEquiv (R := R) (Δ := 2) (isUnit_of_invertible (2 : R))).symm
      (Pi.single 1 1) := by
  rw [twoModFourProjector_def, oddProjector_eq_valuationOrdersEquiv_symm_single,
    expand_valuationOrdersEquiv_symm_single _ two_ne_zero, ← map_sub]
  congr 1
  funext a
  -- A tuple `a` has a single entry `a 2`, and `a 2 - 1 = 0` exactly when it is `0` or `1`.
  have h2 (p : Nat.primeFactors 2) : p = ⟨2, by simp [Nat.prime_two]⟩ :=
    Subtype.ext (by simpa [Nat.prime_two.primeFactors] using p.property)
  have : Unique (Nat.primeFactors 2) := ⟨⟨_⟩, h2⟩
  have ha : (fun p : Nat.primeFactors 2 ↦ a p - Nat.factorization 2 p) = 0 ↔ a = 0 ∨ a = 1 := by
    simp only [funext_iff, Unique.forall_iff, h2 default, Nat.prime_two.factorization_self,
      Pi.zero_apply, Pi.one_apply]
    omega
  simp only [Pi.sub_apply, ha]
  rcases eq_or_ne a 0 with rfl | h0
  · simp
  rcases eq_or_ne a 1 with rfl | h1
  · simp
  · simp [h0, h1]

/-- **The Taylor collection of `e(q²) - e(q)`** is `1` at the orders congruent to `2` modulo `4` and
`0` at the others. -/
@[simp]
theorem iota_twoModFourProjector (m : ℕ+) :
    iota R (twoModFourProjector R) m = if (m : ℕ) % 4 = 2 then 1 else 0 := by
  classical
  rw [twoModFourProjector_eq_valuationOrdersEquiv_symm_single,
    iota_valuationOrdersEquiv_symm_single]
  simp only [mem_valuationOrders_two_one]

/-- The projector `e(q²) - e(q)` is compatible with coefficient change. -/
@[simp]
theorem map_twoModFourProjector {R' : Type*} [CommRing R'] [Invertible (2 : R')] (f : R →+* R') :
    map f {n | 0 < n} (twoModFourProjector R) = twoModFourProjector R' := by
  rw [twoModFourProjector_def, map_sub, CycloCompletion.map_expand, map_oddProjector,
    twoModFourProjector_def]

/-- **The digits of `e(q²) - e(q)`.** Its first four normalized digits are `0`, `(1 - q) / 4`,
`(-1 + q - q²) / 8` and `(1 - 2q + 3q² - 4q³) / 32`. -/
theorem factorialDigit_twoModFourProjector (n : Fin 4) : (twoModFourProjector R).factorialDigit n =
    ![0, C ⅟2 ^ 2 * (1 - X), C ⅟2 ^ 3 * (-1 + X - X ^ 2),
      C ⅟2 ^ 5 * (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3)] n := by
  refine factorialDigit_eq_of_proj_eq_mk_sum (fun n ↦ ?_) ?_ n
  · fin_cases n
    exacts [degree_zero_le, degree_C_pow_mul_le 2 (by compute_degree),
      degree_C_pow_mul_le 3 (by compute_degree), degree_C_pow_mul_le 5 (by compute_degree)]
  have hsum : ∑ n : Fin 4, (![0, C ⅟2 ^ 2 * (1 - X), C ⅟2 ^ 3 * (-1 + X - X ^ 2),
      C ⅟2 ^ 5 * (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3)] n : R[X]) * factorialPoly R n =
      C ⅟2 ^ 5 * (5 - 11 * X + 8 * X ^ 2 - 9 * X ^ 3 + 10 * X ^ 4 - X ^ 5 + X ^ 7 - 7 * X ^ 8 +
        4 * X ^ 9) := by
    simp [Fin.sum_univ_succ, factorialPoly_succ, sq_eq, cube_eq]
    ring
  rw [hsum, twoModFourProjector_eq_valuationOrdersEquiv_symm_single]
  refine CycloCompletion.proj_valuationOrdersEquiv_symm_single (isUnit_of_invertible (2 : R))
    (f := cyclotomic 2 R ^ 2) (g := cyclotomic 1 R ^ 4 * cyclotomic 3 R * cyclotomic 4 R)
    (cyclotomic_pow_mem_cycloIndex (mem_valuationOrders_two_one.2 rfl) 2)
    (mul_mem (mul_mem
      (cyclotomic_pow_mem_cycloIndex (by simp [mem_valuationOrders_two_one]) 4)
      (cyclotomic_mem_cycloIndex (by simp [mem_valuationOrders_two_one])))
      (cyclotomic_mem_cycloIndex (by simp [mem_valuationOrders_two_one])))
    (dvd_of_eq (by rw [coe_factorialIndex_four]; ring))
    ⟨C ⅟2 ^ 5 * (-27 + 43 * X - 51 * X ^ 2 + 50 * X ^ 3 - 39 * X ^ 4 + 27 * X ^ 5 - 15 * X ^ 6 +
      4 * X ^ 7), ?_⟩ ⟨C ⅟2 ^ 5 * (5 + 4 * X), ?_⟩
  · rw [cyclotomic_two]
    linear_combination -one_eq (R := R)
  · rw [cyclotomic_one, cyclotomic_three, cyclotomic_four]
    ring

/-! ### Integrality -/

/-- The projectors onto the odd orders and onto the orders congruent to `2` modulo `4` over `ℚ` are
the images of idempotents of the completion over `ℤ[1/2]`, which are neither `0` nor `1`. -/
example :
    let g : Localization.Away (2 : ℤ) →+* ℚ :=
      IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℚ) (by simp)
    (∃ x, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 ∧ map g {n | 0 < n} x = oddProjector ℚ) ∧
      ∃ x, IsIdempotentElem x ∧ x ≠ 0 ∧ x ≠ 1 ∧ map g {n | 0 < n} x = twoModFourProjector ℚ := by
  intro g
  have : Nontrivial (Localization.Away (2 : ℤ)) := g.domain_nontrivial
  have h2 := isUnit_natCast_localizationAway_self 2
  let : Invertible (2 : Localization.Away (2 : ℤ)) := IsUnit.invertible (by simpa using h2)
  have he := orthogonalIdempotents_valuationOrdersEquiv_symm_single h2
  refine ⟨⟨oddProjector _, ?_, ?_, ?_, map_oddProjector g⟩,
    ⟨twoModFourProjector _, ?_, ?_, ?_, map_twoModFourProjector g⟩⟩
  all_goals simp only [oddProjector_eq_valuationOrdersEquiv_symm_single,
    twoModFourProjector_eq_valuationOrdersEquiv_symm_single]
  · exact he.idem 0
  · exact valuationOrdersEquiv_symm_single_ne_zero h2 0
  · exact valuationOrdersEquiv_symm_single_ne_one h2 one_lt_two 0
  · exact he.idem 1
  · exact valuationOrdersEquiv_symm_single_ne_zero h2 1
  · exact valuationOrdersEquiv_symm_single_ne_one h2 one_lt_two 1

/-- Neither projector over `ℚ` comes from the completion over `ℤ`, which is a domain. -/
example : oddProjector ℚ ∉ Set.range (map (Int.castRingHom ℚ) {n | 0 < n}) ∧
    twoModFourProjector ℚ ∉ Set.range (map (Int.castRingHom ℚ) {n | 0 < n}) := by
  rw [oddProjector_eq_valuationOrdersEquiv_symm_single,
    twoModFourProjector_eq_valuationOrdersEquiv_symm_single]
  exact ⟨valuationOrdersEquiv_symm_single_notMem_range_map Int.cast_injective _ one_lt_two 0,
    valuationOrdersEquiv_symm_single_notMem_range_map Int.cast_injective _ one_lt_two 1⟩

/-! ### The square substitution on polynomials -/

/-- Squaring sends `q` to `q²`, `1 - q` to `1 - q²` and `q² - q` to `q⁴ - q²`. -/
example (A : Type*) [CommRing A] :
    let sq := expand A 2 (S := {n | 0 < n}) (T := {n | 0 < n})
      fun _ _ hm ↦ Nat.div_gcd_pos_of_pos_left 2 hm
    sq (fromPoly A _ X) = fromPoly A _ (X ^ 2) ∧
      sq (fromPoly A _ (1 - X)) = fromPoly A _ (1 - X ^ 2) ∧
      sq (fromPoly A _ (X ^ 2 - X)) = fromPoly A _ (X ^ 4 - X ^ 2) := by
  simp [← pow_mul]

end TauCeti.Examples
