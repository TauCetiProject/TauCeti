/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Redei.Cyclotomic
public import TauCeti.NumberTheory.Redei.MinimalRamification
public import TauCeti.NumberTheory.Redei.Symbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.Two
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.HilbertSymbol.RationalConic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.Redei.ConicField.GaloisGroup

/-!
# The Rédei symbol `[a, a, c]` is a rational quartic symbol

Let `(a, a, c)` be an admissible triple (`TauCeti.IsRedeiAdmissible`). Then `a > 0`, its odd prime
factors are `1` modulo `4`, `c` is a square modulo each of them, and `c ≡ 1 mod 8` when `a` is even.
For such `a` and `c` the rational quartic symbol `(c / a)₄ ∈ 𝔽₂` counts, modulo `2`, the odd primes
`p ∣ a` modulo which `c` is not a fourth power, plus one when `a` is even and `c ≢ 1 mod 16`. This
file proves that it is the Rédei symbol `[a, a, c]`: it is the Rédei value at `c` of every field `F`
minimally ramified for `(a, a)`.

Such an `F` is cyclic of degree four over `ℚ`, contains `√a`, and is ramified only at primes
dividing `a`, so by the Kronecker–Weber theorem it lies in a cyclotomic field whose level `N` has
the same prime factors as `a`. The Rédei value at `c` is then the Artin image of `c mod N`
(`TauCeti.redeiValue_eq_zero_iff_cyclotomicArtin_eq_one`). Now `c` is a square modulo `N`, and by
Dirichlet's theorem `c ≡ ℓ² mod N` for a prime `ℓ`. So this image is the square of the Frobenius at
`ℓ`, which is trivial exactly when `(a / ℓ) = 1`, and quadratic reciprocity turns `(a / ℓ)` into the
quartic symbol of `c ≡ ℓ²`.

## Main definitions

* `TauCeti.quarticSymbol c a`: the rational quartic symbol `(c / a)₄`, read additively in `ZMod 2`.

## Main results

* `TauCeti.quarticSymbol_mul_right`: `(c / ab)₄ = (c / a)₄ + (c / b)₄` for coprime `a` and `b`.
* `TauCeti.quarticSymbol_prime_eq_zero_iff`, `TauCeti.quarticSymbol_two_eq_zero_iff`: the values at
  an odd prime and at `2`.
* `TauCeti.quarticSymbol_prime_eq_zero_iff_exists_pow_four_eq`: for a prime `p ≡ 1 mod 4` not
  dividing `c`, `(c / p)₄` is `0` exactly when `c` is a fourth power modulo `p`.
* `TauCeti.coe_neg_one_uzpow_quarticSymbol`: for squarefree `a > 0` with odd prime factors `1`
  modulo `4`, if `c ≡ ℓ²` modulo `a`, and modulo `16` when `a` is even, for an odd prime `ℓ ∤ a`,
  then the sign of `(c / a)₄` is the Legendre symbol `(a / ℓ)`.
* `TauCeti.redeiValue_self`: for `(a, a, c)` admissible and `F` minimally ramified for `(a, a)`, the
  Rédei value of `F` at `c` is `(c / a)₄`.

## References

* P. Stevenhagen, *Rédei reciprocity, governing fields, and negative Pell*, Math. Proc.
  Cambridge Philos. Soc. 172 (2022), Definition 7.1 and (38)–(39);
  [arXiv:1806.06250](https://arxiv.org/abs/1806.06250).
-/

public section

open NumberField TauCeti.ClassFieldTheory

namespace TauCeti

/-- The *rational quartic symbol* `(c / a)₄` read additively in `𝔽₂`: the number, modulo `2`, of odd
primes `p ∣ a` at which `c ^ ((p - 1) / 4) ≠ 1` modulo `p`, plus `1` when `a` is even and
`c ≢ 1 mod 16`. It is meaningful when `c` is a nonzero square modulo every odd prime `p ∣ a`, these
primes are `1` modulo `4`, and `c ≡ 1 mod 8` if `a` is even: then the local term at `p` is `0`
exactly when `c` is a fourth power modulo `p`
(`TauCeti.quarticSymbol_prime_eq_zero_iff_exists_pow_four_eq`). For other `a` and `c` it is a junk
value. -/
def quarticSymbol (c a : ℤ) : ZMod 2 :=
  (∑ p ∈ a.natAbs.primeFactors with p ≠ 2,
      if (c : ZMod p) ^ ((p - 1) / 4) = 1 then 0 else 1) +
    if 2 ∣ a ∧ c % 16 ≠ 1 then 1 else 0

/-- The defining unfolding of `TauCeti.quarticSymbol`. -/
theorem quarticSymbol_def (c a : ℤ) :
    quarticSymbol c a = (∑ p ∈ a.natAbs.primeFactors with p ≠ 2,
      if (c : ZMod p) ^ ((p - 1) / 4) = 1 then 0 else 1) +
        if 2 ∣ a ∧ c % 16 ≠ 1 then 1 else 0 :=
  (rfl)

/-! ### Values of the quartic symbol -/

/-- The quartic symbol `(c / 1)₄` is `0`. -/
@[simp] theorem quarticSymbol_one_right (c : ℤ) : quarticSymbol c 1 = 0 := by
  simp [quarticSymbol_def]

/-- **The quartic symbol is additive in the lower entry**: `(c / ab)₄ = (c / a)₄ + (c / b)₄` for
coprime `a` and `b`. -/
theorem quarticSymbol_mul_right (c : ℤ) {a b : ℤ} (hab : IsCoprime a b) :
    quarticSymbol c (a * b) = quarticSymbol c a + quarticSymbol c b := by
  have hcop : a.natAbs.Coprime b.natAbs := Int.isCoprime_iff_nat_coprime.mp hab
  have h2 : ¬(2 ∣ a ∧ 2 ∣ b) := fun h ↦ Int.prime_two.not_isUnit (hab.isUnit_of_dvd' h.1 h.2)
  have h2' : 2 ∣ a * b ↔ 2 ∣ a ∨ 2 ∣ b := Int.prime_two.dvd_mul
  rw [quarticSymbol_def, quarticSymbol_def, quarticSymbol_def, Int.natAbs_mul,
    hcop.primeFactors_mul, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors),
    add_add_add_comm]
  congr 1
  simp only [h2']
  by_cases ha : 2 ∣ a
  · simp only [ha, not_and.mp h2 ha, true_or, true_and, false_and, ite_false, add_zero]
  · simp only [ha, false_or, false_and, ite_false, zero_add]

/-- The quartic symbol at an odd prime `p` is `0` exactly when `c ^ ((p - 1) / 4) = 1` modulo
`p`. -/
theorem quarticSymbol_prime_eq_zero_iff (c : ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    quarticSymbol c p = 0 ↔ (c : ZMod p) ^ ((p - 1) / 4) = 1 := by
  have h2 : ¬(2 : ℤ) ∣ p := by
    exact_mod_cast (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).not.mpr hp2.symm
  simp [quarticSymbol_def, hp.primeFactors, Finset.filter_singleton, hp2, h2]

/-- For a prime `p ≡ 1 mod 4` that does not divide `c`, the quartic symbol `(c / p)₄` is `0` exactly
when `c` is a fourth power modulo `p`. -/
theorem quarticSymbol_prime_eq_zero_iff_exists_pow_four_eq {c : ℤ} {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) (hc : (c : ZMod p) ≠ 0) :
    quarticSymbol c p = 0 ↔ ∃ x : ZMod p, x ^ 4 = c := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 : 4 ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_zmod]; omega
  rw [quarticSymbol_prime_eq_zero_iff c hp (by omega),
    FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one h4 hc, Nat.card_zmod]

/-- The quartic symbol at `2` is `0` exactly when `c ≡ 1 mod 16`. -/
@[simp] theorem quarticSymbol_two_eq_zero_iff {c : ℤ} : quarticSymbol c 2 = 0 ↔ c % 16 = 1 := by
  simp [quarticSymbol_def, Nat.prime_two.primeFactors, Finset.filter_singleton]

/-! ### The quartic symbol of a square -/

/-- The local term of the quartic symbol at an odd prime: if `c ≡ ℓ² mod p`, it is the exponent of
the sign `(p / ℓ)`. -/
private theorem legendreSym_natCast_eq_uzpow {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (hp : p % 4 = 1) (hℓ : ℓ ≠ 2) (hpℓ : p ≠ ℓ) {c : ℤ} (hc : (p : ℤ) ∣ ℓ ^ 2 - c) :
    legendreSym ℓ p = (((-1 : ℤˣ) ^
      (if (c : ZMod p) ^ ((p - 1) / 4) = 1 then 0 else 1 : ZMod 2) : ℤˣ) : ℤ) := by
  have hc' : (c : ZMod p) = (ℓ : ZMod p) ^ 2 := by
    rw [eq_comm, ← sub_eq_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hc
  have hℓ0 : ((ℓ : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hpℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)
  have hpow : (c : ZMod p) ^ ((p - 1) / 4) = (legendreSym p ℓ : ZMod p) := by
    rw [legendreSym.eq_pow, hc', ← pow_mul, Int.cast_natCast]
    congr 1
    omega
  have : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [legendreSym.quadratic_reciprocity_one_mod_four hp hℓ]
  simp only [hpow]
  rcases legendreSym.eq_one_or_neg_one p hℓ0 with h | h <;> simp [h, ZMod.neg_one_ne_one]

/-- The local term of the quartic symbol at `2`: if `c ≡ ℓ² mod 16`, it is the exponent of the
sign `(2 / ℓ)`. -/
private theorem legendreSym_two_eq_uzpow {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {c : ℤ}
    (hc : 16 ∣ (ℓ : ℤ) ^ 2 - c) :
    legendreSym ℓ 2 = (((-1 : ℤˣ) ^ (if c % 16 ≠ 1 then 1 else 0 : ZMod 2) : ℤˣ) : ℤ) := by
  have hodd := (Fact.out : ℓ.Prime).eq_two_or_odd.resolve_left hℓ
  have key : c % 16 = 1 ↔ (ℓ % 8 = 1 ∨ ℓ % 8 = 7) := by
    obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 8 ∧ ℓ = 8 * q + r := ⟨ℓ / 8, ℓ % 8, by omega, by omega⟩
    obtain ⟨k, hk⟩ := hc
    obtain rfl : c = 16 * (4 * q ^ 2 + q * r - k) + r ^ 2 := by
      rw [hq] at hk
      push_cast at hk
      linear_combination -hk
    interval_cases r <;> omega
  rw [legendreSym.at_two hℓ, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega)]
  by_cases h : c % 16 = 1
  · simp [h, key.mp h]
  · simp [h, key.not.mp h]

/-- **The quartic symbol of a square.** Let `a > 0` be squarefree with all odd prime factors `1`
modulo `4`, and let `ℓ ∤ a` be an odd prime with `c ≡ ℓ²` modulo `a`, and modulo `16` if `a` is
even. Then the sign of the quartic symbol `(c / a)₄` is the Legendre symbol `(a / ℓ)`. -/
theorem coe_neg_one_uzpow_quarticSymbol {a c : ℤ} (ha : Squarefree a) (ha0 : 0 < a)
    (h1 : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ a → p % 4 = 1) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ℓ ≠ 2) (hℓa : ¬(ℓ : ℤ) ∣ a) (hc : a ∣ ℓ ^ 2 - c) (hc2 : 2 ∣ a → 16 ∣ (ℓ : ℤ) ^ 2 - c) :
    (((-1 : ℤˣ) ^ quarticSymbol c a : ℤˣ) : ℤ) = legendreSym ℓ a := by
  classical
  lift a to ℕ using ha0.le
  have hsf := Int.squarefree_natCast.mp ha
  have hprod : legendreSym ℓ a = ∏ p ∈ a.primeFactors, legendreSym ℓ p := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
    exact map_prod (legendreSym.hom ℓ) _ _
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not _ (· ≠ 2), quarticSymbol, uzpow_add,
    Units.val_mul, ← Finset.prod_uzpow_eq_uzpow_sum, Units.coe_prod, Int.natAbs_natCast]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hpa, hp2⟩ := Finset.mem_filter.mp hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hpa⟩
    have hpa' : (p : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpa)
    exact (legendreSym_natCast_eq_uzpow (h1 p Fact.out hp2 hpa') hℓ
      (by rintro rfl; exact hℓa hpa') (hpa'.trans hc)).symm
  · by_cases h2 : 2 ∣ a
    · have h2' : (2 : ℤ) ∣ a := by exact_mod_cast h2
      have hf : a.primeFactors.filter (¬ · ≠ 2) = {2} := by
        simp [Finset.filter_eq', Nat.prime_two, h2, hsf.ne_zero]
      rw [hf, Finset.prod_singleton]
      simpa [h2'] using (legendreSym_two_eq_uzpow hℓ (hc2 h2')).symm
    · have h2' : ¬(2 : ℤ) ∣ a := by exact_mod_cast h2
      have hf : a.primeFactors.filter (¬ · ≠ 2) = ∅ := by
        simp [Finset.filter_eq', h2]
      rw [hf]
      simp [h2']

/-! ### The level of a cyclotomic field containing `F` -/

/-- An abelian number field whose ramified primes divide `a ≠ 0` embeds in a cyclotomic field whose
level is divisible by `a ^ 4` and has the same prime factors as `a`. -/
private theorem exists_algHom_cyclotomicField {a : ℤ} (ha0 : a ≠ 0) (F : Type*) [Field F]
    [NumberField F] [IsAbelianGalois ℚ F] (hF : ∀ p ∈ ramifiedPrimes F, (p : ℤ) ∣ a) :
    ∃ M : ℕ, M ≠ 0 ∧ a ^ 4 ∣ M ∧ (∀ p : ℕ, p.Prime → p ∣ M → (p : ℤ) ∣ a) ∧
      Nonempty (F →ₐ[ℚ] CyclotomicField M ℚ) := by
  -- The Kronecker–Weber theorem is stated in `Type`, so replace `F` by a copy in `ℚ^alg`.
  let E := (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange
  let e : F ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField _
  have : FiniteDimensional ℚ E := .equiv e.toLinearEquiv
  have : NumberField E := { }
  have : IsAbelianGalois ℚ E := .of_algHom e.symm.toAlgHom
  rw [e.ramifiedPrimes_eq] at hF
  have hn := NeZero.ne (Ideal.absNorm (abelianConductor ℚ E).finitePart)
  have hM := mul_ne_zero hn (pow_ne_zero 4 (Int.natAbs_ne_zero.mpr ha0))
  have : NeZero _ := ⟨hM⟩
  refine ⟨_, hM, ?_, fun p hp hpM ↦ ?_,
    ((nonempty_algHom_cyclotomicField_iff E _).mpr (dvd_mul_right _ _)).map (·.comp e.toAlgHom)⟩
  · rw [Int.dvd_natCast, Int.natAbs_pow]
    exact dvd_mul_left _ _
  · rcases hp.dvd_mul.mp hpM with h | h
    · exact hF p ((prime_dvd_absNorm_abelianConductor_finitePart_iff E hp).mp h)
    · exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h)

/-! ### Congruence conditions for admissible triples `(a, a, c)` -/

/-- The square of a prime does not divide a squarefree integer. -/
private theorem not_sq_dvd_of_squarefree {m : ℤ} (hm : Squarefree m) {p : ℕ} (hp : p.Prime) :
    ¬(p : ℤ) ^ 2 ∣ m := fun h ↦
  (Nat.prime_iff_prime_int.mp hp).not_isUnit (hm _ (by rwa [← sq]))

/-- An even squarefree integer is `2` modulo `4`. -/
private theorem emod_four_eq_two {m : ℤ} (hm : Squarefree m) (h2 : 2 ∣ m) : m % 4 = 2 := by
  have := TauCeti.Int.not_four_dvd_of_squarefree hm
  omega

namespace IsRedeiAdmissible

variable {a c : ℤ}

/-- For an admissible triple `(a, a, c)` the fundamental discriminants of `a`, `c` are coprime. -/
private theorem isCoprime (h : IsRedeiAdmissible a a c) :
    IsCoprime (Multiquadratic.fundamentalDiscriminant a)
      (Multiquadratic.fundamentalDiscriminant c) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd_self, Int.gcd_eq_natAbs, Int.natAbs_abs] using h.gcd_fundamentalDiscriminant_eq_one

/-- For an admissible triple `(a, a, c)`, the integer `a` is positive. -/
private theorem pos (h : IsRedeiAdmissible a a c) : 0 < a := by
  exact_mod_cast (pos_or_pos_of_conicSymbol_eq_one h.conicSymbol_eq_one₁₂).elim id id

/-- For an admissible triple `(a, a, c)`, the integer `c` is the square of a unit modulo every
`N ≠ 0` whose prime factors divide `a`. -/
private theorem exists_unit_sq_eq (h : IsRedeiAdmissible a a c) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ a) :
    ∃ t : (ZMod N)ˣ, (c : ZMod N) = (t : ZMod N) ^ 2 := by
  have hpc {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :=
    Multiquadratic.not_dvd_of_isCoprime_fundamentalDiscriminant h.isCoprime.symm
      (Nat.prime_iff_prime_int.mp hp).not_isUnit (hN p hp hpN)
  have hcu : IsUnit (c : ZMod N) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact Nat.coprime_of_dvd fun p hp hpN hpc' ↦ hpc hp hpN (Int.natCast_dvd.mpr hpc')
  obtain ⟨t, ht⟩ : IsSquare (c : ZMod N) := by
    refine ZMod.isSquare_intCast_of_forall_prime hN0 (fun p hp hp2 hpN ↦ ?_) fun h2 ↦ ?_
    · have : Fact p.Prime := ⟨hp⟩
      have hc0 : (c : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).not.mpr (hpc hp hpN)
      exact ⟨hc0, (legendreSym.eq_one_iff p hc0).mp (legendreSym_eq_one_of_conicSymbol_eq_one hp2
        (hN p hp hpN) (not_sq_dvd_of_squarefree h.squarefree₁ hp) (hpc hp hpN)
        h.conicSymbol_eq_one₁₃)⟩
    · have h2a := hN 2 Nat.prime_two h2
      exact emod_eight_eq_one_of_conicSymbol_eq_one (emod_four_eq_two h.squarefree₁ h2a)
        (Multiquadratic.emod_four_eq_one_of_isCoprime_fundamentalDiscriminant h.isCoprime.symm h2a)
        h.conicSymbol_eq_one₁₃
  obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left (ht ▸ hcu)
  exact ⟨u, by rw [ht, sq]⟩

end IsRedeiAdmissible

/-! ### Frobenius elements of a conic field in a cyclotomic field -/

section Frobenius

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] {E : IntermediateField ℚ L} {a : ℤ} {x y z : ℚ}

/-- Let `E` be a conic field of `(a, a)` in a cyclotomic field. The Frobenius at an odd prime
`p ∤ a` has square one exactly when `a` is a square modulo `p`. -/
private theorem cyclotomicArtin_sq_eq_one_iff (h : IsConicFieldOf (a : ℚ) a x y z E)
    (ha : ¬IsSquare (a : ℚ)) {p : ℕ} [Fact p.Prime] (hp : p.Coprime N) (hp2 : p ≠ 2)
    (hpa : ¬(p : ℤ) ∣ a) :
    E.cyclotomicArtin N (ZMod.unitOfCoprime p hp) ^ 2 = 1 ↔ legendreSym p a = 1 := by
  obtain ⟨-, -, s, -, -, hs, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨⟨P, hP, hPp⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 E)
  rw [h.sq_eq_one_iff_apply_eq_self ha ha ⟨_, rfl⟩ hs]
  exact NumberField.isArithFrobAt_apply_sqrt_eq_self_iff hp2 hpa (by simpa using hs) P
    (E.isArithFrobAt_cyclotomicArtin hp P)

/-- Let `E` be a conic field of `(a, a)` in a cyclotomic field of odd level, with `a ≡ 1 mod 4`. The
Frobenius at `2` has square one exactly when `a ≡ 1 mod 8`. -/
private theorem cyclotomicArtin_two_sq_eq_one_iff (h : IsConicFieldOf (a : ℚ) a x y z E)
    (ha : ¬IsSquare (a : ℚ)) (h2 : Nat.Coprime 2 N) (ha4 : a % 4 = 1) :
    E.cyclotomicArtin N (ZMod.unitOfCoprime 2 h2) ^ 2 = 1 ↔ a % 8 = 1 := by
  obtain ⟨-, -, s, -, -, hs, -⟩ := isConicFieldOf_iff.mp h
  obtain ⟨⟨P, hP, hPp⟩⟩ := (Ideal.span {((2 : ℕ) : ℤ)}).nonempty_primesOver (S := 𝓞 E)
  rw [h.sq_eq_one_iff_apply_eq_self ha ha ⟨_, rfl⟩ hs]
  have : P.LiesOver (Ideal.span {(2 : ℤ)}) := by rwa [Nat.cast_ofNat] at hPp
  exact isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight (by simpa using hs) ha4 P
    (E.isArithFrobAt_cyclotomicArtin h2 P)

/-- The case of `TauCeti.redeiValue_self` for a conic field inside a cyclotomic field whose level is
divisible by `a ^ 4` and has the same prime factors as `a`. -/
private theorem redeiValue_eq_quarticSymbol {c : ℤ} (h : IsRedeiAdmissible a a c)
    (hE : IsConicFieldOf (a : ℚ) a x y z E) (haN : a ^ 4 ∣ N)
    (hN : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ a) : redeiValue E c = quarticSymbol c a := by
  have ha : ¬IsSquare (a : ℚ) := h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  have := hE.isCyclic_algEquiv_of_isSquare_mul ha ha ⟨_, rfl⟩
  have h1 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) : p % 4 = 1 :=
    have : Fact p.Prime := ⟨hp⟩
    mod_four_eq_one_of_odd_padicValRat_of_conicSymbol_self_eq_one h.conicSymbol_eq_one₁₂ hp hp2
      ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree h.squarefree₁).mpr hpa)
  -- `c` is the square of a unit modulo `N`, hence of an odd prime `ℓ ∤ a`.
  obtain ⟨t, ht⟩ := h.exists_unit_sq_eq (NeZero.ne N) hN
  obtain ⟨ℓ, hℓgt, hℓp, hℓt⟩ := Nat.forall_exists_prime_gt_and_eq_mod t.isUnit
    (2 * a.natAbs)
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have ha0 := h.pos
  have hℓ2 : ℓ ≠ 2 := by omega
  have hℓa : ¬(ℓ : ℤ) ∣ a := fun hd ↦ by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp hd)
    omega
  have hℓN : ℓ.Coprime N := (ZMod.isUnit_iff_coprime ℓ N).mp (hℓt ▸ t.isUnit)
  have hdvd : a ^ 4 ∣ (ℓ : ℤ) ^ 2 - c := haN.trans <| by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hℓt, ht, sub_self]
  -- The Artin image of `c` is the square of the Frobenius at `ℓ`.
  have key : redeiValue E c = 0 ↔ quarticSymbol c a = 0 := by
    rw [redeiValue_eq_zero_iff_cyclotomicArtin_eq_one E h.squarefree₃
      (ZMod.unitOfCoprime ℓ hℓN ^ 2) (by simp [ht, hℓt]), map_pow,
      cyclotomicArtin_sq_eq_one_iff hE ha hℓN hℓ2 hℓa,
      ← coe_neg_one_uzpow_quarticSymbol h.squarefree₁ ha0 h1 hℓ2 hℓa
        ((dvd_pow_self a four_ne_zero).trans hdvd)
        fun h2 ↦ (pow_dvd_pow_of_dvd h2 4).trans hdvd,
      Units.val_eq_one, neg_one_uzpow_eq_one_iff]
    -- At the primes `p ∣ c`, the Frobenius fixes `√a`.
    intro p hpN hp hpc
    have : Fact p.Prime := ⟨hp⟩
    have hpa := Multiquadratic.not_dvd_of_isCoprime_fundamentalDiscriminant h.isCoprime
      (Nat.prime_iff_prime_int.mp hp).not_isUnit hpc
    have hca := (conicSymbol_comm _ _).trans h.conicSymbol_eq_one₁₃
    rcases eq_or_ne p 2 with rfl | hp2
    · have h4 :=
        Multiquadratic.emod_four_eq_one_of_isCoprime_fundamentalDiscriminant h.isCoprime hpc
      exact (cyclotomicArtin_two_sq_eq_one_iff hE ha hpN h4).mpr
        (emod_eight_eq_one_of_conicSymbol_eq_one (emod_four_eq_two h.squarefree₃ hpc) h4 hca)
    · exact (cyclotomicArtin_sq_eq_one_iff hE ha hpN hp2 hpa).mpr
        (legendreSym_eq_one_of_conicSymbol_eq_one hp2 hpc
          (not_sq_dvd_of_squarefree h.squarefree₃ hp) hpa hca)
  exact ZMod.eq_iff_eq_zero_iff.mpr key

end Frobenius

/-! ### The main theorem -/

/-- **The Rédei symbol `[a, a, c]` is the rational quartic symbol `(c / a)₄`.** For an admissible
triple `(a, a, c)` and every field `F` minimally ramified for `(a, a)`, the Rédei value of `F` at
`c` is `TauCeti.quarticSymbol c a`. In particular it does not depend on the choice of `F`. -/
theorem redeiValue_self {a c : ℤ} (h : IsRedeiAdmissible a a c) (F : Type*) [Field F]
    [NumberField F] (hF : IsMinRamified a a F) : redeiValue F c = quarticSymbol c a := by
  obtain ⟨x, y, z, hF'⟩ := isMinRamified_iff.mp hF
  have hconic := hF'.isConicFieldOf
  have ha : ¬IsSquare (a : ℚ) := h.squarefree₁.isSquare_intCast_rat_iff_eq_one.not.mpr h.ne_one₁
  have := hconic.isGalois
  have := hconic.isCyclic_algEquiv_of_isSquare_mul ha ha ⟨_, rfl⟩
  have : IsAbelianGalois ℚ F := { }
  obtain ⟨M, hM, haM, hMa, ⟨φ⟩⟩ := exists_algHom_cyclotomicField h.pos.ne' F
    fun _ hp ↦ hF.dvd_of_mem_ramifiedPrimes hp
  have : NeZero M := ⟨hM⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let e : F ≃ₐ[ℚ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  rw [redeiValue_congr e]
  exact redeiValue_eq_quarticSymbol h (hconic.of_algEquiv e) haM hMa

/-! ### Examples -/

section Examples

/-- `2 ^ 4 = -1` modulo `17`, so `2` is not a fourth power modulo `17`. -/
example : quarticSymbol 2 17 = 1 := by
  have h : ¬((2 : ℤ) : ZMod 17) ^ ((17 - 1) / 4) = 1 := by decide
  exact ZMod.ne_zero_iff_eq_one.mp
    ((quarticSymbol_prime_eq_zero_iff 2 (p := 17) (by norm_num) (by decide)).not.mpr h)

/-- `2 ^ 18 = 1` modulo `73`, so `2` is a fourth power modulo `73`. -/
example : quarticSymbol 2 73 = 0 := by
  have h : ((2 : ℤ) : ZMod 73) ^ ((73 - 1) / 4) = 1 := by decide
  exact (quarticSymbol_prime_eq_zero_iff 2 (p := 73) (by norm_num) (by decide)).mpr h

/-- The symbol at `a = 2` tests whether `c ≡ 1 mod 16`. -/
example : quarticSymbol 17 2 = 0 ∧ quarticSymbol 41 2 = 1 := by
  simp [← ZMod.ne_zero_iff_eq_one]

/-- The triple `(2, 2, c)` is admissible for a prime `c ≡ 1 mod 4` for which the conic
`2 x² + c y² = 1` has a rational point: `2 x² + 2 y² = 1` has the point `(1/2, 1/2)`. -/
private theorem isRedeiAdmissible_two_two {c : ℤ} (hc : Prime c) (hc4 : c % 4 = 1)
    (h : ∃ x y : ℚ, 2 * x ^ 2 + c * y ^ 2 = 1) : IsRedeiAdmissible 2 2 c where
  squarefree₁ := Int.prime_two.squarefree
  squarefree₂ := Int.prime_two.squarefree
  squarefree₃ := hc.squarefree
  ne_one₁ := by decide
  ne_one₂ := by decide
  ne_one₃ := hc.ne_one
  conicSymbol_eq_one₁₂ := (conicSymbol_eq_one_iff _ _).mpr ⟨1 / 2, 1 / 2, by norm_num⟩
  conicSymbol_eq_one₁₃ := (conicSymbol_eq_one_iff _ _).mpr (by exact_mod_cast h)
  conicSymbol_eq_one₂₃ := (conicSymbol_eq_one_iff _ _).mpr (by exact_mod_cast h)
  gcd_fundamentalDiscriminant_eq_one := by
    rw [Multiquadratic.fundamentalDiscriminant_of_mod_four_ne_one (by decide),
      Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hc4, ← Int.isCoprime_iff_gcd_eq_one]
    have h2 : IsCoprime (2 : ℤ) c := ⟨-2 * (c / 4), 1, by omega⟩
    simpa using h2.pow_left (m := 3)

/-- For the real cyclic quartic field `F = ℚ(√2, √(2 + √2))`, the conic field of `(2, 2)` at
`(2, 1, 1)`, the prime `17 ≡ 1 mod 16` has residue degree one in `F` and `41 ≡ 9 mod 16` does
not. -/
example (F : Type) [Field F] [NumberField F] (h : IsConicFieldOf (2 : ℚ) 2 2 1 1 F) :
    splitDefect F 17 = 0 ∧ splitDefect F 41 = 1 := by
  have h' : IsConicFieldOf ((2 : ℤ) : ℚ) ((2 : ℤ) : ℚ) ((2 : ℤ) : ℚ) ((1 : ℤ) : ℚ) ((1 : ℤ) : ℚ)
      F := by simpa using h
  have hF : IsMinRamified 2 2 F := by
    refine ((h'.isMinRamifiedOf_iff Int.prime_two.squarefree Int.prime_two.squarefree (by decide)
      fun p hp _ ⟨_, _, h1⟩ ↦ hp.not_dvd_one (by exact_mod_cast h1)).mpr
        ⟨?_, ?_, ?_⟩).isMinRamified <;> simp
  have h17 : IsRedeiAdmissible 2 2 17 := isRedeiAdmissible_two_two
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)) (by decide) ⟨2 / 5, 1 / 5, by norm_num⟩
  have h41 : IsRedeiAdmissible 2 2 41 := isRedeiAdmissible_two_two
    (Int.prime_iff_natAbs_prime.mpr (by norm_num)) (by decide) ⟨2 / 7, 1 / 7, by norm_num⟩
  have h1 := redeiValue_self h17 F hF
  have h2 := redeiValue_self h41 F hF
  rw [show (17 : ℤ) = ((17 : ℕ) : ℤ) by norm_num, redeiValue_natCast_of_prime (by norm_num)] at h1
  rw [show (41 : ℤ) = ((41 : ℕ) : ℤ) by norm_num, redeiValue_natCast_of_prime (by norm_num)] at h2
  rw [h1, h2]
  simp [← ZMod.ne_zero_iff_eq_one]

end Examples

end TauCeti
