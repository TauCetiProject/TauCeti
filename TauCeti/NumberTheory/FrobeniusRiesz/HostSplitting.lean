/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.FrobeniusRiesz.AdmissiblePair
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DyadicSplitting

/-!
# Splitting above the second auxiliary prime

For an admissible pair `(q, d)`, the Legendre character of `q` takes the value `-1` at `d`.
At a sufficiently high dyadic layer, the real cyclotomic subfield then forces every prime
above `d` in the maximal real host field to split in the CM host, even when `d` ramifies
in the host over `ℚ`.
-/

public section

open NumberField Ideal IsCyclotomicExtension.Rat

namespace TauCeti.IsAdmissibleAuxiliaryPair

/-- If the host contains the real cyclotomic field at level `2^(n+2)` and the field cut out by
the Legendre character modulo `q`, then the primes above `d` split over the maximal real subfield
as soon as `n + 1 ≥ a`. -/
theorem ncard_primesOver_under_eq_two_of_admissible_auxiliary_pair {B : ℝ} {a q d : ℕ}
    (h : IsAdmissibleAuxiliaryPair B a q d) {N n : ℕ} [NeZero N]
    {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {N} ℚ L]
    (hn : a ≤ n + 1) (h₂ : 2 ^ (n + 2) ∣ N) (hq : q ∣ N)
    (E : IntermediateField ℚ L)
    (hE : TauCeti.IsCyclotomicExtension.Rat.realCyclotomicSubfield h₂ ≤ E)
    (hχ : let := IsCyclotomicExtension.isAbelianGalois {N} ℚ L
      let : NeZero q := ⟨h.q_prime.ne_zero⟩
      (jacobiChar ℂ q).changeLevel hq ∈ intermediateFieldEquivSubgroupChar N L ℂ E)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (span {(d : ℤ)})] :
    (((Q.under (𝓞 E)).under (𝓞 (maximalRealSubfield E))).primesOver (𝓞 E)).ncard = 2 := by
  have : Fact d.Prime := ⟨h.d_prime⟩
  have : NeZero q := ⟨h.q_prime.ne_zero⟩
  have hqodd : Odd q := by
    rw [Nat.odd_iff]
    have := h.q_mod_four
    omega
  have hneg : jacobiSym (-1) q = -1 := by
    rw [jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_mod_four, h.q_mod_four]
    decide
  have hmod : (d : ℤ) ≡ -1 [ZMOD (q : ℤ)] := by
    rw [← Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
    exact_mod_cast h.q_dvd
  refine TauCeti.IsCyclotomicExtension.Rat.ncard_primesOver_under_eq_two_of_dyadic_of_odd_character
    h₂ hq h.d_ne_two E hE (jacobiChar ℂ q) hχ ?_ ?_ ?_ Q
  · simpa only [Int.cast_neg, Int.cast_one, hneg] using jacobiChar_intCast (R := ℂ) (b := q) (-1)
  · rw [jacobiChar_natCast, jacobiSym.mod_left' hmod, hneg, Int.cast_neg, Int.cast_one]
  · constructor
    · intro he
      have hd8 := (ZMod.natCast_eq_natCast_iff d 1 _).mp (he.trans (Nat.cast_one).symm)
      have h8 : 8 ∣ 2 ^ (n + 2) := by
        have := h.three_le_d_multiplicity.trans h.d_multiplicity_le
        exact pow_dvd_pow 2 (by omega : 3 ≤ n + 2)
      have hh : d % 8 = 1 % 8 := hd8.of_dvd h8
      rw [h.d_mod_eight] at hh
      norm_num at hh
    · intro he
      have hdvd : 2 ^ (n + 2) ∣ d + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, he, neg_add_cancel]
      have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide) (Nat.succ_ne_zero d)).mp hdvd
      exact (Nat.not_succ_le_self (n + 1)) (hle.trans (h.d_multiplicity_le.trans hn))

end TauCeti.IsAdmissibleAuxiliaryPair
