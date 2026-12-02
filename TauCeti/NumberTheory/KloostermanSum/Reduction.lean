/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
import Mathlib.Algebra.CharP.Reduced
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.Algebra.Group.AddChar.Basic

/-!
# Reduction of untwisted Kloosterman sums

Over a finite field of characteristic `p`, an additive character takes values in the
`p`-th roots of unity. In a reduced ring of characteristic `p`, each of these roots maps to
one. The untwisted Kloosterman sum therefore reduces to the number of units, which is minus one.
If its square were four times the cardinality of the field, the same reduction would give
both one and zero. This excludes equality at the Weil endpoint.

## Main results

* `map_kloostermanSum_one_of_charP` computes the image of the sum under reduction.
* `modEq_of_kloostermanSum_one_pow_eq_intCast` gives the residue of each integer-valued power.
* `norm_kloostermanSum_one_ne_two_mul_sqrt_card` excludes the endpoint over any finite field.

## References

* G. van der Geer and M. van der Vlugt, *Kloosterman sums and the p-torsion of certain Jacobians*,
  Math. Ann. 290 (1991), Corollary 3.2, DOI 10.1007/BF01459260.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [Finite F]

/-- In the characteristic of the finite field, reduction sends an untwisted Kloosterman sum
to minus one. -/
theorem map_kloostermanSum_one_of_charP {S T : Type*} [CommSemiring S] [CommRing T]
    [IsReduced T] [CharP T (ringChar F)] (f : S →+* T) (ψ : AddChar F S) (a b : F) :
    f (kloostermanSum 1 ψ a b) = -1 := by
  classical
  let := Fintype.ofFinite F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have hψ (x : F) : f (ψ x) = 1 := by
    apply frobenius_inj T (ringChar F)
    rw [frobenius_def, frobenius_def, one_pow, ← map_pow, ψ.pow_char_eq_one (ringChar F), map_one]
  have hc : (Fintype.card F : T) = 0 :=
    (CharP.cast_eq_zero_iff T (ringChar F) _).2 <|
      (CharP.cast_eq_zero_iff F (ringChar F) _).1 (Nat.cast_card_eq_zero F)
  simp [kloostermanSum_def, hψ, Fintype.card_units, Nat.cast_sub Fintype.card_pos, hc]

/-- If a power of the untwisted Kloosterman sum is an integer, its residue in the
characteristic of the finite field is determined by the parity of the exponent. -/
theorem modEq_of_kloostermanSum_one_pow_eq_intCast {R : Type*} [CommRing R] [CharZero R]
    (ψ : AddChar F R) (a b : F)
    {n : ℕ} {m : ℤ} (h : kloostermanSum 1 ψ a b ^ n = m) :
    m ≡ (-1) ^ n [ZMOD (ringChar F : ℤ)] := by
  classical
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let A := integralClosure ℤ R
  let ψ' : AddChar F A :=
    { toFun x := ⟨ψ x, ψ.isIntegral_apply x⟩
      map_zero_eq_one' := Subtype.ext ψ.map_zero_eq_one
      map_add_eq_mul' x y := Subtype.ext (ψ.map_add_eq_mul x y) }
  have hcoe : ((kloostermanSum 1 ψ' a b : A) : R) = kloostermanSum 1 ψ a b := by
    let := Fintype.ofFinite F
    simp [kloostermanSum_def, ψ']
  obtain ⟨I, hI, hIp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := A) (Ideal.span {(p : ℤ)})
  let _ := Ideal.Quotient.field I
  have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    simpa using (Ideal.mem_of_liesOver I (Ideal.span {(p : ℤ)}) (p : ℤ)).1
      (Ideal.mem_span_singleton_self _)
  have he : kloostermanSum 1 ψ' a b ^ n = (m : A) := by
    apply Subtype.ext
    simpa [hcoe] using h
  apply (CharP.intCast_eq_intCast (A ⧸ I) p).1
  simpa only [map_pow, map_kloostermanSum_one_of_charP, map_intCast, Int.cast_pow,
    Int.cast_neg, Int.cast_one] using (congrArg (Ideal.Quotient.mk I) he).symm

/-- The absolute value of an untwisted Kloosterman sum over a finite field cannot equal the
Weil endpoint. The result includes characteristic two and extensions of prime fields. -/
theorem norm_kloostermanSum_one_ne_two_mul_sqrt_card (ψ : AddChar F ℂ) (a b : F) :
    ‖kloostermanSum 1 ψ a b‖ ≠ 2 * Real.sqrt (Nat.card F) := by
  let := Fintype.ofFinite F
  intro h
  have hsq : kloostermanSum 1 ψ a b ^ 2 = ((4 * Nat.card F : ℤ) : ℂ) := by
    calc kloostermanSum 1 ψ a b ^ 2
        = (‖kloostermanSum 1 ψ a b‖ : ℂ) ^ 2 := by
          simpa only [starRingEnd_apply, star_kloostermanSum_one, sq] using
            Complex.mul_conj' (kloostermanSum 1 ψ a b)
      _ = _ := by
          rw [h, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity)]
          push_cast
          ring
  have hr := (CharP.intCast_eq_intCast F (ringChar F)).2
    (modEq_of_kloostermanSum_one_pow_eq_intCast ψ a b hsq)
  simp [Nat.card_eq_fintype_card] at hr

end TauCeti
