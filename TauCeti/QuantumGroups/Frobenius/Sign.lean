/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.Frobenius.OrderData

/-!
# The signs of the modified datum

Let `A` be a symmetrizable datum and `ζ` an element of a monoid such that `ζ²` has order `L ≥ 1`.
The braided commutator relations in the target of the Frobenius map contain the signs
`(ζ ^ d*ᵢ) ^ (-a*ᵢⱼ)`, for the matrix `a*` and the symmetrizer `d*` of the modified datum. This file
shows that such a sign is not `1` exactly if `aᵢⱼ` and `aⱼᵢ` are odd and the order of `ζ ^ dᵢ` is
congruent to `2` modulo `4`.

In finite type both entries are odd exactly for the simple and the triple edges of the diagram.

## Main results

* `TauCeti.SymmetrizableDatum.pow_modifiedDatum_symmetrizer_pow_eq_one_iff`: the
  criterion for one edge.

## References

* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Theorem 6.1, where the braided cases
  are listed by Dynkin type.
-/

public section

namespace TauCeti.SymmetrizableDatum

variable {I M : Type*} {A : SymmetrizableDatum I} {L : ℕ} [Monoid M] {ζ : M}

/-- The sign `(ζ ^ d*ᵢ) ^ (-a*ᵢⱼ)` as a power of `ζ ^ dᵢ`. -/
private theorem pow_modifiedDatum_symmetrizer_pow (hL : 0 < L) (i j : I) :
    (ζ ^ (A.modifiedDatum L hL).symmetrizer i) ^ (-(A.modifiedDatum L hL).cartan i j).toNat =
      (ζ ^ A.symmetrizer i) ^
        (A.frobeniusOrder L i * (A.frobeniusOrder L j * (-A.cartan i j).toNat)) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  have h1 := A.isGeneralizedCartan.offDiag_nonpos i j hij
  have h2 := (A.modifiedDatum L hL).isGeneralizedCartan.offDiag_nonpos i j hij
  have h3 := A.frobeniusOrder_mul_modifiedDatum_cartan L hL i j
  rw [modifiedDatum_symmetrizer_apply, ← pow_mul, ← pow_mul]
  congr 1
  zify
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  linear_combination (-(A.frobeniusOrder L i : ℤ) * A.symmetrizer i) * h3

/-- If `aᵢⱼ` and `aⱼᵢ` are odd, then `ℓᵢ` and `ℓⱼ` have the same parity. -/
private theorem even_frobeniusOrder_iff {i j : I} (h1 : Odd (-A.cartan i j).toNat)
    (h2 : Odd (-A.cartan j i).toNat) :
    Even (A.frobeniusOrder L j) ↔ Even (A.frobeniusOrder L i) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hdvd (i j : I) (hij : i ≠ j) :
      A.frobeniusOrder L i ∣ A.frobeniusOrder L j * (-A.cartan i j).toNat := by
    have h := A.frobeniusOrder_dvd_frobeniusOrder_mul_cartan L i j
    have h1 := A.isGeneralizedCartan.offDiag_nonpos i j hij
    zify
    rw [Int.toNat_of_nonneg (by omega), mul_neg]
    exact h.neg_right
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Nat.even_mul.1 (h.trans_dvd (hdvd j i hij.symm))).resolve_right
      (Nat.not_even_iff_odd.2 h2)
  · exact (Nat.even_mul.1 (h.trans_dvd (hdvd i j hij))).resolve_right
      (Nat.not_even_iff_odd.2 h1)

/-- Let `q²` have order `ℓ`, let `a` be odd and let `ℓ` and `ℓ'` have the same parity. Then
`q ^ (ℓ ℓ' a) = 1` unless the order of `q` is `2` modulo `4`. -/
private theorem pow_eq_one_iff_of_odd {M : Type*} [Monoid M] {q : M} {ℓ ℓ' a : ℕ}
    (hi : orderOf (q ^ 2) = ℓ) (ha : Odd a) (hpar : Even ℓ' ↔ Even ℓ) :
    q ^ (ℓ * (ℓ' * a)) = 1 ↔ ¬ orderOf q % 4 = 2 := by
  rcases ℓ.eq_zero_or_pos with rfl | hpos
  · have hq : orderOf q = 0 := by
      rwa [orderOf_eq_zero_iff, isOfFinOrder_pow, or_iff_left two_ne_zero,
        ← orderOf_eq_zero_iff] at hi
    simp [hq]
  rw [← orderOf_dvd_iff_pow_eq_one]
  rw [orderOf_pow' q two_ne_zero] at hi
  rcases Nat.even_or_odd (orderOf q) with ⟨r, hr⟩ | hq
  · rw [← two_mul] at hr
    rw [hr, Nat.gcd_eq_right (dvd_mul_right 2 r), Nat.mul_div_cancel_left _ two_pos] at hi
    rw [hr, hi, mul_comm 2, Nat.mul_dvd_mul_iff_left hpos, ← even_iff_two_dvd, Nat.even_mul,
      or_iff_left (Nat.not_even_iff_odd.2 ha), hpar, Nat.even_iff]
    omega
  · have h4 : (orderOf q).gcd 2 = 1 := Nat.coprime_two_right.2 hq
    rw [h4, Nat.div_one] at hi
    rw [hi]
    obtain ⟨r, hr⟩ := hi ▸ hq
    exact iff_of_true (dvd_mul_right _ _) fun h ↦ by omega

/-- **The signs of the modified datum.** Let `ζ²` have order `L ≥ 1`. For `i ≠ j` the sign
`(ζ ^ d*ᵢ) ^ (-a*ᵢⱼ)` of the modified datum is `1`, unless `aᵢⱼ` and `aⱼᵢ` are odd and the order of
`ζ ^ dᵢ` is congruent to `2` modulo `4`. In these cases it is not `1`. For `i = j` the exponent is
read as `0` and `aᵢᵢ = 2` is even, so the equivalence holds as well. -/
theorem pow_modifiedDatum_symmetrizer_pow_eq_one_iff (hL : 0 < L)
    (hζ : orderOf (ζ ^ 2) = L) (i j : I) :
    (ζ ^ (A.modifiedDatum L hL).symmetrizer i) ^ (-(A.modifiedDatum L hL).cartan i j).toNat = 1 ↔
      ¬ (Odd (A.cartan i j) ∧ Odd (A.cartan j i) ∧ orderOf (ζ ^ A.symmetrizer i) % 4 = 2) := by
  rcases eq_or_ne i j with rfl | hij
  · have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2]
  have hord (i : I) : orderOf ((ζ ^ A.symmetrizer i) ^ 2) = A.frobeniusOrder L i := by
    rw [← pow_mul, mul_comm, A.orderOf_pow_two_mul_symmetrizer, hζ]
  have hodd (i j : I) (hij : i ≠ j) : Odd (-A.cartan i j).toNat ↔ Odd (A.cartan i j) := by
    have h1 := A.isGeneralizedCartan.offDiag_nonpos i j hij
    rw [← Int.odd_natCast, Int.toNat_of_nonneg (by omega), odd_neg]
  -- An even entry in one of the two places makes the sign trivial.
  have heven (i j : I) (h : ¬ Odd (-A.cartan i j).toNat) : (ζ ^ A.symmetrizer i) ^
      (A.frobeniusOrder L i * (A.frobeniusOrder L j * (-A.cartan i j).toNat)) = 1 := by
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.1 h
    rw [ha, ← two_mul, show A.frobeniusOrder L i * (A.frobeniusOrder L j * (2 * a)) =
      2 * (A.frobeniusOrder L i * (A.frobeniusOrder L j * a)) by ring, pow_mul, ← hord i, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have hsymm : (ζ ^ A.symmetrizer i) ^
        (A.frobeniusOrder L i * (A.frobeniusOrder L j * (-A.cartan i j).toNat)) =
      (ζ ^ A.symmetrizer j) ^
        (A.frobeniusOrder L j * (A.frobeniusOrder L i * (-A.cartan j i).toNat)) := by
    have h1 := A.isGeneralizedCartan.offDiag_nonpos i j hij
    have h2 := A.isGeneralizedCartan.offDiag_nonpos j i hij.symm
    have h3 := A.symmetrizes i j
    rw [← pow_mul, ← pow_mul]
    congr 1
    zify
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    linear_combination (-(A.frobeniusOrder L i : ℤ) * A.frobeniusOrder L j) * h3
  rw [pow_modifiedDatum_symmetrizer_pow hL, ← hodd i j hij, ← hodd j i hij.symm]
  by_cases h1 : Odd (-A.cartan i j).toNat
  swap
  · simp [heven i j h1, h1]
  by_cases h2 : Odd (-A.cartan j i).toNat
  swap
  · simp [hsymm, heven j i h2, h2]
  rw [pow_eq_one_iff_of_odd (hord i) h1 (even_frobeniusOrder_iff h1 h2)]
  simp [h1, h2]

end TauCeti.SymmetrizableDatum
