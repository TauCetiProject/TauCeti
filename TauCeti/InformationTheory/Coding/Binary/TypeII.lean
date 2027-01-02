/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Operations
public import TauCeti.InformationTheory.Coding.Binary.WeightEnumerator
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.TwoPowTypeII

/-!
# Type II binary codes

A Type II binary code is a doubly-even Euclidean self-dual code. Its length is divisible
by eight. The two weight-enumerator symmetries underlying this restriction are the
MacWilliams substitution and invariance under multiplying the second variable by `I`.
The latter symmetry is stated for any fourth root of unity in a commutative ring, so it
applies both to evaluation at complex numbers and to polynomials with complex coefficients.

A direct sum of binary codes is Type II exactly when both summands are, and the Type II
property is invariant under coordinate permutations, monomial equivalences, and semilinear
equivalences. Over the binary field the latter two are coordinate permutations.

In length twenty-four the MacWilliams identity determines the weight distribution of a Type II code
from its number of words of weight four.

The argument follows the classical weight-enumerator proof of the length restriction;
see Huffman and Pless, *Fundamentals of Error-Correcting Codes*, Chapter 9.
-/

public section

namespace TauCeti.BinaryCode

open MvPolynomial Complex

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

/-- A Type II binary code is doubly even and Euclidean self-dual. -/
def IsTypeII (C : LinearCode (ZMod 2) ι) : Prop :=
  IsDoublyEven C ∧ C.IsSelfDual

/-- A doubly-even Euclidean self-dual binary code is Type II. -/
theorem IsDoublyEven.isTypeII (hC : IsDoublyEven C) (hdual : C.IsSelfDual) : IsTypeII C :=
  ⟨hC, hdual⟩

/-- Every Type II code is doubly even. -/
theorem IsTypeII.isDoublyEven (hC : IsTypeII C) : IsDoublyEven C :=
  hC.1

/-- Every Type II code is Euclidean self-dual. -/
theorem IsTypeII.isSelfDual (hC : IsTypeII C) : C.IsSelfDual :=
  hC.2

/-- Over `ℤ/2 = ℤ/2^1`, the Type II condition for codes over `ℤ/2^r` is the binary Type II
condition: binary Euclidean weights are Hamming weights. -/
theorem _root_.TauCeti.TwoPowCode.isTypeII_one_iff :
    TwoPowCode.IsTypeII 1 C.toAddSubgroup ↔ IsTypeII C := by
  rw [TwoPowCode.isTypeII_iff, IsTypeII, isDoublyEven_iff, Submodule.isSelfDual_iff, and_comm]
  simp

/-! ### Direct sums and equivalences -/

section Operations

variable {κ : Type*} [Fintype κ] {D : LinearCode (ZMod 2) κ}

/-- A direct sum of binary codes is Type II exactly when both summands are Type II. -/
@[simp]
theorem isTypeII_directSum_iff : IsTypeII (C.directSum D) ↔ IsTypeII C ∧ IsTypeII D := by
  simp only [IsTypeII, isDoublyEven_directSum_iff, Submodule.isSelfDual_directSum_iff]
  tauto

/-- The direct sum of two Type II binary codes is Type II. -/
theorem IsTypeII.directSum (hC : IsTypeII C) (hD : IsTypeII D) : IsTypeII (C.directSum D) :=
  isTypeII_directSum_iff.mpr ⟨hC, hD⟩

/-- The Type II property of binary codes is invariant under permutation equivalence. -/
theorem isTypeII_iff_of_isPermutationEquivalent (h : IsPermutationEquivalent C D) :
    IsTypeII C ↔ IsTypeII D :=
  and_congr (isDoublyEven_iff_of_isPermutationEquivalent h) h.isSelfDual_iff

/-- Permutation equivalence preserves the Type II property of binary codes. -/
theorem IsTypeII.of_isPermutationEquivalent (hC : IsTypeII C) (h : IsPermutationEquivalent C D) :
    IsTypeII D :=
  (isTypeII_iff_of_isPermutationEquivalent h).mp hC

/-- The Type II property of binary codes is invariant under monomial equivalence. -/
theorem isTypeII_iff_of_isMonomialEquivalent (h : IsMonomialEquivalent C D) :
    IsTypeII C ↔ IsTypeII D :=
  isTypeII_iff_of_isPermutationEquivalent (isMonomialEquivalent_iff_isPermutationEquivalent.mp h)

/-- Monomial equivalence preserves the Type II property of binary codes. -/
theorem IsTypeII.of_isMonomialEquivalent (hC : IsTypeII C) (h : IsMonomialEquivalent C D) :
    IsTypeII D :=
  (isTypeII_iff_of_isMonomialEquivalent h).mp hC

/-- The Type II property of binary codes is invariant under semilinear equivalence. -/
theorem isTypeII_iff_of_isSemilinearEquivalent (h : IsSemilinearEquivalent C D) :
    IsTypeII C ↔ IsTypeII D :=
  isTypeII_iff_of_isMonomialEquivalent (isSemilinearEquivalent_iff_isMonomialEquivalent.mp h)

/-- Semilinear equivalence preserves the Type II property of binary codes. -/
theorem IsTypeII.of_isSemilinearEquivalent (hC : IsTypeII C) (h : IsSemilinearEquivalent C D) :
    IsTypeII D :=
  (isTypeII_iff_of_isSemilinearEquivalent h).mp hC

end Operations

/-- A Type II binary code has length divisible by eight. -/
theorem IsTypeII.eight_dvd_card (hC : IsTypeII C) : 8 ∣ Fintype.card ι := by
  classical
  have hdim := hC.isSelfDual.two_mul_finrank_eq_card
  have hn : Fintype.card ι = 2 * (Fintype.card ι / 2) := by omega
  have hcard : (Nat.card C : ℂ) = 2 ^ (Fintype.card ι / 2) := by
    rw [hC.isSelfDual.natCard_eq, Nat.card_zmod, Nat.cast_pow,
      Nat.cast_ofNat]
  have hI : aeval ![1, I] (C : Set (ι → ZMod 2)).weightEnumerator = (Nat.card C : ℂ) := by
    have h := hC.isDoublyEven.aeval_weightEnumerator_mul_second I_pow_four (1 : ℂ) 1
    simpa [aeval_weightEnumerator_diag _ (Set.toFinite _)] using h
  have htransform : aeval ![1 + I, 1 - I] (C : Set (ι → ZMod 2)).weightEnumerator =
      (Nat.card C : ℂ) * (1 + I) ^ Fintype.card ι := by
    have h := hC.isDoublyEven.aeval_weightEnumerator_mul_second
      isPrimitiveRoot_neg_I.pow_eq_one (1 + I) (1 + I)
    have heq : -I * (1 + I) = 1 - I := by linear_combination -I_sq
    simpa only [heq, aeval_weightEnumerator_diag _ (Set.toFinite _),
      SetLike.coe_sort_coe] using h
  -- Evaluate MacWilliams at (1, I), then cancel the nonzero cardinality.
  have hmac := congrArg (aeval ![1, I] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℂ)
    (aeval_weightEnumerator_add_sub_of_isSelfDual hC.isSelfDual)
  rw [comp_aeval_apply] at hmac
  have heval : (fun i ↦ (aeval ![1, I] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℂ)
      (![X 0 + X 1, X 0 - X 1] i)) = ![1 + I, 1 - I] := by
    ext i
    fin_cases i <;> simp
  rw [heval, htransform, map_mul, map_pow, map_ofNat, hI] at hmac
  have hpow : (1 + I) ^ Fintype.card ι = 2 ^ (Fintype.card ι / 2) := by
    have hc0 : (Nat.card C : ℂ) ≠ 0 := by rw [hcard]; exact pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hc0
    simpa only [mul_comm] using hmac
  -- Since n is even, (1 + I)^n = 2^(n/2) forces I^(n/2) = 1.
  have hsquare : (1 + I) ^ 2 = 2 * I := by linear_combination I_sq
  have hroot : I ^ (Fintype.card ι / 2) = 1 := by
    rw [hn, pow_mul, hsquare, mul_pow] at hpow
    rw [← hn] at hpow
    exact (mul_left_cancel₀ (pow_ne_zero (Fintype.card ι / 2) (by norm_num : (2 : ℂ) ≠ 0)))
      (by simpa using hpow)
  have hfour := isPrimitiveRoot_I.dvd_of_pow_eq_one _ hroot
  omega

/-- The weight distribution `A` of a Type II binary code of length twenty-four is determined by
its number `A 4` of words of weight four: `A 0 = A 24 = 1`, `A 4 = A 20`,
`A 8 = A 16 = 759 - 4 * A 4`, `A 12 = 2576 + 6 * A 4`, and every other `A w` is zero. The values
are in `ℤ`, where the subtraction is not truncated. -/
theorem IsTypeII.weightDistribution_of_card_eq_twentyFour (hC : IsTypeII C)
    (hcard : Fintype.card ι = 24) (w : ℕ) :
    ((C : Set (ι → ZMod 2)).weightDistribution w : ℤ) =
      if w = 0 ∨ w = 24 then 1 else
      if w = 4 ∨ w = 20 then ((C : Set (ι → ZMod 2)).weightDistribution 4 : ℤ) else
      if w = 8 ∨ w = 16 then 759 - 4 * (C : Set (ι → ZMod 2)).weightDistribution 4 else
      if w = 12 then 2576 + 6 * (C : Set (ι → ZMod 2)).weightDistribution 4 else 0 := by
  by_cases hw : ¬ 4 ∣ w
  · rw [hC.isDoublyEven.weightDistribution_eq_zero_of_not_four_dvd hw]
    split_ifs <;> omega
  obtain hw24 | hw24 := lt_or_ge 24 w
  · rw [Set.weightDistribution_eq_zero_of_card_lt (hcard ▸ hw24)]
    split_ifs <;> omega
  have hzero (w : ℕ) (hw : ¬ 4 ∣ w) := hC.isDoublyEven.weightDistribution_eq_zero_of_not_four_dvd hw
  have h0 := Set.weightDistribution_zero C.zero_mem
  have hsymm (w : ℕ) (hw : w ≤ 24) :=
    weightDistribution_card_sub (one_mem_of_isSelfDual hC.isSelfDual) (hcard ▸ hw)
  set A := (C : Set (ι → ZMod 2)).weightDistribution with hA
  have h24 : A 24 = 1 := by simpa [hcard, h0] using hsymm 0
  have h20 : A 20 = A 4 := by simpa [hcard] using hsymm 4
  have h16 : A 16 = A 8 := by simpa [hcard] using hsymm 8
  -- The MacWilliams identity, evaluated at integers.
  have hmac (x y : ℤ) :
      4096 * (x ^ 24 + A 4 * x ^ 20 * y ^ 4 + A 8 * x ^ 16 * y ^ 8 + A 12 * x ^ 12 * y ^ 12 +
          A 8 * x ^ 8 * y ^ 16 + A 4 * x ^ 4 * y ^ 20 + y ^ 24) =
        (x + y) ^ 24 + A 4 * (x + y) ^ 20 * (x - y) ^ 4 + A 8 * (x + y) ^ 16 * (x - y) ^ 8 +
          A 12 * (x + y) ^ 12 * (x - y) ^ 12 + A 8 * (x + y) ^ 8 * (x - y) ^ 16 +
          A 4 * (x + y) ^ 4 * (x - y) ^ 20 + (x - y) ^ 24 := by
    simpa [hC.isSelfDual.natCard_eq, Set.weightEnumerator_def, hcard, Finset.sum_range_succ,
      ← hA, hzero, h0, h16, h20, h24] using aeval_macWilliams_identity
        (Submodule.natCard_mul_weightEnumerator_of_isSelfDual C hC.isSelfDual) x y
  -- Two points give two linear equations for `A 8` and `A 12`.
  have h₁ := hmac 1 0
  have h₂ := hmac 1 2
  have h8 : (A 8 : ℤ) = 759 - 4 * A 4 := by linarith only [h₁, h₂]
  have h12 : (A 12 : ℤ) = 2576 + 6 * A 4 := by linarith only [h₁, h8]
  obtain ⟨k, rfl⟩ := not_not.mp hw
  have hk : k ≤ 6 := by omega
  interval_cases k <;> simp [h0, h8, h12, h16, h20, h24]

end TauCeti.BinaryCode
