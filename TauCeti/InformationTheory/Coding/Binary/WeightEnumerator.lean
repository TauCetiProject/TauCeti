/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Weight-enumerator symmetries of binary codes

The weight enumerator of a doubly-even code is invariant under multiplying its second argument
by a fourth root of unity. For a self-dual binary code, the MacWilliams substitution gives
`W_C(X + Y, X - Y) = 2^(n/2) W_C(X, Y)` in `ℤ[X, Y]`. Together these symmetries give the
length restriction for Type II codes.

The weight distribution of a doubly-even code vanishes at the weights not divisible by four, and
that of a code containing the all-ones word is symmetric.

## Main statements

* `IsDoublyEven.weightDistribution_eq_zero_of_not_four_dvd`: the vanishing for doubly-even codes.
* `weightDistribution_card_sub`: the symmetry for codes containing the all-ones word.
* `IsDoublyEven.aeval_weightEnumerator_mul_second`: the fourth-root symmetry over any
  commutative ring.
* `IsDoublyEven.aeval_weightEnumerator_mul_I`: its polynomial identity over `ℂ`.
* `aeval_weightEnumerator_add_sub_of_isSelfDual`: the integral self-dual MacWilliams
  symmetry.

See Huffman and Pless, *Fundamentals of Error-Correcting Codes*, Chapters 7 and 9.
-/

public section

namespace TauCeti.BinaryCode

open MvPolynomial

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

/-- A doubly-even code has no words of a weight that is not divisible by four. -/
theorem IsDoublyEven.weightDistribution_eq_zero_of_not_four_dvd (hC : IsDoublyEven C) {w : ℕ}
    (hw : ¬ 4 ∣ w) :
    (C : Set (ι → ZMod 2)).weightDistribution w = 0 := by
  by_contra h
  obtain ⟨x, hx, rfl⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp h
  exact hw (isDoublyEven_iff.mp hC x hx)

/-- In a binary code of length `n` containing the all-ones word, such as a self-dual code, there
are as many words of weight `n - w` as of weight `w`: adding the all-ones word exchanges them. -/
theorem weightDistribution_card_sub (hC : 1 ∈ C) {w : ℕ} (hw : w ≤ Fintype.card ι) :
    (C : Set (ι → ZMod 2)).weightDistribution (Fintype.card ι - w) =
      (C : Set (ι → ZMod 2)).weightDistribution w := by
  have hadd (x : ι → ZMod 2) : hammingNorm (x + 1) + hammingNorm x = Fintype.card ι := by
    have h := hammingNorm_add_add_two_mul_card_support_inter x 1
    simp only [Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true, and_true] at h
    have h1 : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by simp [hammingNorm]
    rw [h1] at h
    simp only [hammingNorm, ne_eq] at h ⊢
    omega
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  refine Nat.card_congr ((Equiv.addRight 1).subtypeEquiv fun x ↦ ?_)
  have := hadd x
  simp only [Equiv.coe_addRight, SetLike.mem_coe, add_mem_cancel_right hC]
  exact and_congr_right fun _ ↦ by omega

/-- The weight enumerator of a doubly-even code is unchanged when its second argument is
multiplied by a fourth root of unity. Taking `R = ℂ[X,Y]` gives the polynomial symmetry. -/
@[simp]
theorem IsDoublyEven.aeval_weightEnumerator_mul_second {R : Type*} [CommRing R]
    (hC : IsDoublyEven C) {ζ : R} (hζ : ζ ^ 4 = 1) (x y : R) :
    aeval ![x, ζ * y] (C : Set (ι → ZMod 2)).weightEnumerator =
      aeval ![x, y] (C : Set (ι → ZMod 2)).weightEnumerator := by
  classical
  rw [Set.weightEnumerator_eq_sum (Set.toFinite _)]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨k, hk⟩ := isDoublyEven_iff.mp hC c (by simpa using hc)
  simp [hk, mul_pow, pow_mul, hζ]

/-- Replacing `Y` by `iY` leaves the homogeneous weight enumerator of a doubly-even code
unchanged, as a polynomial identity over `ℂ`. -/
theorem IsDoublyEven.aeval_weightEnumerator_mul_I (hC : IsDoublyEven C) :
    aeval ![(X 0 : MvPolynomial (Fin 2) ℂ),
      (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) * X 1]
        (C : Set (ι → ZMod 2)).weightEnumerator =
      aeval ![(X 0 : MvPolynomial (Fin 2) ℂ), X 1]
        (C : Set (ι → ZMod 2)).weightEnumerator :=
  hC.aeval_weightEnumerator_mul_second (ζ := MvPolynomial.C Complex.I)
    (by simp [← map_pow, Complex.I_pow_four]) (X 0) (X 1)

/-- The integral MacWilliams symmetry of a self-dual binary code. -/
theorem aeval_weightEnumerator_add_sub_of_isSelfDual (hC : C.IsSelfDual) :
    aeval ![X 0 + X 1, X 0 - X 1] (C : Set (ι → ZMod 2)).weightEnumerator =
      (2 : MvPolynomial (Fin 2) ℤ) ^ (Fintype.card ι / 2) *
        (C : Set (ι → ZMod 2)).weightEnumerator := by
  have h := Submodule.aeval_weightEnumerator_of_isSelfDual hC
  norm_num [Nat.card_eq_fintype_card] at h
  exact h

end TauCeti.BinaryCode
