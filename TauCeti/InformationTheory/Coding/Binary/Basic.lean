/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.FinCases

/-!
# Even and doubly-even binary codes

Binary Hamming weights detect Euclidean orthogonality: the dot product is the parity of the
intersection of supports, and the weight of a sum subtracts twice that intersection. In particular,
adding the all-ones word exchanges the zero and the nonzero coordinates
(`TauCeti.hammingNorm_add_one_add_hammingNorm`). Consequently,
a binary linear code whose weights are all divisible by four is self-orthogonal, and two codewords
in a binary additive code of minimum nonzero weight at least `d` coincide whenever they share
enough nonzero coordinates (`TauCeti.eq_of_mem_of_hammingNorm_add_lt`).

Every nonzero word of an even code has weight at least two.
An even code is characterized by membership of the all-ones word in its dual. In particular,
a binary self-dual code is even and contains the all-ones word. These facts supply the elementary
parity constraints used in the study of doubly-even self-dual codes.

In a doubly-even code a quarter of the weight is a function of degree three modulo two: its second
polarization is half the size of the intersection of two supports
(`TauCeti.BinaryCode.IsDoublyEven.natCast_hammingNorm_add_div_four`), and its third polarization is
the parity of the intersection of three supports, the dot product of the coordinatewise product
of two words with the third
(`TauCeti.BinaryCode.IsDoublyEven.mul_dotProduct_eq_sum_hammingNorm_div_four`).

The conventions and weight-intersection argument follow Huffman and Pless,
*Fundamentals of Error-Correcting Codes*, Chapters 1 and 9.
-/

public section

namespace TauCeti

open Matrix

variable {ι : Type*} [Fintype ι]

/-- For binary words, the weight of a sum plus twice the size of the support intersection is
the sum of the weights. -/
theorem hammingNorm_add_add_two_mul_card_support_inter (x y : ι → ZMod 2) :
    hammingNorm (x + y) +
        2 * (Finset.univ.filter (fun i ↦ x i ≠ 0 ∧ y i ≠ 0)).card =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h (a b : ZMod 2) :
      (if a + b ≠ 0 then 1 else 0) + 2 * (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) =
        (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0 : ℕ) := by
    fin_cases a <;> fin_cases b <;> decide
  exact h (x i) (y i)

/-- The weights of a binary word and of its complement, the sum with the all-ones word, add up to
the length. -/
theorem hammingNorm_add_one_add_hammingNorm (x : ι → ZMod 2) :
    hammingNorm (x + 1) + hammingNorm x = Fintype.card ι := by
  have h := hammingNorm_add_add_two_mul_card_support_inter x 1
  have h1 : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by simp [hammingNorm]
  have hx : (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ (1 : ι → ZMod 2) i ≠ 0).card = hammingNorm x := by
    simp [hammingNorm]
  omega

/-- The binary dot product is the cardinality of the support intersection, reduced modulo two. -/
theorem dotProduct_eq_card_support_inter (x y : ι → ZMod 2) :
    x ⬝ᵥ y = ((Finset.univ.filter (fun i ↦ x i ≠ 0 ∧ y i ≠ 0)).card : ZMod 2) := by
  simp only [dotProduct, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  generalize x i = a, y i = b
  fin_cases a <;> fin_cases b <;> decide

/-- A binary word has self-dot-product equal to its weight modulo two. -/
@[simp]
theorem dotProduct_self_eq_hammingNorm (x : ι → ZMod 2) :
    x ⬝ᵥ x = (hammingNorm x : ZMod 2) := by
  simp [dotProduct_eq_card_support_inter, hammingNorm]

/-- Pairing a binary word with the all-ones word gives its weight modulo two. -/
@[simp]
theorem dotProduct_one_eq_hammingNorm (x : ι → ZMod 2) :
    x ⬝ᵥ (1 : ι → ZMod 2) = (hammingNorm x : ZMod 2) := by
  simp [dotProduct_eq_card_support_inter, hammingNorm]

/-- The dot product of the coordinatewise product of two binary words with the first of them is
the dot product of the two words. -/
@[simp]
theorem mul_dotProduct_left (x y : ι → ZMod 2) : (x * y) ⬝ᵥ x = x ⬝ᵥ y :=
  Finset.sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * b * a = a * b) (x i) (y i)

/-- The dot product of the coordinatewise product of two binary words with the second of them is
the dot product of the two words. -/
@[simp]
theorem mul_dotProduct_right (x y : ι → ZMod 2) : (x * y) ⬝ᵥ y = x ⬝ᵥ y :=
  Finset.sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * b * b = a * b) (x i) (y i)

/-- The dot product of the coordinatewise square of a binary word with a second word is the dot
product of the two words. -/
@[simp]
theorem mul_self_dotProduct (x y : ι → ZMod 2) : (x * x) ⬝ᵥ y = x ⬝ᵥ y :=
  Finset.sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * a * b = a * b) (x i) (y i)

/-- The coordinates of the `0`/`1` lift of a binary word sum to its weight. -/
theorem sum_val_eq_hammingNorm (x : ι → ZMod 2) : ∑ i, (x i).val = hammingNorm x := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x i = a
  fin_cases a <;> rfl

/-- The sum of two binary words of weights divisible by four again has weight divisible by
four exactly when the two words are orthogonal. -/
@[simp]
theorem four_dvd_hammingNorm_add_iff {x y : ι → ZMod 2}
    (hx : 4 ∣ hammingNorm x) (hy : 4 ∣ hammingNorm y) :
    4 ∣ hammingNorm (x + y) ↔ x ⬝ᵥ y = 0 := by
  rw [dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff]
  have h := hammingNorm_add_add_two_mul_card_support_inter x y
  omega

/-- In a binary additive code whose nonzero codewords have Hamming weight at least `d`, two
codewords whose supports both contain `s` are equal whenever the sum of their weights is strictly
less than `d + 2 * s.card`. -/
theorem eq_of_mem_of_hammingNorm_add_lt {S : Type*} [SetLike S (ι → ZMod 2)]
    [AddSubgroupClass S (ι → ZMod 2)] {C : S} {d : ℕ}
    (hd : ∀ z ∈ C, z ≠ 0 → d ≤ hammingNorm z) {x y : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C)
    {s : Finset ι} (hs : ∀ i ∈ s, x i ≠ 0 ∧ y i ≠ 0)
    (hcard : hammingNorm x + hammingNorm y < d + 2 * s.card) : x = y := by
  by_contra hxy
  have hd_le : d ≤ hammingNorm (x + y) :=
    (funext fun i ↦ CharTwo.sub_eq_add (x i) (y i) : x - y = x + y) ▸
      hd (x - y) (sub_mem hx hy) (sub_ne_zero.mpr hxy)
  have hinter : s.card ≤ (Finset.univ.filter fun i ↦ x i ≠ 0 ∧ y i ≠ 0).card :=
    Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩
  have hnorm := hammingNorm_add_add_two_mul_card_support_inter x y
  omega

namespace BinaryCode

/-- A binary code is even if all its words have even Hamming weight. -/
def IsEven (C : LinearCode (ZMod 2) ι) : Prop :=
  ∀ x ∈ C, Even (hammingNorm x)

/-- A binary code is doubly even if all its Hamming weights are divisible by four. -/
def IsDoublyEven (C : LinearCode (ZMod 2) ι) : Prop :=
  ∀ x ∈ C, 4 ∣ hammingNorm x

variable {C D : LinearCode (ZMod 2) ι}

/-- Evenness can be checked word by word. -/
theorem isEven_iff : IsEven C ↔ ∀ x ∈ C, Even (hammingNorm x) :=
  Iff.rfl

/-- Every nonzero word of an even binary code has Hamming weight at least two. -/
theorem IsEven.two_le_hammingNorm (hC : IsEven C) {x : ι → ZMod 2} (hx : x ∈ C) (hx0 : x ≠ 0) :
    2 ≤ hammingNorm x :=
  Nat.le_of_dvd (hammingNorm_pos_iff.mpr hx0) (even_iff_two_dvd.mp (isEven_iff.mp hC x hx))

/-- Double evenness can be checked by divisibility of the weight of each word by four. -/
theorem isDoublyEven_iff : IsDoublyEven C ↔ ∀ x ∈ C, 4 ∣ hammingNorm x :=
  Iff.rfl

/-- Every doubly-even code is even. -/
theorem IsDoublyEven.isEven (hC : IsDoublyEven C) : IsEven C := by
  intro x hx
  exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (hC x hx))

/-- Evenness passes to subcodes. -/
theorem IsEven.mono (hD : IsEven D) (hCD : C ≤ D) : IsEven C :=
  fun x hx ↦ hD x (hCD hx)

/-- Double evenness passes to subcodes. -/
theorem IsDoublyEven.mono (hD : IsDoublyEven D) (hCD : C ≤ D) : IsDoublyEven C :=
  fun x hx ↦ hD x (hCD hx)

/-- An even binary code is precisely one whose dual contains the all-ones word. -/
theorem isEven_iff_one_mem_euclideanDual :
    IsEven C ↔ (1 : ι → ZMod 2) ∈ C.euclideanDual := by
  simp [IsEven, Submodule.mem_euclideanDual, ZMod.natCast_eq_zero_iff_even]

/-- For binary codes, evenness is exactly containment in the single-parity-check code. -/
theorem isEven_iff_le_singleParityCheckCode :
    IsEven C ↔ C ≤ singleParityCheckCode (ZMod 2) ι := by
  rw [isEven_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_singleParityCheckCode]
  have hsum (x : ι → ZMod 2) : ∑ i, x i = (hammingNorm x : ZMod 2) := by
    simpa [dotProduct] using dotProduct_one_eq_hammingNorm x
  simp only [hsum, ZMod.natCast_eq_zero_iff_even]

/-- Every self-orthogonal binary code is even. -/
theorem isEven_of_isSelfOrthogonal (hC : C.IsSelfOrthogonal) : IsEven C := by
  intro x hx
  have h := Submodule.isSelfOrthogonal_iff.mp hC x hx x hx
  simpa [ZMod.natCast_eq_zero_iff_even] using h

/-- A doubly-even binary linear code is self-orthogonal. -/
theorem IsDoublyEven.isSelfOrthogonal (hC : IsDoublyEven C) : C.IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff]
  intro x hx y hy
  rw [dotProduct_eq_card_support_inter, ZMod.natCast_eq_zero_iff]
  have hxy := hammingNorm_add_add_two_mul_card_support_inter x y
  have hx4 := hC x hx
  have hy4 := hC y hy
  have hsum4 := hC (x + y) (C.add_mem hx hy)
  omega

open Finset in
/-- In a doubly even code the second polarization of a quarter of the weight, taken modulo two, is
half the size of the intersection of the supports. -/
theorem IsDoublyEven.natCast_hammingNorm_add_div_four (hC : IsDoublyEven C) {x y : ι → ZMod 2}
    (hx : x ∈ C) (hy : y ∈ C) :
    ((hammingNorm (x + y) / 4 : ℕ) : ZMod 2) = (hammingNorm x / 4 : ℕ) + (hammingNorm y / 4 : ℕ) +
      (#{i | x i ≠ 0 ∧ y i ≠ 0} / 2 : ℕ) := by
  have h := hammingNorm_add_add_two_mul_card_support_inter x y
  have h₁ := isDoublyEven_iff.mp hC x hx
  have h₂ := isDoublyEven_iff.mp hC y hy
  have h₃ := isDoublyEven_iff.mp hC (x + y) (C.add_mem hx hy)
  have key : hammingNorm (x + y) / 4 + #{i | x i ≠ 0 ∧ y i ≠ 0} / 2 =
      hammingNorm x / 4 + hammingNorm y / 4 := by omega
  have := congr(($key : ZMod 2))
  push_cast at this
  grind

open Finset in
/-- In a doubly even code the parity of the intersection of three supports is the third
polarization of a quarter of the weight, so that a quarter of the weight is a function of degree
three modulo two. -/
theorem IsDoublyEven.mul_dotProduct_eq_sum_hammingNorm_div_four (hC : IsDoublyEven C)
    {x y z : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    (x * y) ⬝ᵥ z = (hammingNorm (x + y + z) / 4 : ℕ) + (hammingNorm (x + y) / 4 : ℕ) +
      (hammingNorm (x + z) / 4 : ℕ) + (hammingNorm (y + z) / 4 : ℕ) + (hammingNorm x / 4 : ℕ) +
      (hammingNorm y / 4 : ℕ) + (hammingNorm z / 4 : ℕ) := by
  have h₁ := hC.natCast_hammingNorm_add_div_four (C.add_mem hx hy) hz
  have h₂ := hC.natCast_hammingNorm_add_div_four hx hz
  have h₃ := hC.natCast_hammingNorm_add_div_four hy hz
  have heven {u : ι → ZMod 2} (hu : u ∈ C) : 2 ∣ #{i | u i ≠ 0 ∧ z i ≠ 0} := by
    rw [← ZMod.natCast_eq_zero_iff, ← dotProduct_eq_card_support_inter]
    exact Submodule.isSelfOrthogonal_iff.mp hC.isSelfOrthogonal u hu z hz
  -- Coordinate by coordinate, `x + y` meets `z` where exactly one of `x` and `y` does.
  have hcard : #{i | (x + y) i ≠ 0 ∧ z i ≠ 0} + 2 * #{i | (x * y) i ≠ 0 ∧ z i ≠ 0} =
      #{i | x i ≠ 0 ∧ z i ≠ 0} + #{i | y i ≠ 0 ∧ z i ≠ 0} := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    have h : ∀ a b c : ZMod 2, (if a + b ≠ 0 ∧ c ≠ 0 then 1 else 0) +
        2 * (if a * b ≠ 0 ∧ c ≠ 0 then 1 else 0) =
          (if a ≠ 0 ∧ c ≠ 0 then 1 else 0) + (if b ≠ 0 ∧ c ≠ 0 then 1 else 0 : ℕ) := by
      decide
    exact sum_congr rfl fun i _ ↦ h (x i) (y i) (z i)
  have key : #{i | (x + y) i ≠ 0 ∧ z i ≠ 0} / 2 + #{i | (x * y) i ≠ 0 ∧ z i ≠ 0} =
      #{i | x i ≠ 0 ∧ z i ≠ 0} / 2 + #{i | y i ≠ 0 ∧ z i ≠ 0} / 2 := by
    have := heven (C.add_mem hx hy)
    have := heven hx
    have := heven hy
    omega
  have := congr(($key : ZMod 2))
  push_cast at this
  rw [dotProduct_eq_card_support_inter]
  grind

/-- A self-dual binary code contains the all-ones word. -/
theorem one_mem_of_isSelfDual (hC : C.IsSelfDual) : (1 : ι → ZMod 2) ∈ C := by
  rw [← hC.euclideanDual_eq]
  exact isEven_iff_one_mem_euclideanDual.mp (isEven_of_isSelfOrthogonal hC.isSelfOrthogonal)

end BinaryCode

end TauCeti
