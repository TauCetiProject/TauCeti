/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.FactorSet
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Abel

/-!
# Code loops

Let `θ` be a factor set of a binary linear code `C` (`TauCeti.BinaryCode.LoopFactorSet`). The
*code loop* of `θ` is the set `𝔽₂ × C` with the product

`⟨a, d⟩ * ⟨b, e⟩ = ⟨a + b + θ(d, e), d + e⟩`.

It is a central extension of the elementary abelian group `C` by the two signs `±1`, and it is a
loop that is not a group unless the triple intersections of `C` are all even. The three
invariants of a factor set are its squares, commutators and associators: for elements `x`, `y`
and `z` above the codewords `d`, `e` and `f`,

* `x * x = (-1) ^ (|d| / 4)`,
* `x * y = (-1) ^ (|d ∩ e| / 2) * (y * x)`,
* `x * y * z = (-1) ^ |d ∩ e ∩ f| * (x * (y * z))`.

This file proves these three formulas, the loop axioms in the form of two-sided cancellation by
inverses, and the Moufang identities. For the extended binary Golay code this is the Parker loop
of order `2 ^ 13`, from which Conway builds the Monster.

## Main definitions

* `TauCeti.BinaryCode.CodeLoop`: the code loop of a factor set, with its product, identity,
  inverse and negation.
* `TauCeti.BinaryCode.CodeLoop.ofSign`: the central element `(-1) ^ a` of the code loop, for
  `a : 𝔽₂`.

## Main results

* `TauCeti.BinaryCode.CodeLoop.natCard`: the code loop has twice as many elements as the code.
* `TauCeti.BinaryCode.CodeLoop.inv_mul_cancel_left`,
  `TauCeti.BinaryCode.CodeLoop.mul_inv_cancel_right`: the inverse properties, which make the
  code loop a loop.
* `TauCeti.BinaryCode.CodeLoop.mul_self`, `TauCeti.BinaryCode.CodeLoop.mul_eq_ofSign_mul_swap`,
  `TauCeti.BinaryCode.CodeLoop.mul_mul_eq_ofSign_mul`: squares, commutators and associators.
* `TauCeti.BinaryCode.CodeLoop.moufang_left`, `TauCeti.BinaryCode.CodeLoop.moufang_right`,
  `TauCeti.BinaryCode.CodeLoop.moufang_middle`: the Moufang identities.

## References

* R. L. Griess, *Code loops*, J. Algebra 100 (1986), 224–234.
* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540.
-/

public section

namespace TauCeti.BinaryCode

open Finset Matrix

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

/-- The **code loop** of a factor set `θ` of a binary linear code `C`: the set `𝔽₂ × C` with
product `⟨a, d⟩ * ⟨b, e⟩ = ⟨a + b + θ(d, e), d + e⟩`. -/
@[ext]
structure CodeLoop (θ : LoopFactorSet C) where
  /-- The sign of an element of the code loop, as an exponent of `-1`. -/
  sign : ZMod 2
  /-- The codeword below an element of the code loop. -/
  word : C

namespace CodeLoop

variable {θ : LoopFactorSet C}

/-- The code loop is `𝔽₂ × C` as a type: the factor set twists the product, not the underlying
set. -/
def equivProd (θ : LoopFactorSet C) : CodeLoop θ ≃ ZMod 2 × C where
  toFun x := (x.sign, x.word)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivProd_apply (x : CodeLoop θ) : equivProd θ x = (x.sign, x.word) := (rfl)

@[simp]
theorem equivProd_symm_apply (p : ZMod 2 × C) : (equivProd θ).symm p = ⟨p.1, p.2⟩ := (rfl)

instance : Finite (CodeLoop θ) := Finite.of_equiv _ (equivProd θ).symm

/-- A code loop has twice as many elements as its code. -/
theorem natCard (θ : LoopFactorSet C) : Nat.card (CodeLoop θ) = 2 * Nat.card C := by
  rw [Nat.card_congr (equivProd θ), Nat.card_prod, Nat.card_zmod]

/-! ### The loop operations -/

instance instMul : Mul (CodeLoop θ) where
  mul x y := ⟨x.sign + y.sign + θ x.word y.word, x.word + y.word⟩

@[simp]
theorem mul_sign (x y : CodeLoop θ) : (x * y).sign = x.sign + y.sign + θ x.word y.word := rfl

@[simp]
theorem mul_word (x y : CodeLoop θ) : (x * y).word = x.word + y.word := rfl

instance instOne : One (CodeLoop θ) where one := ⟨0, 0⟩

@[simp] theorem one_sign : (1 : CodeLoop θ).sign = 0 := rfl

@[simp] theorem one_word : (1 : CodeLoop θ).word = 0 := rfl

/-- The inverse of an element of the code loop lies above the same codeword, and differs from the
element by the sign of its square. -/
instance instInv : Inv (CodeLoop θ) where
  inv x := ⟨x.sign + θ x.word x.word, x.word⟩

@[simp] theorem inv_sign (x : CodeLoop θ) : x⁻¹.sign = x.sign + θ x.word x.word := rfl

@[simp] theorem inv_word (x : CodeLoop θ) : x⁻¹.word = x.word := rfl

/-- The negative of an element of the code loop is the other element above the same codeword. -/
instance instNeg : Neg (CodeLoop θ) where
  neg x := ⟨x.sign + 1, x.word⟩

@[simp] theorem neg_sign (x : CodeLoop θ) : (-x).sign = x.sign + 1 := rfl

@[simp] theorem neg_word (x : CodeLoop θ) : (-x).word = x.word := rfl

instance instMulOneClass : MulOneClass (CodeLoop θ) where
  one_mul x := by ext : 1 <;> simp
  mul_one x := by ext : 1 <;> simp

instance instHasDistribNeg : HasDistribNeg (CodeLoop θ) where
  neg_neg x := by ext : 1 <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  neg_mul x y := by
    ext : 1
    · simp only [mul_sign, neg_sign, neg_word]; grind
    · rfl
  mul_neg x y := by
    ext : 1
    · simp only [mul_sign, neg_sign, neg_word]; grind
    · rfl

instance instInvolutiveInv : InvolutiveInv (CodeLoop θ) where
  inv_inv x := by ext : 1 <;> simp [add_assoc, CharTwo.add_self_eq_zero]

/-- The identity of a code loop is its own inverse. -/
instance instInvOneClass : InvOneClass (CodeLoop θ) where
  inv_one := by ext : 1 <;> simp

/-- An element of a code loop times its inverse is the identity. -/
@[simp]
protected theorem mul_inv_cancel (x : CodeLoop θ) : x * x⁻¹ = 1 := by
  ext : 1
  · simp only [mul_sign, inv_sign, inv_word, one_sign]; grind
  · simp [ZModModule.add_self]

/-- The inverse of an element of a code loop times the element is the identity. -/
@[simp]
protected theorem inv_mul_cancel (x : CodeLoop θ) : x⁻¹ * x = 1 := by
  ext : 1
  · simp only [mul_sign, inv_sign, inv_word, one_sign]; grind
  · simp [ZModModule.add_self]

/-- **The left inverse property** of a code loop. -/
@[simp]
protected theorem inv_mul_cancel_left (x y : CodeLoop θ) : x⁻¹ * (x * y) = y := by
  ext : 1
  · simp only [mul_sign, inv_sign, inv_word, mul_word, θ.apply_self_add]; grind
  · simp [← add_assoc, ZModModule.add_self]

/-- **The right inverse property** of a code loop. -/
@[simp]
protected theorem mul_inv_cancel_right (x y : CodeLoop θ) : x * y * y⁻¹ = x := by
  ext : 1
  · simp only [mul_sign, inv_sign, inv_word, mul_word, θ.apply_add_self]; grind
  · simp [add_assoc, ZModModule.add_self]

/-- The left inverse property of a code loop, with the inverse on the inner factor. -/
@[simp]
protected theorem mul_inv_cancel_left (x y : CodeLoop θ) : x * (x⁻¹ * y) = y := by
  simpa only [inv_inv] using CodeLoop.inv_mul_cancel_left x⁻¹ y

/-- The right inverse property of a code loop, with the inverse on the inner factor. -/
@[simp]
protected theorem inv_mul_cancel_right (x y : CodeLoop θ) : x * y⁻¹ * y = x := by
  simpa only [inv_inv] using CodeLoop.mul_inv_cancel_right x y⁻¹

/-- Inversion in a code loop reverses products. -/
@[simp]
protected theorem mul_inv_rev (x y : CodeLoop θ) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  ext : 1
  · have h : θ (x.word + y.word) (x.word + y.word) =
        θ x.word x.word + θ y.word y.word + (θ x.word y.word + θ y.word x.word) := by
      rw [θ.apply_add_apply_swap, θ.apply_self, θ.apply_self, θ.apply_self, Submodule.coe_add]
      exact θ.isDoublyEven.natCast_hammingNorm_add_div_four x.word.property y.word.property
    simp only [mul_sign, inv_sign, mul_word, inv_word, h]
    grind
  · simp [add_comm]

/-- Left and right multiplications in a code loop are injective. With finiteness they are
bijective, which is the defining property of a loop. -/
instance instIsCancelMul : IsCancelMul (CodeLoop θ) where
  mul_left_cancel x y z h := by
    simpa [CodeLoop.inv_mul_cancel_left] using congrArg (x⁻¹ * ·) h
  mul_right_cancel x y z h := by
    simpa [CodeLoop.mul_inv_cancel_right] using congrArg (· * x⁻¹) h

/-! ### The central signs -/

/-- The central element `(-1) ^ a` of the code loop, for `a : 𝔽₂`: the element of sign `a` above
the zero codeword. -/
def ofSign (a : ZMod 2) : CodeLoop θ := ⟨a, 0⟩

@[simp] theorem ofSign_sign (a : ZMod 2) : (ofSign a : CodeLoop θ).sign = a := (rfl)

@[simp] theorem ofSign_word (a : ZMod 2) : (ofSign a : CodeLoop θ).word = 0 := (rfl)

@[simp] theorem ofSign_zero : (ofSign 0 : CodeLoop θ) = 1 := (rfl)

/-- The nontrivial sign is the negative of the identity. -/
theorem ofSign_one : (ofSign 1 : CodeLoop θ) = -1 := by ext : 1 <;> simp

/-- The signs multiply by adding their exponents. -/
theorem ofSign_add (a b : ZMod 2) : (ofSign (a + b) : CodeLoop θ) = ofSign a * ofSign b := by
  ext : 1 <;> simp

/-- The two signs are distinct elements of the code loop. -/
theorem ofSign_injective : Function.Injective (ofSign : ZMod 2 → CodeLoop θ) :=
  fun _ _ h ↦ congrArg sign h

/-- Multiplying by a sign changes the sign and keeps the codeword. -/
theorem ofSign_mul (a : ZMod 2) (x : CodeLoop θ) : ofSign a * x = ⟨a + x.sign, x.word⟩ := by
  ext : 1 <;> simp

/-- The signs commute with every element of the code loop. -/
theorem ofSign_mul_comm (a : ZMod 2) (x : CodeLoop θ) : ofSign a * x = x * ofSign a := by
  ext : 1 <;> simp [add_comm]

/-- The signs associate with every two elements of the code loop. -/
theorem ofSign_mul_mul (a : ZMod 2) (x y : CodeLoop θ) :
    ofSign a * x * y = ofSign a * (x * y) := by
  ext : 1 <;> simp [add_assoc]

/-- Multiplying by a sign fixes an element of the code loop only if the sign is trivial. -/
@[simp]
theorem ofSign_mul_eq_self_iff {a : ZMod 2} {x : CodeLoop θ} : ofSign a * x = x ↔ a = 0 := by
  rw [ofSign_mul]
  exact ⟨fun h ↦ by simpa using congrArg sign h, fun h ↦ by ext : 1 <;> simp [h]⟩

/-- The signs of a code loop are their own inverses. -/
@[simp]
theorem inv_ofSign (a : ZMod 2) : (ofSign a : CodeLoop θ)⁻¹ = ofSign a := by
  ext : 1 <;> simp

/-- A sign moves out of the right factor of a product in the code loop. -/
theorem mul_ofSign_mul (a : ZMod 2) (x y : CodeLoop θ) :
    x * (ofSign a * y) = ofSign a * (x * y) := by
  ext : 1
  · simp only [mul_sign, mul_word, ofSign_sign, ofSign_word, zero_add, θ.apply_zero_left]
    grind
  · simp

/-- Two signs in front of an element of the code loop multiply by adding their exponents. -/
theorem ofSign_mul_ofSign_mul (a b : ZMod 2) (x : CodeLoop θ) :
    ofSign a * (ofSign b * x) = ofSign (a + b) * x := by
  rw [ofSign_add, ofSign_mul_mul]

/-- Two elements of the code loop lie above the same codeword exactly when they agree up to
sign. -/
theorem word_eq_word_iff {x y : CodeLoop θ} : x.word = y.word ↔ x = y ∨ x = -y := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
  obtain h' | h' : x.sign = y.sign ∨ x.sign = y.sign + 1 := by
    generalize x.sign = a; generalize y.sign = b; revert a b; decide
  · exact .inl (CodeLoop.ext h' h)
  · exact .inr (CodeLoop.ext h' h)

/-- The elements of the code loop above the zero codeword are the two signs `1` and `-1`. -/
theorem word_eq_zero_iff {x : CodeLoop θ} : x.word = 0 ↔ x = 1 ∨ x = -1 :=
  word_eq_word_iff (y := 1)

/-! ### Squares, commutators and associators -/

/-- **Squares in a code loop**: the square of an element above the codeword `d` is the sign
`(-1) ^ (|d| / 4)`. -/
theorem mul_self (x : CodeLoop θ) :
    x * x = ofSign ((hammingNorm (x.word : ι → ZMod 2) / 4 : ℕ) : ZMod 2) := by
  ext : 1
  · simp [θ.apply_self, CharTwo.add_self_eq_zero]
  · simp [ZModModule.add_self]

/-- **Commutators in a code loop**: elements above the codewords `d` and `e` commute up to the
sign `(-1) ^ (|d ∩ e| / 2)`. -/
theorem mul_eq_ofSign_mul_swap (x y : CodeLoop θ) :
    x * y = ofSign ((#{i | (x.word : ι → ZMod 2) i ≠ 0 ∧ (y.word : ι → ZMod 2) i ≠ 0} / 2 : ℕ) :
      ZMod 2) * (y * x) := by
  ext : 1
  · simp only [mul_sign, ofSign_sign, ofSign_word, mul_word, θ.apply_zero_left,
      ← θ.apply_add_apply_swap]
    grind
  · simp [add_comm]

/-- **Conjugation in a code loop**: conjugating an element above the codeword `e` by an element
above `d` multiplies it by the sign `(-1) ^ (|d ∩ e| / 2)`. -/
theorem mul_mul_inv_eq_ofSign_mul (x y : CodeLoop θ) :
    x * y * x⁻¹ =
      ofSign ((#{i | (x.word : ι → ZMod 2) i ≠ 0 ∧ (y.word : ι → ZMod 2) i ≠ 0} / 2 : ℕ) :
        ZMod 2) * y := by
  rw [mul_eq_ofSign_mul_swap x y, ofSign_mul_mul, CodeLoop.mul_inv_cancel_right]

/-- Conjugation in a code loop, by the inverse of an element: it multiplies an element above the
codeword `e` by the same sign `(-1) ^ (|d ∩ e| / 2)` as conjugation by the element itself. -/
theorem inv_mul_mul_eq_ofSign_mul (x y : CodeLoop θ) :
    x⁻¹ * y * x =
      ofSign ((#{i | (x.word : ι → ZMod 2) i ≠ 0 ∧ (y.word : ι → ZMod 2) i ≠ 0} / 2 : ℕ) :
        ZMod 2) * y := by
  simpa only [inv_inv, inv_word] using mul_mul_inv_eq_ofSign_mul x⁻¹ y

/-- Two elements of a code loop above the codewords `d` and `e` commute exactly when
`|d ∩ e| / 2` is even. -/
theorem mul_eq_mul_swap_iff {x y : CodeLoop θ} : x * y = y * x ↔
    ((#{i | (x.word : ι → ZMod 2) i ≠ 0 ∧ (y.word : ι → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) = 0 := by
  rw [mul_eq_ofSign_mul_swap x y, ofSign_mul_eq_self_iff]

/-- **Associators in a code loop**: elements above the codewords `d`, `e` and `f` associate up to
the sign `(-1) ^ |d ∩ e ∩ f|`, the exponent being written as the dot product of the
coordinatewise product of `d` and `e` with `f`. -/
theorem mul_mul_eq_ofSign_mul (x y z : CodeLoop θ) :
    x * y * z = ofSign ((x.word * y.word : ι → ZMod 2) ⬝ᵥ z.word) * (x * (y * z)) := by
  ext : 1
  · simp only [mul_sign, ofSign_sign, ofSign_word, mul_word, θ.apply_zero_left, ← θ.cocycle]
    grind
  · simp [add_assoc]

/-- Three elements of a code loop above the codewords `d`, `e` and `f` associate exactly when
`|d ∩ e ∩ f|` is even. -/
theorem mul_mul_eq_mul_mul_iff {x y z : CodeLoop θ} :
    x * y * z = x * (y * z) ↔ (x.word * y.word : ι → ZMod 2) ⬝ᵥ z.word = 0 := by
  rw [mul_mul_eq_ofSign_mul x y z, ofSign_mul_eq_self_iff]

/-! ### The Moufang identities -/

variable (x y z : CodeLoop θ)

/-- **The left alternative law** of a code loop. -/
theorem left_alternative : x * x * y = x * (x * y) := by
  ext : 1
  · simp only [mul_sign, mul_word, θ.apply_self_add, ZModModule.add_self, θ.apply_zero_left]
    grind
  · simp [add_assoc]

/-- **The right alternative law** of a code loop. -/
theorem right_alternative : x * y * y = x * (y * y) := by
  ext : 1
  · simp only [mul_sign, mul_word, θ.apply_add_self, ZModModule.add_self, θ.apply_zero_right]
    grind
  · simp [add_assoc]

/-- **The flexible law** of a code loop. -/
theorem flexible : x * y * x = x * (y * x) := by
  ext : 1
  · have h := θ.cocycle x.word y.word x.word
    rw [mul_dotProduct_left, θ.dotProduct_eq_zero] at h
    simp only [mul_sign, mul_word]
    grind
  · simp [add_assoc]

/-- The flexible law of a code loop for an element and its inverse: a conjugate needs no
brackets. -/
theorem flexible_inv : x * y * x⁻¹ = x * (y * x⁻¹) := by
  simp [mul_mul_eq_ofSign_mul x y, mul_dotProduct_left, θ.dotProduct_eq_zero]

/-- **The left Moufang identity** of a code loop: `(z * x * z) * y = z * (x * (z * y))`. -/
theorem moufang_left : z * x * z * y = z * (x * (z * y)) := by
  ext : 1
  · -- Two instances of the cocycle identity, whose associators agree because the parity of a
    -- triple intersection is additive in each word and vanishes on a repeated word.
    have h₁ := θ.cocycle z.word x.word (z.word + y.word)
    have h₂ := θ.cocycle (z.word + x.word) z.word y.word
    simp only [Submodule.coe_add, dotProduct_add, add_mul, add_dotProduct, mul_dotProduct_left,
      mul_self_dotProduct, θ.dotProduct_eq_zero, zero_add, mul_comm (x.word : ι → ZMod 2)]
      at h₁ h₂
    simp only [mul_sign, mul_word]
    grind
  · simp only [mul_word]; abel

/-- **The right Moufang identity** of a code loop: `x * (z * y * z) = ((x * z) * y) * z`. -/
theorem moufang_right : x * (z * y * z) = x * z * y * z := by
  -- Inversion reverses products, so this is the left Moufang identity of the inverses.
  rw [flexible]
  simpa only [CodeLoop.mul_inv_rev, inv_inv] using congrArg (·⁻¹) (moufang_left y⁻¹ x⁻¹ z⁻¹)

/-- **The middle Moufang identity** of a code loop: `(z * x) * (y * z) = (z * (x * y)) * z`. -/
theorem moufang_middle : z * x * (y * z) = z * (x * y) * z := by
  -- Write `x` as `x * z⁻¹ * z`, then apply the left and the right Moufang identities.
  have hx : x * z⁻¹ * z = x := CodeLoop.inv_mul_cancel_right x z
  calc z * x * (y * z) = z * (x * z⁻¹) * z * (y * z) := by rw [flexible z (x * z⁻¹), hx]
    _ = z * (x * z⁻¹ * (z * (y * z))) := moufang_left _ _ _
    _ = z * (x * y * z) := by rw [← flexible z y, moufang_right, hx]
    _ = z * (x * y) * z := (flexible _ _).symm

/-! ### Homomorphisms -/

/-- A homomorphism of code loops that preserves the identity preserves inverses. -/
@[simp]
protected theorem map_inv {κ : Type*} [Fintype κ] {D : LinearCode (ZMod 2) κ}
    {θ' : LoopFactorSet D} {F : Type*} [FunLike F (CodeLoop θ) (CodeLoop θ')]
    [MonoidHomClass F (CodeLoop θ) (CodeLoop θ')] (f : F) (x : CodeLoop θ) : f x⁻¹ = (f x)⁻¹ :=
  mul_right_cancel (b := f x) <| by simp [← map_mul]

end CodeLoop

end TauCeti.BinaryCode
