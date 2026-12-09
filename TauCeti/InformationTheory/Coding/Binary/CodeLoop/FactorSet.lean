/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
import Mathlib.Algebra.Module.ZMod
import TauCeti.LinearAlgebra.QuadraticForm.CubicDiagonal

/-!
# Factor sets of code loops

Let `C` be a binary linear code. Griess's *code loop* of `C` is a loop structure on `𝔽₂ × C` with
product `(a, d)(b, e) = (a + b + θ(d, e), d + e)`, where the *factor set* `θ : C → C → 𝔽₂`
records the three invariants of the loop in terms of the weights of the code:

* `θ(d, d) = |d| / 4`, the square of an element above `d`;
* `θ(d, e) + θ(e, d) = |d ∩ e| / 2`, the commutator of elements above `d` and `e`;
* `θ(d, e) + θ(d + e, f) + θ(e, f) + θ(d, e + f) = |d ∩ e ∩ f|`, their associator.

This file defines such factor sets and proves that they exist exactly for doubly even codes. A
factor set forces the code to be doubly even, and for a doubly even code a quarter of the weight
is a function of degree three on `C` whose polarizations are the other two invariants, so that
`TauCeti.exists_map_add_eq_and_apply_self_eq` produces a factor set that is moreover linear in
its second variable.

## Main definitions

* `TauCeti.BinaryCode.LoopFactorSet`: the factor sets of a binary linear code.

## Main results

* `TauCeti.BinaryCode.LoopFactorSet.isDoublyEven`: a code with a factor set is doubly even.
* `TauCeti.BinaryCode.LoopFactorSet.apply_self_add`,
  `TauCeti.BinaryCode.LoopFactorSet.apply_add_self`: the two identities behind the alternative
  laws of the code loop.
* `TauCeti.BinaryCode.IsDoublyEven.nonempty_loopFactorSet`,
  `TauCeti.BinaryCode.nonempty_loopFactorSet_iff`: a binary linear code has a factor set if and
  only if it is doubly even.

## References

* R. L. Griess, *Code loops*, J. Algebra 100 (1986), 224–234.
* T. Hsu, *Explicit constructions of code loops as centrally twisted products*, Math. Proc.
  Cambridge Philos. Soc. 128 (2000), 223–232.
-/

public section

namespace TauCeti.BinaryCode

open Finset Matrix

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

/-- A *factor set* of a binary linear code `C`, in the sense of Griess: a function
`θ : C → C → 𝔽₂` whose diagonal is a quarter of the weight, whose symmetrization is half the size
of the intersection of two supports, and whose coboundary is the parity of the intersection of
three supports. It is the cocycle defining the code loop of `C`. -/
structure LoopFactorSet (C : LinearCode (ZMod 2) ι) where
  /-- The underlying function of a factor set. -/
  toFun : C → C → ZMod 2
  /-- The diagonal of a factor set is a quarter of the weight. Use
  `TauCeti.BinaryCode.LoopFactorSet.apply_self` instead. -/
  apply_self' (d : C) : toFun d d = ((hammingNorm (d : ι → ZMod 2) / 4 : ℕ) : ZMod 2)
  /-- The symmetrization of a factor set is half the size of the intersection of the supports.
  Use `TauCeti.BinaryCode.LoopFactorSet.apply_add_apply_swap` instead. -/
  apply_add_apply_swap' (d e : C) : toFun d e + toFun e d =
    ((#{i | (d : ι → ZMod 2) i ≠ 0 ∧ (e : ι → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2)
  /-- The coboundary of a factor set is the parity of the intersection of the three supports.
  Use `TauCeti.BinaryCode.LoopFactorSet.cocycle` instead. -/
  cocycle' (d e f : C) : toFun d e + toFun (d + e) f + toFun e f + toFun d (e + f) =
    (d * e : ι → ZMod 2) ⬝ᵥ f

/-- The dot product of the coordinatewise product of two binary words with the first of them is
the dot product of the two words. -/
private theorem mul_dotProduct_left (x y : ι → ZMod 2) : (x * y) ⬝ᵥ x = x ⬝ᵥ y :=
  sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * b * a = a * b) (x i) (y i)

/-- The dot product of the coordinatewise product of two binary words with the second of them is
the dot product of the two words. -/
private theorem mul_dotProduct_right (x y : ι → ZMod 2) : (x * y) ⬝ᵥ y = x ⬝ᵥ y :=
  sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * b * b = a * b) (x i) (y i)

/-- The dot product of the coordinatewise square of a binary word with a second word is the dot
product of the two words. -/
private theorem mul_self_dotProduct (x y : ι → ZMod 2) : (x * x) ⬝ᵥ y = x ⬝ᵥ y :=
  sum_congr rfl fun i _ ↦ (by decide : ∀ a b : ZMod 2, a * a * b = a * b) (x i) (y i)

namespace LoopFactorSet

instance instFunLike : FunLike (LoopFactorSet C) C (C → ZMod 2) where
  coe := toFun
  coe_injective := by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl; rfl

@[simp]
theorem coe_mk (f : C → C → ZMod 2) (h₁ h₂ h₃) : ⇑(mk f h₁ h₂ h₃ : LoopFactorSet C) = f := rfl

@[ext]
theorem ext {θ θ' : LoopFactorSet C} (h : ∀ d e, θ d e = θ' d e) : θ = θ' :=
  DFunLike.ext _ _ fun d ↦ funext (h d)

variable (θ : LoopFactorSet C)

/-- The diagonal of a factor set is a quarter of the weight. -/
theorem apply_self (d : C) : θ d d = ((hammingNorm (d : ι → ZMod 2) / 4 : ℕ) : ZMod 2) :=
  θ.apply_self' d

/-- The symmetrization of a factor set is half the size of the intersection of the supports. -/
theorem apply_add_apply_swap (d e : C) : θ d e + θ e d =
    ((#{i | (d : ι → ZMod 2) i ≠ 0 ∧ (e : ι → ZMod 2) i ≠ 0} / 2 : ℕ) : ZMod 2) :=
  θ.apply_add_apply_swap' d e

/-- The coboundary of a factor set is the parity of the intersection of the three supports,
written as the dot product of the coordinatewise product of two words with the third. -/
theorem cocycle (d e f : C) : θ d e + θ (d + e) f + θ e f + θ d (e + f) =
    (d * e : ι → ZMod 2) ⬝ᵥ f :=
  θ.cocycle' d e f

/-- A factor set is normalized in its first variable. -/
@[simp]
theorem apply_zero_left (e : C) : θ 0 e = 0 := by
  have h := θ.cocycle 0 0 e
  have h₀ : θ 0 0 = 0 := by simp [apply_self]
  simp only [add_zero, zero_add, Submodule.coe_zero, mul_zero, zero_dotProduct, h₀] at h
  grind

/-- A factor set is normalized in its second variable. -/
@[simp]
theorem apply_zero_right (d : C) : θ d 0 = 0 := by
  have h := θ.cocycle d 0 0
  have h₀ : θ 0 0 = 0 := by simp [apply_self]
  simp only [add_zero, Submodule.coe_zero, mul_zero, zero_dotProduct, h₀] at h
  grind

include θ in
/-- Any two words of a code with a factor set are orthogonal: the cocycle identity makes the
parity of the intersection of three supports a coboundary, and summing it over the three ways of
repeating one of two words leaves the parity of the intersection of their supports. -/
theorem dotProduct_eq_zero (d e : C) : (d : ι → ZMod 2) ⬝ᵥ e = 0 := by
  have h₁ := θ.cocycle d e d
  have h₂ := θ.cocycle e d d
  have h₃ := θ.cocycle d d e
  rw [mul_dotProduct_left] at h₁
  rw [mul_dotProduct_right, dotProduct_comm] at h₂
  rw [mul_self_dotProduct] at h₃
  simp only [ZModModule.add_self, apply_zero_left, apply_zero_right, add_comm e d] at h₁ h₂ h₃
  grind

include θ in
/-- A binary linear code with a factor set is doubly even. -/
theorem isDoublyEven : IsDoublyEven C := by
  refine isDoublyEven_iff.mpr fun x hx ↦ ?_
  have h₁ : x ⬝ᵥ x = 0 := θ.dotProduct_eq_zero ⟨x, hx⟩ ⟨x, hx⟩
  have h₂ : ((hammingNorm x / 2 : ℕ) : ZMod 2) = 0 := by
    simpa [hammingNorm, CharTwo.add_self_eq_zero] using
      (θ.apply_add_apply_swap ⟨x, hx⟩ ⟨x, hx⟩).symm
  rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at h₁
  rw [ZMod.natCast_eq_zero_iff] at h₂
  omega

include θ in
/-- The parity of the intersection of three supports vanishes when the third word is the
first. -/
theorem mul_dotProduct_self_left (d e : C) : (d * e : ι → ZMod 2) ⬝ᵥ d = 0 := by
  rw [mul_dotProduct_left, θ.dotProduct_eq_zero]

include θ in
/-- The parity of the intersection of three supports vanishes when the third word is the
second. -/
theorem mul_dotProduct_self_right (d e : C) : (d * e : ι → ZMod 2) ⬝ᵥ e = 0 := by
  rw [mul_dotProduct_right, θ.dotProduct_eq_zero]

include θ in
/-- The parity of the intersection of three supports vanishes when the first two words agree. -/
theorem mul_self_dotProduct (d e : C) : (d * d : ι → ZMod 2) ⬝ᵥ e = 0 := by
  rw [BinaryCode.mul_self_dotProduct, θ.dotProduct_eq_zero]

/-- A factor set is additive in its second variable along its first variable. This is the left
alternative law of the code loop. -/
theorem apply_self_add (d e : C) : θ d (d + e) = θ d d + θ d e := by
  have h := θ.cocycle d d e
  rw [θ.mul_self_dotProduct, ZModModule.add_self, apply_zero_left] at h
  grind

/-- A factor set is additive in its first variable along its second variable. This is the right
alternative law of the code loop. -/
theorem apply_add_self (d e : C) : θ (d + e) e = θ d e + θ e e := by
  have h := θ.cocycle d e e
  rw [θ.mul_dotProduct_self_right, ZModModule.add_self, apply_zero_right] at h
  grind

end LoopFactorSet

/-- In a doubly even code a quarter of the weight is a quadratic function modulo two, whose polar
form is half the size of the intersection of the supports. -/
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

/-- **Every doubly even binary code has a factor set** (Griess). A quarter of the weight is a
function of degree three on the code, and it is the diagonal of a function of two codewords that
is linear in the second, whose symmetrization and coboundary are its two polarizations. -/
theorem IsDoublyEven.nonempty_loopFactorSet (hC : IsDoublyEven C) :
    Nonempty (LoopFactorSet C) := by
  -- The trilinear form `(d, e, f) ↦ |d ∩ e ∩ f| mod 2` on the code.
  let T : C →ₗ[ZMod 2] C →ₗ[ZMod 2] C →ₗ[ZMod 2] ZMod 2 :=
    (((LinearMap.mul (ZMod 2) (ι → ZMod 2)).compr₂
      (dotProductBilin (ZMod 2) (ZMod 2))).domRestrict₁₂ C C).compr₂
        (LinearMap.lcomp (ZMod 2) (ZMod 2) C.subtype)
  have hT (d e f : C) : T d e f = (d * e : ι → ZMod 2) ⬝ᵥ f := rfl
  obtain ⟨θ, hadd, hself, hswap⟩ := exists_map_add_eq_and_apply_self_eq
    (fun d : C ↦ ((hammingNorm (d : ι → ZMod 2) / 4 : ℕ) : ZMod 2)) T fun d e f ↦ by
      rw [hT]
      exact hC.mul_dotProduct_eq_sum_hammingNorm_div_four d.property e.property f.property
  refine ⟨⟨fun d e ↦ θ d e, hself, fun d e ↦ ?_, fun d e f ↦ ?_⟩⟩
  · rw [hswap, Submodule.coe_add, hC.natCast_hammingNorm_add_div_four d.property e.property]
    exact (by decide : ∀ a b k : ZMod 2, a + b + k + a + b = k) _ _ _
  · simp only [hadd, map_add, LinearMap.add_apply, hT]
    exact (by decide : ∀ a b c t : ZMod 2, a + (b + c + t) + c + (a + b) = t) _ _ _ _

/-- A binary linear code has a factor set if and only if it is doubly even. -/
theorem nonempty_loopFactorSet_iff : Nonempty (LoopFactorSet C) ↔ IsDoublyEven C :=
  ⟨fun ⟨θ⟩ ↦ θ.isDoublyEven, IsDoublyEven.nonempty_loopFactorSet⟩

end TauCeti.BinaryCode
