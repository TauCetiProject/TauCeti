/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Mathlib.LinearAlgebra.Dual.Defs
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

* `TauCeti.BinaryCode.associatorForm`: the trilinear form `(d, e, f) ↦ |d ∩ e ∩ f|` of a binary
  linear code, as a bilinear map from the code to its dual.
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

/-- The **associator form** of a binary linear code `C`: the trilinear form
`(d, e, f) ↦ |d ∩ e ∩ f|` on `C`, the parity of the number of coordinates in which three codewords
are all nonzero, as a bilinear map from `C` to its dual. It is the coboundary of every factor set
of `C` (`TauCeti.BinaryCode.LoopFactorSet.cocycle`), and so measures the failure of associativity
in the code loops of `C`. -/
def associatorForm (C : LinearCode (ZMod 2) ι) :
    C →ₗ[ZMod 2] C →ₗ[ZMod 2] Module.Dual (ZMod 2) C :=
  (((LinearMap.mul (ZMod 2) (ι → ZMod 2)).compr₂
    (dotProductBilin (ZMod 2) (ZMod 2))).domRestrict₁₂ C C).compr₂
      (LinearMap.lcomp (ZMod 2) (ZMod 2) C.subtype)

/-- The associator form is the dot product of the coordinatewise product of two codewords with
the third. -/
@[simp]
theorem associatorForm_apply (d e f : C) :
    associatorForm C d e f = (d * e : ι → ZMod 2) ⬝ᵥ f :=
  (rfl)

/-- The associator form is symmetric in its first two codewords. -/
theorem associatorForm_comm (d e : C) : associatorForm C d e = associatorForm C e d := by
  ext f
  rw [associatorForm_apply, associatorForm_apply, mul_comm]

/-- The associator form is symmetric in its last two codewords. -/
theorem associatorForm_apply_right_comm (d e f : C) :
    associatorForm C d e f = associatorForm C d f e := by
  simp only [associatorForm_apply, dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm _ _ _

/-- The associator form is symmetric in its first and last codewords. -/
theorem associatorForm_apply_swap (d e f : C) :
    associatorForm C d e f = associatorForm C f e d := by
  rw [associatorForm_apply_right_comm, associatorForm_comm, associatorForm_apply_right_comm]

/-- The associator form of a self-orthogonal code vanishes on a repeated codeword. -/
theorem associatorForm_self (hC : C.IsSelfOrthogonal) (d : C) : associatorForm C d d = 0 := by
  ext f
  rw [associatorForm_apply, mul_self_dotProduct, LinearMap.zero_apply]
  exact Submodule.isSelfOrthogonal_iff.mp hC d d.property f f.property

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
/-- A binary linear code with a factor set is doubly even. -/
theorem isDoublyEven : IsDoublyEven C := by
  refine isDoublyEven_iff.mpr fun x hx ↦ ?_
  -- The cocycle identity on three equal words makes the weight even,
  have key (d : C) : (d : ι → ZMod 2) ⬝ᵥ d = 0 := by
    have h := θ.cocycle d d d
    rw [mul_self_dotProduct, ZModModule.add_self, apply_zero_left, apply_zero_right] at h
    grind
  have h₁ : x ⬝ᵥ x = 0 := key ⟨x, hx⟩
  -- and the symmetrization on two equal words makes half the weight even.
  have h₂ : ((hammingNorm x / 2 : ℕ) : ZMod 2) = 0 := by
    simpa [hammingNorm, CharTwo.add_self_eq_zero] using
      (θ.apply_add_apply_swap ⟨x, hx⟩ ⟨x, hx⟩).symm
  rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff] at h₁
  rw [ZMod.natCast_eq_zero_iff] at h₂
  omega

include θ in
/-- Any two words of a code with a factor set are orthogonal. -/
theorem dotProduct_eq_zero (d e : C) : (d : ι → ZMod 2) ⬝ᵥ e = 0 :=
  Submodule.isSelfOrthogonal_iff.mp θ.isDoublyEven.isSelfOrthogonal d d.property e e.property

/-- A factor set is additive in its second variable along its first variable. This is the left
alternative law of the code loop. -/
theorem apply_self_add (d e : C) : θ d (d + e) = θ d d + θ d e := by
  have h := θ.cocycle d d e
  rw [mul_self_dotProduct, θ.dotProduct_eq_zero, ZModModule.add_self, apply_zero_left] at h
  grind

/-- A factor set is additive in its first variable along its second variable. This is the right
alternative law of the code loop. -/
theorem apply_add_self (d e : C) : θ (d + e) e = θ d e + θ e e := by
  have h := θ.cocycle d e e
  rw [mul_dotProduct_right, θ.dotProduct_eq_zero, ZModModule.add_self, apply_zero_right] at h
  grind

/-- The symmetrization of a factor set, which gives the commutators of the code loop, is additive
in each variable up to the associator form. -/
theorem apply_add_add_apply_add_swap (d e f : C) :
    θ (d + e) f + θ f (d + e) =
      θ d f + θ f d + (θ e f + θ f e) + associatorForm C d e f := by
  have h₁ := θ.cocycle d e f
  have h₂ := θ.cocycle d f e
  have h₃ := θ.cocycle f d e
  -- The three right-hand sides are the same value of the associator form.
  rw [← associatorForm_apply] at h₁ h₂ h₃
  rw [← associatorForm_apply_right_comm, add_comm f e] at h₂
  rw [associatorForm_comm, ← associatorForm_apply_right_comm, add_comm f d] at h₃
  grind

end LoopFactorSet

/-- **Every doubly even binary code has a factor set** (Griess). -/
theorem IsDoublyEven.nonempty_loopFactorSet (hC : IsDoublyEven C) :
    Nonempty (LoopFactorSet C) := by
  -- A quarter of the weight is a function of degree three on the code. It is the diagonal of a
  -- function of two codewords that is linear in the second, whose symmetrization and coboundary
  -- are its two polarizations: half the size of the intersection of two supports, and the
  -- trilinear form `(d, e, f) ↦ |d ∩ e ∩ f| mod 2` on the code.
  obtain ⟨θ, hadd, hself, hswap⟩ := exists_map_add_eq_and_apply_self_eq
    (fun d : C ↦ ((hammingNorm (d : ι → ZMod 2) / 4 : ℕ) : ZMod 2)) (associatorForm C)
    fun d e f ↦ by
      rw [associatorForm_apply]
      exact hC.mul_dotProduct_eq_sum_hammingNorm_div_four d.property e.property f.property
  refine ⟨⟨fun d e ↦ θ d e, hself, fun d e ↦ ?_, fun d e f ↦ ?_⟩⟩
  · rw [hswap, Submodule.coe_add, hC.natCast_hammingNorm_add_div_four d.property e.property]
    exact (by decide : ∀ a b k : ZMod 2, a + b + k + a + b = k) _ _ _
  · simp only [hadd, map_add, LinearMap.add_apply, associatorForm_apply]
    exact (by decide : ∀ a b c t : ZMod 2, a + (b + c + t) + c + (a + b) = t) _ _ _ _

/-- A binary linear code has a factor set if and only if it is doubly even. -/
theorem nonempty_loopFactorSet_iff : Nonempty (LoopFactorSet C) ↔ IsDoublyEven C :=
  ⟨fun ⟨θ⟩ ↦ θ.isDoublyEven, IsDoublyEven.nonempty_loopFactorSet⟩

end TauCeti.BinaryCode
