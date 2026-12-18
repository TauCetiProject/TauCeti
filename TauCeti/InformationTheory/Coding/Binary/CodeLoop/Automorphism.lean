/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.Uniqueness
public import TauCeti.InformationTheory.Coding.Equivalence
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index

/-!
# Automorphisms of code loops

A code loop is determined by the weights of its code modulo eight: the squares, commutators and
associators of the loop are a quarter of the weight and its two polarizations. So an additive
isomorphism between two doubly even codes that preserves weights modulo eight lifts to an
isomorphism of their code loops. This file proves that, and describes the lifts.

* The lifts of the identity of a code `C` are the *diagonal automorphisms* of its code loop: a
  linear form `χ` on `C` multiplies the elements above the codeword `d` by the sign
  `(-1) ^ χ(d)`.
* A coordinate permutation that preserves `C` preserves weights, so it lifts. Following Conway,
  an automorphism of the code loop is *standard* when it lies above a coordinate permutation; the
  standard automorphisms, taken with the permutations they lie above, form a group that is an
  extension of the permutation automorphism group of `C` by the dual of `C`.

For the extended binary Golay code this is the group `2 ^ 12 . M₂₄` of standard automorphisms of
the Parker loop, from which Conway builds the subgroup `2 ^ {2 + 11 + 22} . (M₂₄ × S₃)` of the
Monster.

## Main definitions

* `TauCeti.BinaryCode.LoopFactorSet.comap`: the pullback of a factor set along an additive map
  that preserves weights modulo eight.
* `TauCeti.BinaryCode.CodeLoop.comapEquiv`: the isomorphism between the code loops of a factor set
  and of its pullback along an additive isomorphism.
* `TauCeti.BinaryCode.CodeLoop.diagonalAut`: the diagonal automorphisms of a code loop.
* `TauCeti.BinaryCode.CodeLoop.standardAut`: the group of standard automorphisms of a code loop,
  with its projections `TauCeti.BinaryCode.CodeLoop.standardAutToMulAut` to the automorphisms of
  the loop and `TauCeti.BinaryCode.CodeLoop.standardAutToPermutationAut` to the permutation
  automorphism group of the code, and the inclusion
  `TauCeti.BinaryCode.CodeLoop.diagonalStandardAut` of the diagonal automorphisms.

## Main results

* `TauCeti.BinaryCode.associatorForm_smul_smul_apply`: the associator form of a code is invariant
  under the coordinate permutations preserving the code.
* `TauCeti.BinaryCode.CodeLoop.exists_mulEquiv_forall_word_eq_apply`: an additive isomorphism of
  codes that preserves weights modulo eight lifts to an isomorphism of their code loops.
* `TauCeti.BinaryCode.CodeLoop.mem_range_diagonalAut_iff`: the automorphisms of a code loop above
  the identity of the code are exactly the diagonal automorphisms.
* `TauCeti.BinaryCode.CodeLoop.standardAutToPermutationAut_surjective`,
  `TauCeti.BinaryCode.CodeLoop.range_diagonalStandardAut`,
  `TauCeti.BinaryCode.CodeLoop.diagonalStandardAut_injective`: the standard automorphisms are an
  extension of the permutation automorphism group of the code by the dual of the code.
* `TauCeti.BinaryCode.CodeLoop.sign_apply_of_apply_ofSign`,
  `TauCeti.BinaryCode.CodeLoop.sign_apply_add_of_apply_ofSign`: the signs of the images under a
  multiplicative map of code loops that fixes the signs, and their additivity in the codeword up
  to the two factor sets.
* `TauCeti.BinaryCode.CodeLoop.sign_standardAut_apply_add`: that additivity for a standard
  automorphism.
* `TauCeti.BinaryCode.CodeLoop.apply_neg_one_of_mem_range_standardAutToMulAut`,
  `TauCeti.BinaryCode.CodeLoop.apply_eq_or_eq_neg_of_mem_range_standardAutToMulAut`: the
  automorphisms of the loop underlying the standard automorphisms fix `-1` and carry an element
  above the all-ones word to itself or to its negative.
* `TauCeti.BinaryCode.CodeLoop.natCard_standardAut`: the number of standard automorphisms.
* `TauCeti.BinaryCode.CodeLoop.standardAutToMulAut_injective`: a standard automorphism is
  determined by its automorphism of the loop when the permutation automorphisms of the code act
  faithfully on the codewords.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540, for the standard and diagonal automorphisms of the Parker loop.
* R. L. Griess, *Code loops*, J. Algebra 100 (1986), 224–234, for code loops of general doubly
  even codes and their dependence on the weights of the code only.
-/

public section

namespace TauCeti.BinaryCode

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C : LinearCode (ZMod 2) ι}
  {D : LinearCode (ZMod 2) κ}

/-! ### The associator form and coordinate permutations -/

/-- **The associator form is invariant under the coordinate permutations preserving the code**:
for such a permutation `e`, the codewords `e • d`, `e • d'` and `f` meet in as many coordinates
as `d`, `d'` and `e⁻¹ • f`. -/
theorem associatorForm_smul_smul_apply (e : permutationAut C) (d d' f : C) :
    associatorForm C (e • d) (e • d') f = associatorForm C d d' (e⁻¹ • f) := by
  obtain ⟨σ, hσ⟩ := mem_permutationGroup.mp (permutationAut_le_permutationGroup e.property)
  obtain ⟨g, rfl⟩ : ∃ g : C, f = e • g := ⟨e⁻¹ • f, (smul_inv_smul e f).symm⟩
  simp only [inv_smul_smul, associatorForm_apply, coe_smul_permutationAut, ← hσ,
    LinearEquiv.funCongrLeft_apply, dotProduct, Pi.mul_apply, LinearMap.funLeft_apply]
  exact Equiv.sum_comp σ.symm fun i ↦
    (d : ι → ZMod 2) i * (d' : ι → ZMod 2) i * (g : ι → ZMod 2) i

/-! ### Pulling back factor sets -/

namespace LoopFactorSet

/-- The pullback of a factor set of a binary linear code `D` along an additive map `g : C → D`
that preserves weights modulo eight: `(d, e) ↦ θ(g(d), g(e))`. It is a factor set of `C` because
the three invariants of a factor set are a quarter of the weight and its polarizations. -/
def comap (θ : LoopFactorSet D) (g : C →+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8]) :
    LoopFactorSet C :=
  -- The map preserves a quarter of the weight modulo two, and its domain is doubly even.
  have hq (d : C) : ((hammingNorm (g d : κ → ZMod 2) / 4 : ℕ) : ZMod 2) =
      ((hammingNorm (d : ι → ZMod 2) / 4 : ℕ) : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by have := hg d; unfold Nat.ModEq at this; omega)
  have hC : IsDoublyEven C := isDoublyEven_iff.mpr fun x hx ↦ by
    have h₁ : hammingNorm (g ⟨x, hx⟩ : κ → ZMod 2) ≡ hammingNorm x [MOD 8] := hg ⟨x, hx⟩
    have h₂ := isDoublyEven_iff.mp θ.isDoublyEven _ (g ⟨x, hx⟩).property
    unfold Nat.ModEq at h₁
    omega
  { toFun d e := θ (g d) (g e)
    apply_self' d := by rw [θ.apply_self, hq]
    apply_add_apply_swap' d e := by
      have h₁ := θ.isDoublyEven.natCast_hammingNorm_add_div_four (g d).property (g e).property
      have h₂ := hC.natCast_hammingNorm_add_div_four d.property e.property
      rw [← Submodule.coe_add, ← map_add, hq, hq, hq, Submodule.coe_add] at h₁
      rw [θ.apply_add_apply_swap]
      exact add_left_cancel (h₁.symm.trans h₂)
    cocycle' d e f := by
      rw [map_add g d e, map_add g e f, θ.cocycle,
        θ.isDoublyEven.mul_dotProduct_eq_sum_hammingNorm_div_four (g d).property (g e).property
          (g f).property,
        hC.mul_dotProduct_eq_sum_hammingNorm_div_four d.property e.property f.property]
      simp only [← Submodule.coe_add, ← map_add, hq] }

@[simp]
theorem comap_apply (θ : LoopFactorSet D) (g : C →+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8])
    (d e : C) : θ.comap g hg d e = θ (g d) (g e) :=
  (rfl)

end LoopFactorSet

namespace CodeLoop

/-- The isomorphism from the code loop of the pullback of a factor set along an additive
isomorphism `g` of codes to the code loop of the factor set itself: it keeps the sign and applies
`g` to the codeword. -/
def comapEquiv (θ : LoopFactorSet D) (g : C ≃+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8]) :
    CodeLoop (θ.comap (g : C →+ D) hg) ≃* CodeLoop θ where
  toFun x := ⟨x.sign, g x.word⟩
  invFun x := ⟨x.sign, g.symm x.word⟩
  left_inv x := by ext : 1 <;> simp
  right_inv x := by ext : 1 <;> simp
  map_mul' x y := by ext : 1 <;> simp

@[simp]
theorem comapEquiv_apply (θ : LoopFactorSet D) (g : C ≃+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8])
    (x : CodeLoop (θ.comap (g : C →+ D) hg)) : comapEquiv θ g hg x = ⟨x.sign, g x.word⟩ :=
  (rfl)

@[simp]
theorem comapEquiv_symm_apply (θ : LoopFactorSet D) (g : C ≃+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8])
    (x : CodeLoop θ) : (comapEquiv θ g hg).symm x = ⟨x.sign, g.symm x.word⟩ :=
  (rfl)

/-- **Isomorphisms of codes that preserve weights modulo eight lift to the code loops**: for
factor sets `θ` of `C` and `θ'` of `D` and an additive isomorphism `g : C ≃+ D` preserving
weights modulo eight, there is an isomorphism of the code loops that carries the elements above a
codeword `d` to the elements above `g(d)`. -/
theorem exists_mulEquiv_forall_word_eq_apply (θ : LoopFactorSet C) (θ' : LoopFactorSet D)
    (g : C ≃+ D)
    (hg : ∀ d : C, hammingNorm (g d : κ → ZMod 2) ≡ hammingNorm (d : ι → ZMod 2) [MOD 8]) :
    ∃ f : CodeLoop θ ≃* CodeLoop θ', ∀ x, (f x).word = g x.word := by
  obtain ⟨f, hf⟩ := exists_mulEquiv_forall_word_eq θ (θ'.comap (g : C →+ D) hg)
  exact ⟨f.trans (comapEquiv θ' g hg), fun x ↦ by simp [hf]⟩

/-- An isomorphism of code loops that carries the sign `-1` to an element above the zero codeword
fixes the signs. -/
theorem apply_ofSign_of_word_eq_zero {θ : LoopFactorSet C} {θ' : LoopFactorSet D}
    (f : CodeLoop θ ≃* CodeLoop θ') (hf : (f (ofSign 1)).word = 0) (a : ZMod 2) :
    f (ofSign a) = ofSign a := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
  · rw [ofSign_zero, ofSign_zero, map_one]
  · -- The image of `-1` is a sign, and it is not `1` because `f` is injective.
    have hne : (f (ofSign 1)).sign ≠ 0 := fun h0 ↦ by
      have h1 : f (ofSign 1) = f 1 := by
        rw [map_one]
        exact CodeLoop.ext (by rw [h0, one_sign]) (by rw [hf, one_word])
      exact one_ne_zero (ofSign_injective (θ := θ) ((f.injective h1).trans ofSign_zero.symm))
    refine CodeLoop.ext ?_ (by rw [hf, ofSign_word])
    rw [ofSign_sign]
    generalize (f (ofSign 1)).sign = b at hne
    revert b
    decide

/-- A multiplicative map of code loops that fixes `-1` commutes with negation. -/
theorem apply_neg_of_apply_neg_one {θ : LoopFactorSet C} {θ' : LoopFactorSet D} {F : Type*}
    [FunLike F (CodeLoop θ) (CodeLoop θ')] [MulHomClass F (CodeLoop θ) (CodeLoop θ')] (f : F)
    (hf : f (-1) = -1) (x : CodeLoop θ) : f (-x) = -f x := by
  rw [← neg_one_mul, map_mul, hf, neg_one_mul]

/-- A multiplicative map of code loops that fixes the signs changes the sign of an element by the
sign of the image of the element of sign zero above the same codeword. -/
theorem sign_apply_of_apply_ofSign {θ : LoopFactorSet C} {θ' : LoopFactorSet D} {F : Type*}
    [FunLike F (CodeLoop θ) (CodeLoop θ')] [MulHomClass F (CodeLoop θ) (CodeLoop θ')] (f : F)
    (hf : ∀ a, f (ofSign a) = ofSign a) (x : CodeLoop θ) :
    (f x).sign = x.sign + (f ⟨0, x.word⟩).sign := by
  have hx : x = ofSign x.sign * ⟨0, x.word⟩ := by rw [ofSign_mul, add_zero]
  simpa [hf] using congrArg (fun y ↦ (f y).sign) hx

/-- The signs of the images of the elements of sign zero under a multiplicative map `f` of code
loops that fixes the signs are additive in the codeword up to the two factor sets: the sign above
`d + e` is the sum of the signs above `d` and `e`, of `θ(d, e)` and of the value of `θ'` at the
codewords below the images of the elements of sign zero above `d` and `e`. -/
theorem sign_apply_add_of_apply_ofSign {θ : LoopFactorSet C} {θ' : LoopFactorSet D} {F : Type*}
    [FunLike F (CodeLoop θ) (CodeLoop θ')] [MulHomClass F (CodeLoop θ) (CodeLoop θ')] (f : F)
    (hf : ∀ a, f (ofSign a) = ofSign a) (d e : C) :
    (f ⟨0, d + e⟩).sign = (f ⟨0, d⟩).sign + (f ⟨0, e⟩).sign + θ d e +
      θ' (f ⟨0, d⟩).word (f ⟨0, e⟩).word := by
  have h := congrArg sign (map_mul f ⟨0, d⟩ ⟨0, e⟩)
  simp only [sign_apply_of_apply_ofSign f hf (_ * _), mul_sign, mul_word, zero_add] at h
  grind

/-! ### Diagonal automorphisms -/

variable {θ : LoopFactorSet C}

/-- The **diagonal automorphisms** of a code loop: the linear form `χ` on the code multiplies the
elements above the codeword `d` by the sign `(-1) ^ χ(d)`. -/
def diagonalAut (θ : LoopFactorSet C) :
    Multiplicative (Module.Dual (ZMod 2) C) →* MulAut (CodeLoop θ) where
  toFun χ := rescaleEquiv χ.toAdd fun d e ↦ by
    rw [map_add, CharTwo.add_self_eq_zero, add_zero]
  map_one' := by ext x : 2 <;> simp
  map_mul' χ ψ := by ext x : 2 <;> simp [add_assoc, add_comm (χ.toAdd x.word)]

@[simp]
theorem diagonalAut_apply (χ : Multiplicative (Module.Dual (ZMod 2) C)) (x : CodeLoop θ) :
    diagonalAut θ χ x = ⟨x.sign + χ.toAdd x.word, x.word⟩ :=
  rescaleEquiv_apply _ _ x

/-- A diagonal automorphism multiplies an element above the codeword `d` by the sign
`(-1) ^ χ(d)`. -/
theorem diagonalAut_apply_eq_ofSign_mul (χ : Multiplicative (Module.Dual (ZMod 2) C))
    (x : CodeLoop θ) : diagonalAut θ χ x = ofSign (χ.toAdd x.word) * x := by
  rw [ofSign_mul, diagonalAut_apply, add_comm]

/-- A diagonal automorphism fixes the codeword below an element of the code loop. -/
theorem word_diagonalAut_apply (χ : Multiplicative (Module.Dual (ZMod 2) C)) (x : CodeLoop θ) :
    (diagonalAut θ χ x).word = x.word := by
  rw [diagonalAut_apply]

/-- Distinct linear forms give distinct diagonal automorphisms. -/
theorem diagonalAut_injective : Function.Injective (diagonalAut θ) := fun χ ψ h ↦ by
  refine Multiplicative.toAdd.injective (LinearMap.ext fun d ↦ ?_)
  simpa using congrArg sign (DFunLike.congr_fun h ⟨0, d⟩)

/-- **The automorphisms of a code loop above the identity of the code are the diagonal
automorphisms.** -/
theorem mem_range_diagonalAut_iff {f : MulAut (CodeLoop θ)} :
    f ∈ (diagonalAut θ).range ↔ ∀ x, (f x).word = x.word := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ x
    rw [diagonalAut_apply]
  -- An automorphism above the identity fixes the two signs,
  have hsign (a : ZMod 2) : f (ofSign a) = ofSign a :=
    apply_ofSign_of_word_eq_zero f (by rw [hf, ofSign_word]) a
  -- so it is determined by the signs `φ` of the images of the elements of sign zero.
  have hsplit (x : CodeLoop θ) :
      f x = ⟨x.sign + (f ⟨0, x.word⟩).sign, x.word⟩ :=
    CodeLoop.ext (sign_apply_of_apply_ofSign f hsign x) (hf x)
  -- These signs are additive in the codeword, because `f` preserves products.
  have hadd (d e : C) : (f ⟨0, d + e⟩).sign = (f ⟨0, d⟩).sign + (f ⟨0, e⟩).sign := by
    rw [sign_apply_add_of_apply_ofSign f hsign, hf, hf, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  refine ⟨Multiplicative.ofAdd (AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (fun d ↦ (f ⟨0, d⟩).sign) hadd)), MulEquiv.ext fun x ↦ ?_⟩
  rw [hsplit x, diagonalAut_apply, toAdd_ofAdd, AddMonoidHom.coe_toZModLinearMap,
    AddMonoidHom.mk'_apply]

/-! ### Standard automorphisms -/

/-- The group of **standard automorphisms** of a code loop, in the sense of Conway: the pairs of
an automorphism `f` of the loop and a coordinate permutation `e` preserving the code such that
`f` carries the elements above a codeword `d` to the elements above `e • d`. -/
def standardAut (θ : LoopFactorSet C) : Subgroup (MulAut (CodeLoop θ) × permutationAut C) where
  carrier := {p | ∀ x, (p.1 x).word = p.2 • x.word}
  one_mem' x := by simp
  mul_mem' {p q} hp hq x := by
    rw [Prod.fst_mul, Prod.snd_mul, MulAut.mul_apply, mul_smul]
    exact (hp _).trans (congrArg _ (hq x))
  inv_mem' {p} hp x := by
    rw [Prod.fst_inv, Prod.snd_inv, eq_inv_smul_iff, ← hp, MulAut.apply_inv_self]

@[simp]
theorem mem_standardAut_iff {p : MulAut (CodeLoop θ) × permutationAut C} :
    p ∈ standardAut θ ↔ ∀ x, (p.1 x).word = p.2 • x.word :=
  Iff.rfl

/-- The automorphism of the code loop underlying a standard automorphism. -/
def standardAutToMulAut (θ : LoopFactorSet C) : standardAut θ →* MulAut (CodeLoop θ) :=
  (MonoidHom.fst _ _).comp (standardAut θ).subtype

@[simp]
theorem standardAutToMulAut_apply (p : standardAut θ) : standardAutToMulAut θ p = p.val.1 :=
  (rfl)

/-- The coordinate permutation that a standard automorphism of a code loop lies above. -/
def standardAutToPermutationAut (θ : LoopFactorSet C) : standardAut θ →* permutationAut C :=
  (MonoidHom.snd _ _).comp (standardAut θ).subtype

@[simp]
theorem standardAutToPermutationAut_apply (p : standardAut θ) :
    standardAutToPermutationAut θ p = p.val.2 :=
  (rfl)

/-- A standard automorphism carries the elements above a codeword `d` to the elements above the
image of `d` under its coordinate permutation. -/
@[simp]
theorem word_standardAut_apply (p : standardAut θ) (x : CodeLoop θ) :
    (p.val.1 x).word = p.val.2 • x.word :=
  p.property x

/-- A standard automorphism of a code loop fixes the signs. -/
@[simp]
theorem standardAut_apply_ofSign (p : standardAut θ) (a : ZMod 2) :
    p.val.1 (ofSign a) = ofSign a :=
  apply_ofSign_of_word_eq_zero _ (by rw [p.property, ofSign_word, smul_zero]) a

/-- An automorphism of a code loop that underlies a standard automorphism fixes the sign `-1`. -/
theorem apply_neg_one_of_mem_range_standardAutToMulAut {f : MulAut (CodeLoop θ)}
    (hf : f ∈ (standardAutToMulAut θ).range) : f (-1) = -1 := by
  obtain ⟨p, rfl⟩ := hf
  rw [standardAutToMulAut_apply, ← ofSign_one, standardAut_apply_ofSign]

/-- An automorphism of a code loop that underlies a standard automorphism carries an element `w`
above the all-ones word to `w` or to `-w`: the coordinate permutations fix the all-ones word. -/
theorem apply_eq_or_eq_neg_of_mem_range_standardAutToMulAut {f : MulAut (CodeLoop θ)}
    (hf : f ∈ (standardAutToMulAut θ).range) {w : CodeLoop θ}
    (hw : (w.word : ι → ZMod 2) = 1) : f w = w ∨ f w = -w := by
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨e, he⟩ := mem_permutationGroup.mp (permutationAut_le_permutationGroup p.val.2.property)
  refine word_eq_word_iff.mp (Subtype.ext ?_)
  rw [standardAutToMulAut_apply, word_standardAut_apply, coe_smul_permutationAut, ← he, hw]
  ext
  simp

/-- The signs of the images under a standard automorphism of the elements of sign zero are
additive in the codeword up to the factor set and its transport along the coordinate permutation
`e` below the automorphism: the sign above `d + d'` is the sum of the signs above `d` and `d'`,
of `θ(d, d')` and of `θ(e • d, e • d')`. -/
theorem sign_standardAut_apply_add (p : standardAut θ) (d d' : C) :
    (p.val.1 ⟨0, d + d'⟩).sign = (p.val.1 ⟨0, d⟩).sign + (p.val.1 ⟨0, d'⟩).sign + θ d d' +
      θ (p.val.2 • d) (p.val.2 • d') := by
  rw [sign_apply_add_of_apply_ofSign _ (standardAut_apply_ofSign p), word_standardAut_apply,
    word_standardAut_apply]

/-- An automorphism of a code loop underlies a standard automorphism exactly when it lies above a
coordinate permutation preserving the code. -/
theorem mem_range_standardAutToMulAut_iff {f : MulAut (CodeLoop θ)} :
    f ∈ (standardAutToMulAut θ).range ↔ ∃ e : permutationAut C, ∀ x, (f x).word = e • x.word :=
  ⟨by rintro ⟨p, rfl⟩; exact ⟨_, p.property⟩, fun ⟨e, he⟩ ↦ ⟨⟨(f, e), he⟩, rfl⟩⟩

/-- When the coordinate permutations preserving a code act faithfully on its codewords, a
standard automorphism of the code loop is determined by its automorphism of the loop. -/
theorem standardAutToMulAut_injective [FaithfulSMul (permutationAut C) C] :
    Function.Injective (standardAutToMulAut θ) := fun p q h ↦ by
  rw [standardAutToMulAut_apply, standardAutToMulAut_apply] at h
  refine Subtype.ext (Prod.ext h (FaithfulSMul.eq_of_smul_eq_smul fun d : C ↦ ?_))
  rw [← p.property ⟨0, d⟩, ← q.property ⟨0, d⟩, h]

/-- **Every coordinate permutation preserving a code lifts to its code loop**: the projection
from the standard automorphisms of a code loop to the permutation automorphism group of the code
is surjective. -/
theorem standardAutToPermutationAut_surjective :
    Function.Surjective (standardAutToPermutationAut θ) := fun e ↦ by
  obtain ⟨f, hf⟩ := exists_mulEquiv_forall_word_eq_apply θ θ (DistribMulAction.toAddEquiv C e)
    fun d ↦ by
      rw [DistribMulAction.toAddEquiv_apply, coe_smul_permutationAut,
        hammingNorm_permutationAut_apply]
  exact ⟨⟨(f, e), hf⟩, rfl⟩

/-- The diagonal automorphisms of a code loop as standard automorphisms, above the identity
permutation. -/
def diagonalStandardAut (θ : LoopFactorSet C) :
    Multiplicative (Module.Dual (ZMod 2) C) →* standardAut θ :=
  ((diagonalAut θ).prod 1).codRestrict (standardAut θ) fun χ x ↦ by simp

@[simp]
theorem coe_diagonalStandardAut_apply (χ : Multiplicative (Module.Dual (ZMod 2) C)) :
    (diagonalStandardAut θ χ : MulAut (CodeLoop θ) × permutationAut C) = (diagonalAut θ χ, 1) :=
  (rfl)

/-- Distinct linear forms give distinct standard automorphisms. -/
theorem diagonalStandardAut_injective : Function.Injective (diagonalStandardAut θ) :=
  fun _ _ h ↦ diagonalAut_injective congr(($h : MulAut (CodeLoop θ) × permutationAut C).1)

/-- The diagonal automorphisms of a code loop underlie standard automorphisms. -/
theorem range_diagonalAut_le_range_standardAutToMulAut :
    (diagonalAut θ).range ≤ (standardAutToMulAut θ).range := by
  rintro _ ⟨χ, rfl⟩
  exact ⟨diagonalStandardAut θ χ, by
    rw [standardAutToMulAut_apply, coe_diagonalStandardAut_apply]⟩

/-- **The standard automorphisms above the identity permutation are the diagonal
automorphisms.** -/
theorem range_diagonalStandardAut :
    (diagonalStandardAut θ).range = (standardAutToPermutationAut θ).ker := by
  ext p
  rw [MonoidHom.mem_ker, standardAutToPermutationAut_apply]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨χ, rfl⟩
    rw [coe_diagonalStandardAut_apply]
  · obtain ⟨χ, hχ⟩ := mem_range_diagonalAut_iff.mpr fun x ↦ by
      rw [p.property x, hp, one_smul]
    exact ⟨χ, Subtype.ext (Prod.ext hχ hp.symm)⟩

/-- **The number of standard automorphisms of a code loop** is the number of codewords times the
number of coordinate permutations preserving the code. -/
theorem natCard_standardAut (θ : LoopFactorSet C) :
    Nat.card (standardAut θ) = Nat.card C * Nat.card (permutationAut C) := by
  have hker : Nat.card (standardAutToPermutationAut θ).ker = Nat.card C := by
    rw [← range_diagonalStandardAut, ← Module.natCard_dual (ZMod 2) C]
    exact Nat.card_congr <|
      (MonoidHom.ofInjective diagonalStandardAut_injective).symm.toEquiv.trans Multiplicative.toAdd
  rw [← Subgroup.card_ker_mul_card_of_surjective standardAutToPermutationAut_surjective, hker]

end CodeLoop

end TauCeti.BinaryCode
