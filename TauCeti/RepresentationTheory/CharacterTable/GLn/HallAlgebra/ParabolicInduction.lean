/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Analysis.Complex.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Parabolic induction of characters from the Hall algebra

Let `k` be a finite field, `n` a finite index type, and `b : n → ι` a ranking into a linear order
with all levels contained in a finset `s`. The block upper-triangular matrices form the parabolic
subgroup `P_b = TauCeti.blockTriangularGroup k b` of `GL n k`, with diagonal block homomorphisms
`BlockTriangularGroup.diagBlock b a : P_b →* GL {i // b i = a} k`.

By Frobenius reciprocity in the Hall algebra
(`TauCeti.HallAlgebra.expect_toClassFunction_prod_rankPart`) and for induced class functions
(`TauCeti.frobenius_reciprocity_classFunction`), the restriction to `GL n k` of the Hall-algebra
product `∏ a ∈ s, rankPart #{i | b i = a} (F a)` agrees pointwise with the induced class function
`P_b.indClassFun (fun p ↦ ∏ a ∈ s, (F a)(p_a))`
(`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun`).

When each `F a` is a determinant character `(χ a).detChar` for `χ : ι → MulChar k ℂ`, this class
function is the character of the representation of `GL n k` induced from the one-dimensional
character `p ↦ ∏ a ∈ s, χ a (det p_a)` of `P_b`
(`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_character_indFDRep`), and its degree
at the identity matrix is the parabolic index `[GL n k : P_b]`
(`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_one`).

## Main results

* `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun`: pointwise identification of
  the Hall-algebra product on `GL n k` with `Subgroup.indClassFun` from `blockTriangularGroup k b`.
* `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_character_indFDRep`: for
  determinant characters `(χ a).detChar`, the Hall-algebra product on `GL n k` is the character of
  the induced representation from `blockTriangularGroup k b`.
* `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_one`: evaluation at `1 ∈ GL n k` gives
  the parabolic index `(blockTriangularGroup k b).index`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, *Representations of finite classical groups: a Hopf algebra approach*,
  Lecture Notes in Math. 869 (1981).
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  the parabolic-induction identification underlying
  `New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero`, generalized here to arbitrary families
  in `TauCeti.HallAlgebra k` and arbitrary finite linear-order rankings `b : n → ι`.
-/

public section

open Matrix TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {ι : Type*} [LinearOrder ι]

/-- Pointwise identification of the Hall-algebra product on `GL n k` with the induced class
function from the parabolic subgroup `blockTriangularGroup k b`. -/
theorem toClassFunction_prod_rankPart_eq_indClassFun {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (F : ι → HallAlgebra k) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  classical
  let _ := Fintype.ofFinite k
  set P := blockTriangularGroup k b
  let lhs := (∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n
  let f : ClassFunction ℂ P :=
    ⟨fun p ↦ ∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val
        (BlockTriangularGroup.diagBlock b a p), ClassFunction.mem_iff.mpr fun p q ↦
      Finset.prod_congr rfl fun a _ ↦ by
        rw [map_mul, map_mul, map_inv]; exact ClassFunction.apply_conj _ _ _⟩
  let rhs : ClassFunction ℂ (GL n k) := P.indClassFunction f
  have hG : IsUnit (Nat.card (GL n k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h_pair (Y : ClassFunction ℂ (GL n k)) :
      𝔼 g : GL n k, conj (lhs.val g) * Y.val g = 𝔼 g : GL n k, conj (rhs.val g) * Y.val g := by
    rw [expect_toClassFunction_prod_rankPart b F hs Y]
    let Y' : ClassFunction ℂ (GL n k) :=
      ⟨fun g ↦ conj (Y.val g⁻¹), ClassFunction.mem_iff.mpr fun g h ↦ by
        simp only [_root_.mul_inv_rev, inv_inv]
        rw [← mul_assoc, ClassFunction.apply_conj]⟩
    have hrec := congrArg (starRingEnd ℂ) (frobenius_reciprocity_classFunction hG f Y')
    simp only [map_mul, map_inv₀, map_natCast, map_sum, Y', starRingEnd_self_apply, inv_inv] at hrec
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      div_eq_inv_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    convert hrec.symm using 2
    exact Finset.sum_congr rfl fun g _ ↦ by rw [Subgroup.indClassFunction_apply]
  have h_zero : ∑ g : GL n k, (Complex.normSq (lhs.val g - rhs.val g) : ℂ) = 0 := by
    have h_diff := sub_eq_zero.mpr (h_pair (lhs - rhs))
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← sub_div,
      div_eq_zero_iff] at h_diff
    have h_sum := h_diff.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [← Finset.sum_sub_distrib] at h_sum
    refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans h_sum
    rw [← Complex.mul_conj, mul_comm, map_sub, sub_mul]; rfl
  have h_real : ∑ g : GL n k, Complex.normSq (lhs.val g - rhs.val g) = 0 := by exact_mod_cast h_zero
  funext g
  have hg := sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp h_real g
      (Finset.mem_univ g)))
  exact hg.trans (Subgroup.indClassFunction_apply P f g)

/-- For multiplicative characters `χ : ι → MulChar k ℂ`, the restriction to `GL n k` of the
Hall-algebra product of `(χ a).detChar` in the block sizes of `b` is the character of the
representation induced from the determinant-product linear character of `blockTriangularGroup k b`.
-/
theorem toClassFunction_prod_rankPart_detChar_eq_character_indFDRep {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction n).val =
      (indFDRep (k := ℂ) (G := GL n k) (S := blockTriangularGroup k b)
        (FDRep.ofLinearCharacter
          (∏ a ∈ s, (χ a).toUnitHom.comp
            (Matrix.GeneralLinearGroup.det.comp (BlockTriangularGroup.diagBlock b a))))).character
      := by
  rw [toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ (χ a).detChar) hs,
    ← Subgroup.indClassFun_ofFDRep_character]
  congr 1; funext p
  rw [FDRep.char_ofLinearCharacter, MonoidHom.finsetProd_apply,
    ← Units.coeHom_apply, map_prod (Units.coeHom ℂ)]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [MulChar.toClassFunction_detChar, Units.coeHom_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MulChar.coe_toUnitHom, Matrix.GeneralLinearGroup.val_det_apply]

/-- The degree (value at `1`) of the parabolically induced determinant character on `GL n k` is the
index of the parabolic subgroup `blockTriangularGroup k b`. -/
theorem toClassFunction_prod_rankPart_detChar_one {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (χ : ι → MulChar k ℂ) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction
        n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) := by
  rw [toClassFunction_prod_rankPart_detChar_eq_character_indFDRep b χ hs,
    character_indFDRep_sum_quotient]
  simp [Subgroup.index, ← Nat.card_eq_fintype_card]

end TauCeti.HallAlgebra
