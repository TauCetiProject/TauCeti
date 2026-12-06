/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Parabolic induction of characters from the Hall algebra

Let `k` be a finite field, `n` a finite index type, and `b : n → ι` a ranking into a linear order
with all levels contained in a finset `s`. The block upper-triangular matrices form the parabolic
subgroup `P_b = TauCeti.blockTriangularGroup k b` of `GL n k`, with diagonal block homomorphisms
`BlockTriangularGroup.diagBlock b a : P_b →* GL {i // b i = a} k`.

By Frobenius reciprocity in the Hall algebra
(`TauCeti.HallAlgebra.expect_toClassFunction_prod_rankPart`) and for induced class functions
(`TauCeti.characterPairing_ind`), together with nondegeneracy of `ClassFunction.characterPairing`
(`TauCeti.ClassFunction.characterPairing_nondegenerate`), the restriction to `GL n k` of the
Hall-algebra product `∏ a ∈ s, rankPart #{i | b i = a} (F a)` agrees pointwise with the induced
class function `P_b.indClassFun (fun p ↦ ∏ a ∈ s, (F a)(p_a))`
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
* `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_indClassFun`:
  pointwise identification of the determinant-character product with `Subgroup.indClassFun` of
  `BlockTriangularGroup.detProdChar`.
* `TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart_detChar`: complex conjugation of the
  determinant-character product equals `Subgroup.indClassFun` of the inverse `detProdChar`.
* `TauCeti.HallAlgebra.twoBlockPartition`: two-block ranking of `Fin m` into sizes `r` and `m - r`,
  with `twoBlockPartition_apply`, `card_twoBlockPartition_zero`, and `card_twoBlockPartition_one`.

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

open Matrix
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
  have hG : IsUnit (Nat.card (GL n k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (GL n k) : ℂ) := hG.invertible
  have heq : lhs = P.indClassFunction f := by
    refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left _ fun Z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, characterPairing_ind hG f Z,
      ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
    have hrec := congrArg (starRingEnd ℂ) (expect_toClassFunction_prod_rankPart b F hs
      (ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap Z)))
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_mul, map_inv₀, map_natCast,
      map_sum, ClassFunction.map_apply, ClassFunction.invMap_apply, starRingEnd_self_apply] at hrec
    simpa only [lhs, f, P, Nat.card_eq_fintype_card, ClassFunction.comap_apply,
      Subgroup.coe_subtype, Subgroup.coe_inv] using hrec
  exact (congrArg Subtype.val heq).trans (funext (Subgroup.indClassFunction_apply P f))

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

/-- On `GL n k`, the Hall-algebra product of `(χ a).detChar` in the block sizes of `b : n → ι`
equals `(blockTriangularGroup k b).indClassFun` of `BlockTriangularGroup.detProdChar`. -/
theorem toClassFunction_prod_rankPart_detChar_eq_indClassFun [Fintype ι] {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) :
    ((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ)) := by
  rw [toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ (χ a).detChar)
    (fun _ ↦ Finset.mem_univ _)]
  congr 1; funext p
  simp [BlockTriangularGroup.detProdChar_apply, Units.coe_prod,
    Matrix.GeneralLinearGroup.val_det_apply]

/-- Complex conjugation of the Hall-algebra determinant-character product on `GL n k` equals the
induced class function of the inverse determinant-product character on `blockTriangularGroup k b`.
-/
theorem star_toClassFunction_prod_rankPart_detChar [Fintype ι] {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) (g : GL n k) :
    star (((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction
        n).val g) =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ ((BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p⁻¹ : ℂˣ) : ℂ))
        g := by
  rw [toClassFunction_prod_rankPart_detChar_eq_indClassFun]
  have hcomp := congrFun (Subgroup.indClassFun_comp (blockTriangularGroup k b)
    (starRingEnd ℂ).toAddMonoidHom
    (fun p ↦ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ))) g
  refine hcomp.symm.trans (congrFun (congrArg (blockTriangularGroup k b).indClassFun ?_) g)
  funext p
  simp [BlockTriangularGroup.detProdChar_apply, ← Complex.star_def, -RCLike.star_def,
    MulChar.star_apply', MulChar.inv_apply_eq_inv']

/-- The two-block ranking of `Fin m` placing indices `< r` in block `0` and indices `≥ r` in
block `1`. -/
def twoBlockPartition (m r : ℕ) (i : Fin m) : Fin 2 :=
  if i.val < r then 0 else 1

/-- Evaluation of `twoBlockPartition m r` at `i : Fin m`. -/
theorem twoBlockPartition_apply (m r : ℕ) (i : Fin m) :
    twoBlockPartition m r i = if i.val < r then 0 else 1 := by
  rfl

/-- The first block of `twoBlockPartition m r` has cardinality `r` whenever `r ≤ m`. -/
theorem card_twoBlockPartition_zero {m r : ℕ} (hrm : r ≤ m) :
    Fintype.card {i : Fin m // twoBlockPartition m r i = 0} = r := by
  simp [twoBlockPartition_apply, Fintype.card_subtype, Fin.card_filter_val_lt, hrm]

/-- The second block of `twoBlockPartition m r` has cardinality `m - r` whenever `r ≤ m`. -/
theorem card_twoBlockPartition_one {m r : ℕ} (hrm : r ≤ m) :
    Fintype.card {i : Fin m // twoBlockPartition m r i = 1} = m - r := by
  have hpred : ∀ i : Fin m, (twoBlockPartition m r i = 1) ↔ ¬ twoBlockPartition m r i = 0 :=
    fun i ↦ by simp only [twoBlockPartition_apply]; split_ifs <;> simp
  simp [hpred, Fintype.card_subtype_compl, card_twoBlockPartition_zero hrm]

end TauCeti.HallAlgebra
