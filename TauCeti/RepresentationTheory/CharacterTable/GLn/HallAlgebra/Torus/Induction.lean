/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.LinearCharacter

/-!
# Induction from the Coxeter torus and Green's cuspidal functions

Let `L` be a finite extension of a finite field `k`, `K` a field containing `k`, `φ : L →ₐ[k] K`,
and `η : K → ℂ`. Relative to any `k`-basis `b : Module.Basis ι k L`, the embedding
`TauCeti.unitsLeftMulMatrix b : Lˣ →* GL ι k` identifies `Lˣ` with the nonsplit (Coxeter) torus
`(TauCeti.unitsLeftMulMatrix b).range ≤ GL ι k`.

Combining the torus identity `TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius` with
`TauCeti.HallAlgebra.expect_toClassFunction_eq_rankInner` gives the character-pairing formula
`TauCeti.HallAlgebra.characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius` against any
class function on `GL ι k`. By Frobenius reciprocity (`TauCeti.characterPairing_ind`) and
nondegeneracy of `ClassFunction.characterPairing`, the restriction of the pointwise product
`C_η · μ` to `GL ι k` equals the class function induced from `η ∘ φ` on
`(TauCeti.unitsLeftMulMatrix b).range`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun`). When `η` is a
multiplicative character `θ : MulChar K ℂ`, this is the character of the induced representation
from `θ ∘ φ`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_eq_character_indFDRep`),
whose value at `1` is the index `[GL ι k : (unitsLeftMulMatrix b).range]`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_one`).

## Main results

* `TauCeti.HallAlgebra.rankInner_greenCuspidal_mul_moebius_eq_expect`: the rank-`finrank k L`
  inner product of `C_η · μ` with any `Y` equals the torus mean over `Lˣ`.
* `TauCeti.HallAlgebra.characterPairing_toClassFunction_of_rankInner_eq`: pairing `X|_{GL ι k}`
  against any class function `h` reduces to the mean over `Aˣ` whenever `rankInner |ι| X Y` is the
  corresponding torus mean.
* `TauCeti.HallAlgebra.characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius`: pairing
  `(C_η · μ)|_{GL ι k}` against any class function `h` reduces to the mean over `Lˣ`.
* `TauCeti.HallAlgebra.toClassFunction_eq_indClassFun_of_rankInner_eq`: a Hall-algebra function
  whose rank-`|ι|` inner product with every `Y` is a torus mean over `Aˣ` restricts on `GL ι k`
  to the class function induced from `(unitsLeftMulMatrix B).range`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun`: on `GL ι k`
  for any `k`-basis `b : Module.Basis ι k L`, `(C_η · μ)|_{GL ι k}` equals `Subgroup.indClassFun`
  of `η ∘ φ` from `(TauCeti.unitsLeftMulMatrix b).range`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_eq_character_indFDRep`: for a
  multiplicative character `θ : MulChar K ℂ`, `(C_θ · μ)|_{GL ι k}` is the character of the
  representation induced from `θ ∘ φ` on `(TauCeti.unitsLeftMulMatrix b).range`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_fun_mul_moebius_one`: evaluation at
  `1 ∈ GL ι k` gives `(TauCeti.unitsLeftMulMatrix b).range.index`.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, Wiley
  (1985), Theorem 7.5.3 (the product of a Deligne–Lusztig character with the Steinberg character).
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

open Matrix Module TauCeti.SimilarityClass
open scoped ComplexConjugate

namespace TauCeti.HallAlgebra

section Induction

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field L] [Algebra k L]

/-- Pairing `X.toClassFunction ι` against any class function `h` on `GL ι k` reduces to the mean
over `Aˣ` along any map `j : Aˣ → GL ι k` realizing left multiplication on `A` whenever
`rankInner (Fintype.card ι) X Y` equals the corresponding torus mean for every `Y`. -/
theorem characterPairing_toClassFunction_of_rankInner_eq {k A ι : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Ring A] [Algebra k A] [Module.Finite k A] [Fintype ι] [DecidableEq ι]
    [Fintype Aˣ] [Fintype (GL ι k)] {η : Aˣ → ℂ} {j : Aˣ → GL ι k}
    (hj : ∀ z : Aˣ, ofEnd (Matrix.toLin' (j z : Matrix ι ι k)) =
      ofEnd (Algebra.lmul k A (z : A)))
    (X : HallAlgebra k)
    (hX : ∀ Y : HallAlgebra k,
      rankInner (Fintype.card ι) X Y =
        Finset.univ.expect fun t : Aˣ ↦ conj (η t) * Y (ofEnd (Algebra.lmul k A t.val)))
    (h : ClassFunction ℂ (GL ι k)) :
    ClassFunction.characterPairing (X.toClassFunction ι) h =
      (Nat.card Aˣ : ℂ)⁻¹ * ∑ z : Aˣ, η z * h.val (j z)⁻¹ := by
  classical
  obtain ⟨Y, hY⟩ := exists_toClassFunction_eq (k := k) ι
    (ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap h))
  have hYval (g : GL ι k) :
      conj (Y (ofEnd (Matrix.toLin' (g : Matrix ι ι k)))) = h.val g⁻¹ := by
    simpa [toClassFunction_apply, ClassFunction.map_apply, ClassFunction.invMap_apply,
      starRingEnd_self_apply] using
      congrArg (fun f : ClassFunction ℂ _ ↦ conj (f.val g)) hY
  have htorus := congrArg conj (hX Y)
  rw [← expect_toClassFunction_eq_rankInner ι X Y] at htorus
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card,
    map_inv₀, map_sum, map_mul, map_natCast, starRingEnd_self_apply, toClassFunction_apply,
    div_eq_inv_mul] at htorus
  rw [ClassFunction.characterPairing_apply]
  refine Eq.trans ?_ (htorus.trans ?_)
  · congr! 2 with g
    · ext; simp
    · rw [toClassFunction_apply, hYval]
  · congr! 2 with z
    rw [← hj z, hYval (j z)]

/-- The rank-`finrank k L` inner product of `C_η · μ` with any `Y : HallAlgebra k` equals the
torus mean over `Lˣ` of `conj (η (φ z)) * Y (ofEnd (Algebra.lmul k L z))`. -/
theorem rankInner_greenCuspidal_mul_moebius_eq_expect [Fintype k] [DecidableEq k] [Finite L]
    [Fintype Lˣ] (φ : L →ₐ[k] K) (η : K → ℂ) (Y : HallAlgebra k) :
    rankInner (finrank k L) (fun c ↦ greenCuspidal K η c * moebius c) Y =
      Finset.univ.expect fun z : Lˣ ↦ conj (η (φ z)) * Y (ofEnd (Algebra.lmul k L (z : L))) := by
  classical
  have htorus := rankInner_greenCuspidal_fun_mul_moebius (K := K) (η := η) φ Y
  rw [← Fintype.card_fin (finrank k L),
    ← expect_toClassFunction_eq_rankInner (Fin (finrank k L))] at htorus ⊢
  refine Eq.trans ?_ (htorus.trans (by congr!))
  congr 1; funext g; simp only [toClassFunction_apply, map_mul, conj_moebius]; ring

/-- Pairing `(C_η · μ)|_{GL ι k}` against any class function `h` on `GL ι k` reduces via the torus
identity to the mean over `Lˣ` along any map `j : Lˣ → GL ι k` realizing left multiplication on
`L` when `finrank k L = Fintype.card ι`. -/
theorem characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Finite L] [Fintype Lˣ] [Fintype (GL ι k)]
    (hrank : finrank k L = Fintype.card ι) (φ : L →ₐ[k] K) (η : K → ℂ) {j : Lˣ → GL ι k}
    (hj : ∀ z : Lˣ, ofEnd (Matrix.toLin' (j z : Matrix ι ι k)) =
      ofEnd (Algebra.lmul k L (z : L)))
    (h : ClassFunction ℂ (GL ι k)) :
    ClassFunction.characterPairing
        (toClassFunction (fun c ↦ greenCuspidal K η c * moebius c) ι) h =
      (Nat.card Lˣ : ℂ)⁻¹ * ∑ z : Lˣ, η (φ z) * h.val (j z)⁻¹ := by
  classical
  let _ := Fintype.ofFinite k
  have : Module.Finite k L := Module.Finite.of_finite
  exact characterPairing_toClassFunction_of_rankInner_eq (η := fun z : Lˣ ↦ η (φ z)) hj _
    (fun Y ↦ hrank ▸ rankInner_greenCuspidal_mul_moebius_eq_expect φ η Y) h

/-- If `A` is a finite `k`-algebra with basis `B : Module.Basis ι k A` and `X : HallAlgebra k` has
rank-`|ι|` inner product with every `Y` equal to the mean over `t ∈ Aˣ` of
`conj (η t) * Y (ofEnd (Algebra.lmul k A t))` for a conjugation-invariant `η : Aˣ → ℂ`, then
`(X.toClassFunction ι).val` equals the class function induced from `(unitsLeftMulMatrix B).range`
by `η` transferred along `unitsLeftMulMatrix B`. -/
theorem toClassFunction_eq_indClassFun_of_rankInner_eq {k A ι : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Ring A] [Algebra k A] [Module.Finite k A] [Fintype ι] [DecidableEq ι]
    [Fintype Aˣ] (B : Module.Basis ι k A) {η : Aˣ → ℂ} (hη : ∀ y c : Aˣ, η (c * y * c⁻¹) = η y)
    (X : HallAlgebra k)
    (hX : ∀ Y : HallAlgebra k,
      rankInner (Fintype.card ι) X Y =
        Finset.univ.expect fun t : Aˣ ↦ conj (η t) * Y (ofEnd (Algebra.lmul k A t.val))) :
    (X.toClassFunction ι).val =
      (unitsLeftMulMatrix B).range.indClassFun
        (fun t ↦ η ((MonoidHom.ofInjective (unitsLeftMulMatrix_injective B)).symm t)) := by
  classical
  set Tsub := (unitsLeftMulMatrix B).range
  let eT : Aˣ ≃* Tsub := MonoidHom.ofInjective (unitsLeftMulMatrix_injective B)
  let f : ClassFunction ℂ Tsub := ⟨fun t ↦ η (eT.symm t), ClassFunction.mem_iff.mpr fun t s ↦ by
    simpa [map_mul, map_inv] using hη (eT.symm t) (eT.symm s)⟩
  have hG : IsUnit (Nat.card (GL ι k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL ι k)).ne')
  let _ : Invertible (Nat.card (GL ι k) : ℂ) := hG.invertible
  have heq : X.toClassFunction ι = Tsub.indClassFunction f := by
    refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left _ fun Z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, characterPairing_ind hG f Z,
      characterPairing_toClassFunction_of_rankInner_eq (j := unitsLeftMulMatrix B)
        (fun t ↦ by rw [coe_unitsLeftMulMatrix, ofEnd_toLin'_leftMulMatrix B t.val]) X hX Z]
    simp only [ClassFunction.characterPairing_apply]
    rw [← Nat.card_congr eT.toEquiv]
    congr 1
    refine (Fintype.sum_equiv eT.toEquiv _ _ fun t ↦ ?_).trans (by congr!)
    have ht : (eT t : GL ι k) = unitsLeftMulMatrix B t :=
      MonoidHom.ofInjective_apply (unitsLeftMulMatrix_injective B)
    simp [f, ht]
  exact (congrArg Subtype.val heq).trans (funext (Subgroup.indClassFunction_apply Tsub f))

/-- **Torus induction formula for `C_η · μ` on `GL ι k`.** Relative to any `k`-basis
`b : Module.Basis ι k L`, the restriction of `C_η · μ` to `GL ι k` equals the class function
induced from `η ∘ φ` on `(TauCeti.unitsLeftMulMatrix b).range`. -/
theorem toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (η : K → ℂ) :
    (HallAlgebra.toClassFunction (fun c ↦ greenCuspidal K η c * moebius c) ι).val =
      (unitsLeftMulMatrix b).range.indClassFun
        (fun t ↦ η (φ ((MonoidHom.ofInjective (unitsLeftMulMatrix_injective b)).symm t))) := by
  classical
  have : Finite L := Finite.of_equiv (ι → k) b.equivFun.symm.toEquiv
  have : Module.Finite k L := Module.Finite.of_basis b
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite Lˣ
  refine toClassFunction_eq_indClassFun_of_rankInner_eq b (η := fun t ↦ η (φ t))
    (fun y c ↦ by rw [mul_inv_cancel_comm]) _ fun Y ↦
      Module.finrank_eq_card_basis b ▸ rankInner_greenCuspidal_mul_moebius_eq_expect φ η Y

/-- When `θ : MulChar K ℂ` is a multiplicative character, `(C_θ · μ)|_{GL ι k}` is the character
of the representation induced from the linear character `θ ∘ φ` on
`(TauCeti.unitsLeftMulMatrix b).range`. -/
theorem toClassFunction_greenCuspidal_fun_mul_moebius_eq_character_indFDRep {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (θ : MulChar K ℂ) :
    (HallAlgebra.toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) ι).val =
      (indFDRep (k := ℂ) (G := GL ι k) (S := (unitsLeftMulMatrix b).range)
        (FDRep.ofLinearCharacter
          (θ.toUnitHom.comp
            ((Units.map φ.toMonoidHom).comp
              (MonoidHom.ofInjective
                (unitsLeftMulMatrix_injective b)).symm.toMonoidHom)))).character := by
  rw [toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun b φ θ,
    ← Subgroup.indClassFun_ofFDRep_character]
  congr 1; funext t
  simp [FDRep.char_ofLinearCharacter]

/-- The degree (value at `1`) of `(C_θ · μ)|_{GL ι k}` for a multiplicative character
`θ : MulChar K ℂ` is the index of `(TauCeti.unitsLeftMulMatrix b).range` in `GL ι k`. -/
theorem toClassFunction_greenCuspidal_fun_mul_moebius_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (θ : MulChar K ℂ) :
    (HallAlgebra.toClassFunction
        (fun c : SimilarityClass k ↦ greenCuspidal K θ c * moebius c) ι).val 1 =
      ((unitsLeftMulMatrix b).range.index : ℂ) := by
  rw [toClassFunction_greenCuspidal_fun_mul_moebius_eq_character_indFDRep b φ θ,
    FDRep.char_one, finrank_indFDRep_ofLinearCharacter]

end Induction

end TauCeti.HallAlgebra
