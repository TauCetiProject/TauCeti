/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Pairing
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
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

* `TauCeti.HallAlgebra.ofEnd_toLin'_unitsLeftMulMatrix`: `unitsLeftMulMatrix b z` has the same
  similarity class as left multiplication by `z` on `L`.
* `TauCeti.HallAlgebra.characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius`: pairing
  `(C_η · μ)|_{GL ι k}` against any class function `h` reduces to the mean over `Lˣ`.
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

/-- Expressing left multiplication by `z : Lˣ` in a finite `k`-basis `b : Module.Basis ι k L`
via `TauCeti.unitsLeftMulMatrix b` preserves its similarity class. -/
theorem ofEnd_toLin'_unitsLeftMulMatrix {k L ι : Type*} [Field k] [Ring L] [Algebra k L]
    [Module.Finite k L] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) (z : Lˣ) :
    ofEnd (Matrix.toLin' (unitsLeftMulMatrix b z : Matrix ι ι k)) =
      ofEnd (Algebra.lmul k L (z : L)) :=
  ofEnd_eq_of_apply_eq b.equivFun.symm fun v ↦ b.equivFun.injective <| by
    have hv : (b.repr (b.equivFun.symm v) : ι → k) = v :=
      funext fun j ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.apply_symm_apply]; ext i
    rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b, hv,
      coe_unitsLeftMulMatrix, Algebra.leftMulMatrix_apply, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply]

section Induction

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field L] [Algebra k L]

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
  obtain ⟨B, hB⟩ := exists_toClassFunction_eq (k := k) ι
    (ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap h))
  have hBval (g : GL ι k) :
      conj (B (ofEnd (Matrix.toLin' (g : Matrix ι ι k)))) = h.val g⁻¹ := by
    simpa [toClassFunction_apply, ClassFunction.map_apply, ClassFunction.invMap_apply,
      starRingEnd_self_apply] using
      congrArg (fun f : ClassFunction ℂ _ ↦ conj (f.val g)) hB
  have htorus := congrArg conj (rankInner_greenCuspidal_fun_mul_moebius (K := K) (η := η) φ B)
  rw [hrank, ← expect_toClassFunction_eq_rankInner ι (greenCuspidal K η)
    (fun c ↦ B c * moebius c)] at htorus
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_eq_nat_card,
    map_inv₀, map_sum, map_mul, map_natCast, starRingEnd_self_apply, toClassFunction_apply,
    conj_moebius, div_eq_inv_mul] at htorus
  rw [ClassFunction.characterPairing_apply]
  refine Eq.trans ?_ (htorus.trans ?_)
  · congr! 2 with g
    · ext; simp
    · simp only [toClassFunction_apply, hBval]; ring
  · congr! 2 with z
    · ext; simp
    · rw [← hj z, hBval (j z)]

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
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite Lˣ
  set T := (unitsLeftMulMatrix b).range
  let e : Lˣ ≃* T := MonoidHom.ofInjective (unitsLeftMulMatrix_injective b)
  let lhs := HallAlgebra.toClassFunction (k := k) (fun c ↦ greenCuspidal K η c * moebius c) ι
  let f : ClassFunction ℂ T := ⟨fun t ↦ η (φ (e.symm t)),
    ClassFunction.mem_iff.mpr fun t s ↦ by simp [map_mul, map_inv, mul_inv_cancel_comm]⟩
  have hG : IsUnit (Nat.card (GL ι k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL ι k)).ne')
  let _ : Invertible (Nat.card (GL ι k) : ℂ) := hG.invertible
  have heq : lhs = T.indClassFunction f := by
    refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left _ fun Z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, characterPairing_ind hG f Z,
      characterPairing_toClassFunction_greenCuspidal_fun_mul_moebius
        (Module.finrank_eq_card_basis b) φ η (ofEnd_toLin'_unitsLeftMulMatrix b) Z]
    simp only [ClassFunction.characterPairing_apply]
    rw [← Nat.card_congr e.toEquiv]
    congr 1
    refine (Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_).trans (by congr!)
    have hez : (e z : GL ι k) = unitsLeftMulMatrix b z :=
      MonoidHom.ofInjective_apply (unitsLeftMulMatrix_injective b)
    simp [f, hez]
  exact (congrArg Subtype.val heq).trans (funext (Subgroup.indClassFunction_apply T f))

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
