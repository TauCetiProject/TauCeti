/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Induction from the Coxeter torus and Green's cuspidal functions

Let `L` be a finite extension of a finite field `k`, `K` a field containing `k`, `φ : L →ₐ[k] K`,
and `η : K → ℂ`. Relative to any `k`-basis `b : Module.Basis ι k L`, left multiplication via
`Algebra.leftMulMatrix b` embeds `Lˣ` as the Coxeter torus
`TauCeti.HallAlgebra.coxeterTorusOfBasis b ≤ GL ι k`.

Combining the torus identity `TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius` with
`TauCeti.HallAlgebra.expect_toClassFunction_eq_rankInner`, Frobenius reciprocity
(`TauCeti.characterPairing_ind`), and nondegeneracy of `ClassFunction.characterPairing`, the
restriction of the pointwise product `C_η · μ` to `GL ι k` equals the class function induced from
`η ∘ φ` on `coxeterTorusOfBasis b`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_indClassFun`). When `η` is a
multiplicative character `θ : MulChar K ℂ`, this is the character of the induced representation
from `θ ∘ φ`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_character_indFDRep`),
whose value at `1` is the index `[GL ι k : coxeterTorusOfBasis b]`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_one`).

## Main definitions

* `TauCeti.HallAlgebra.coxeterTorusOfBasis`, `TauCeti.HallAlgebra.coxeterTorusEquivOfBasis`:
  the Coxeter torus inside `GL ι k` induced by `Algebra.leftMulMatrix b` for a `k`-basis `b` of `L`.

## Main results

* `TauCeti.HallAlgebra.mem_coxeterTorusOfBasis_iff` and
  `TauCeti.HallAlgebra.coe_coxeterTorusEquivOfBasis_apply`: membership and evaluation lemmas for
  `coxeterTorusOfBasis b`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_indClassFun`: on `GL ι k`
  for any `k`-basis `b : Module.Basis ι k L`, `(C_η · μ)|_{GL ι k}` equals `Subgroup.indClassFun`
  of `η ∘ φ` from `coxeterTorusOfBasis b`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_character_indFDRep`: for a
  multiplicative character `θ : MulChar K ℂ`, `(C_θ · μ)|_{GL ι k}` is the character of the
  representation induced from `θ ∘ φ` on `coxeterTorusOfBasis b`.
* `TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_one`: evaluation at `1 ∈ GL ι k`
  gives `(coxeterTorusOfBasis b).index`.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, Wiley
  (1985), Theorem 7.5.3 (the product of a Deligne–Lusztig character with the Steinberg character).
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
-/

public section

open Matrix TauCeti.SimilarityClass
open scoped ComplexConjugate

namespace TauCeti.HallAlgebra

section CoxeterTorus

variable {k L ι : Type*} [CommRing k] [Ring L] [Algebra k L] [Fintype ι] [DecidableEq ι]

/-- The Coxeter torus inside `GL ι k` obtained by expressing left multiplication by `Lˣ` in a
`k`-basis `b` of `L`. -/
noncomputable def coxeterTorusOfBasis (b : Module.Basis ι k L) : Subgroup (GL ι k) :=
  (Units.map (Algebra.leftMulMatrix b).toMonoidHom).range

/-- Membership in `coxeterTorusOfBasis b`. -/
theorem mem_coxeterTorusOfBasis_iff (b : Module.Basis ι k L) {g : GL ι k} :
    g ∈ coxeterTorusOfBasis b ↔ ∃ z : Lˣ, Units.map (Algebra.leftMulMatrix b).toMonoidHom z = g :=
  Iff.rfl

/-- Group isomorphism `Lˣ ≃* coxeterTorusOfBasis b` induced by `Algebra.leftMulMatrix b`. -/
noncomputable def coxeterTorusEquivOfBasis (b : Module.Basis ι k L) :
    Lˣ ≃* coxeterTorusOfBasis b :=
  MulEquiv.ofBijective (Units.map (Algebra.leftMulMatrix b).toMonoidHom).rangeRestrict
    ⟨fun _ _ h ↦ Units.map_injective (Algebra.leftMulMatrix_injective b) (congrArg Subtype.val h),
      (Units.map (Algebra.leftMulMatrix b).toMonoidHom).rangeRestrict_surjective⟩

/-- Coercion of `coxeterTorusEquivOfBasis b z` into `GL ι k`. -/
@[simp]
theorem coe_coxeterTorusEquivOfBasis_apply (b : Module.Basis ι k L) (z : Lˣ) :
    (coxeterTorusEquivOfBasis b z : GL ι k) =
      Units.map (Algebra.leftMulMatrix b).toMonoidHom z :=
  congrArg Subtype.val (MulEquiv.ofBijective_apply _ _ z)

end CoxeterTorus

section Induction

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field L] [Algebra k L]

/-- **Torus induction formula for `C_η · μ` on `GL ι k`.** Relative to any `k`-basis
`b : Module.Basis ι k L`, the restriction of `C_η · μ` to `GL ι k` equals the class function
induced from `η ∘ φ` on `coxeterTorusOfBasis b`. -/
theorem toClassFunction_greenCuspidal_mul_moebius_eq_indClassFun {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (η : K → ℂ) :
    (HallAlgebra.toClassFunction (fun c ↦ greenCuspidal K η c * moebius c) ι).val =
      (coxeterTorusOfBasis b).indClassFun
        (fun t ↦ η (φ ((coxeterTorusEquivOfBasis b).symm t))) := by
  classical
  have : Finite L := Finite.of_equiv (ι → k) b.equivFun.symm.toEquiv
  let _ := Fintype.ofFinite k; let _ := Fintype.ofFinite L
  set T := coxeterTorusOfBasis b
  let lhs := HallAlgebra.toClassFunction (k := k) (fun c ↦ greenCuspidal K η c * moebius c) ι
  let f : ClassFunction ℂ T := ⟨fun t ↦ η (φ ((coxeterTorusEquivOfBasis b).symm t)),
    ClassFunction.mem_iff.mpr fun t s ↦ by simp [map_mul, map_inv, mul_inv_cancel_comm]⟩
  have hG : IsUnit (Nat.card (GL ι k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.card_pos (α := GL ι k)).ne')
  let _ : Invertible (Nat.card (GL ι k) : ℂ) := hG.invertible
  have heq : lhs = T.indClassFunction f := by
    refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left _ fun Z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, characterPairing_ind hG f Z,
      ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
    let W := ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap Z)
    obtain ⟨B, hBW⟩ := exists_toClassFunction_eq ι W
    have htor := congrArg (starRingEnd ℂ) (rankInner_greenCuspidal_fun_mul_moebius (η := η) φ B)
    rw [Module.finrank_eq_card_basis b, ← expect_toClassFunction_eq_rankInner ι] at htor
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_mul, map_inv₀, map_natCast,
      map_sum, starRingEnd_self_apply] at htor
    have hlhs : ∑ g : GL ι k, (HallAlgebra.toClassFunction (greenCuspidal K η) ι).val g *
          (starRingEnd ℂ) ((HallAlgebra.toClassFunction (fun c ↦ B c * moebius c) ι).val g) =
        ∑ g : GL ι k, lhs.val g * Z.val g⁻¹ := Finset.sum_congr rfl fun g _ ↦ by
      simp only [lhs, toClassFunction_apply, map_mul, conj_moebius]
      rw [← toClassFunction_apply B g, hBW]
      simp only [W, ClassFunction.map_apply, ClassFunction.invMap_apply, starRingEnd_self_apply]
      ring
    have hlmul (z : Lˣ) : ofEnd (Algebra.lmul k L z) =
        ofEnd (Matrix.toLin' ((coxeterTorusEquivOfBasis b z : GL ι k) : Matrix ι ι k)) :=
      (ofEnd_eq_of_apply_eq b.equivFun.symm fun v ↦ b.equivFun.injective <| by
        have hv : (b.repr (b.equivFun.symm v) : ι → k) = v :=
          funext fun j ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
        rw [LinearEquiv.apply_symm_apply]; ext i
        rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b, hv]; rfl).symm
    rw [hlhs, Fintype.card_eq_nat_card] at htor; refine htor.trans ?_
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr (coxeterTorusEquivOfBasis b).toEquiv,
      ← Fintype.sum_equiv (coxeterTorusEquivOfBasis b).toEquiv
        (fun x ↦ η (φ x) * (starRingEnd ℂ) (B (ofEnd (Algebra.lmul k L x)))) _ fun z ↦ by
        rw [hlmul z, ← toClassFunction_apply B, hBW]
        simp only [f, W, ClassFunction.map_apply, ClassFunction.invMap_apply,
          ClassFunction.comap_apply, Subgroup.coe_subtype, MulEquiv.symm_apply_apply,
          starRingEnd_self_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Subgroup.coe_inv]]
    congr 2; exact congrArg (@Finset.univ Lˣ) (Subsingleton.elim _ _)
  exact (congrArg Subtype.val heq).trans (funext (Subgroup.indClassFunction_apply T f))

/-- When `θ : MulChar K ℂ` is a multiplicative character, `(C_θ · μ)|_{GL ι k}` is the character
of the representation induced from the linear character `θ ∘ φ` on `coxeterTorusOfBasis b`. -/
theorem toClassFunction_greenCuspidal_mul_moebius_eq_character_indFDRep {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (θ : MulChar K ℂ) :
    (HallAlgebra.toClassFunction (fun c ↦ greenCuspidal K θ c * moebius c) ι).val =
      (indFDRep (k := ℂ) (G := GL ι k) (S := coxeterTorusOfBasis b)
        (FDRep.ofLinearCharacter
          (θ.toUnitHom.comp
            ((Units.map φ.toMonoidHom).comp
              (coxeterTorusEquivOfBasis b).symm.toMonoidHom)))).character := by
  rw [toClassFunction_greenCuspidal_mul_moebius_eq_indClassFun b φ θ,
    ← Subgroup.indClassFun_ofFDRep_character]
  congr 1; funext t
  simp [FDRep.char_ofLinearCharacter]

/-- The degree (value at `1`) of `(C_θ · μ)|_{GL ι k}` for a multiplicative character
`θ : MulChar K ℂ` is the index of `coxeterTorusOfBasis b` in `GL ι k`. -/
theorem toClassFunction_greenCuspidal_mul_moebius_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k L) (φ : L →ₐ[k] K) (θ : MulChar K ℂ) :
    (HallAlgebra.toClassFunction
        (fun c : SimilarityClass k ↦ greenCuspidal K θ c * moebius c) ι).val 1 =
      ((coxeterTorusOfBasis b).index : ℂ) := by
  classical
  let _ := Fintype.ofFinite k
  rw [toClassFunction_greenCuspidal_mul_moebius_eq_character_indFDRep b φ θ,
    character_indFDRep_sum_quotient]
  have h1 : (⟨1, (coxeterTorusOfBasis b).one_mem⟩ : coxeterTorusOfBasis b) = 1 := rfl
  simp [Subgroup.index, h1, Fintype.card_eq_nat_card, -Nat.card_eq_fintype_card]

end Induction

end TauCeti.HallAlgebra
