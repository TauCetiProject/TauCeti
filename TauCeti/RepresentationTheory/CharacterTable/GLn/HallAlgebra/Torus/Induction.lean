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
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity

/-!
# Induction from the Coxeter torus and Green's cuspidal functions

Let `L` be a finite extension of a finite field `k`, `K` a field containing `k`, `φ : L →ₐ[k] K`,
and `η : K → ℂ`. Relative to any `k`-basis `b : Module.Basis ι k L`, left multiplication embeds
`Lˣ` as the Coxeter torus `TauCeti.HallAlgebra.coxeterTorusOfBasis b ≤ GL ι k`.

Combining the torus identity `TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius` with
Frobenius reciprocity (`TauCeti.characterPairing_ind`) and nondegeneracy of
`ClassFunction.characterPairing`, the restriction of the pointwise product `C_η · μ` to `GL ι k`
equals the class function induced from `η ∘ φ` on `coxeterTorusOfBasis b`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_indClassFun`). When `η` is a
multiplicative character `θ : MulChar K ℂ`, this is the character of the induced representation
from `θ ∘ φ`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_eq_character_indFDRep`),
whose value at `1` is the index `[GL ι k : coxeterTorusOfBasis b]`
(`TauCeti.HallAlgebra.toClassFunction_greenCuspidal_mul_moebius_one`).

## Main definitions

* `TauCeti.HallAlgebra.coxeterTorusHom`, `TauCeti.HallAlgebra.coxeterTorus`,
  `TauCeti.HallAlgebra.coxeterTorusEquiv`: left-multiplication embedding of `Lˣ` into
  `(Module.End k L)ˣ`.
* `TauCeti.HallAlgebra.coxeterTorusOfBasis`, `TauCeti.HallAlgebra.coxeterTorusEquivOfBasis`:
  the corresponding Coxeter torus inside `GL ι k` for a `k`-basis `b : Module.Basis ι k L`.

## Main results

* `TauCeti.HallAlgebra.coxeterTorusHom_injective` and `TauCeti.HallAlgebra.mem_coxeterTorus_iff`:
  injectivity and membership characterization of `coxeterTorus k L`.
* `TauCeti.HallAlgebra.ofEnd_toLin_toMatrixAlgEquiv`: expressing an endomorphism in a finite
  `k`-basis preserves its similarity class.
* `TauCeti.HallAlgebra.exists_toClassFunction_eq`: every class function on `GL ι k` is the
  restriction of an element of `HallAlgebra k`.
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

variable (k L : Type*) [CommSemiring k] [Semiring L] [Algebra k L]

/-- The group homomorphism embedding `Lˣ` into `(Module.End k L)ˣ` via left multiplication. -/
def coxeterTorusHom : Lˣ →* (Module.End k L)ˣ :=
  Units.map (Algebra.lmul k L).toMonoidHom

/-- The underlying `k`-linear endomorphism of `coxeterTorusHom k L z` is left multiplication by
`z`. -/
@[simp]
theorem coe_coxeterTorusHom_apply (z : Lˣ) :
    (coxeterTorusHom k L z : Module.End k L) = Algebra.lmul k L z := by
  rfl

/-- Left multiplication embeds `Lˣ` injectively into `(Module.End k L)ˣ`. -/
theorem coxeterTorusHom_injective : Function.Injective (coxeterTorusHom k L) :=
  Units.map_injective fun _ _ h ↦ by simpa using LinearMap.congr_fun h 1

/-- The Coxeter torus of `(Module.End k L)ˣ` attached to the field extension `L / k`. -/
def coxeterTorus : Subgroup (Module.End k L)ˣ :=
  (coxeterTorusHom k L).range

/-- Membership in `coxeterTorus k L`. -/
theorem mem_coxeterTorus_iff {g : (Module.End k L)ˣ} :
    g ∈ coxeterTorus k L ↔ ∃ z : Lˣ, coxeterTorusHom k L z = g :=
  Iff.rfl

/-- Group isomorphism `Lˣ ≃* coxeterTorus k L` induced by `coxeterTorusHom k L`. -/
noncomputable def coxeterTorusEquiv : Lˣ ≃* coxeterTorus k L :=
  MulEquiv.ofBijective (coxeterTorusHom k L).rangeRestrict
    ⟨fun _ _ h ↦ coxeterTorusHom_injective k L (congrArg Subtype.val h),
      (coxeterTorusHom k L).rangeRestrict_surjective⟩

/-- Coercion of `coxeterTorusEquiv k L z` into `(Module.End k L)ˣ`. -/
@[simp]
theorem coe_coxeterTorusEquiv_apply (z : Lˣ) :
    (coxeterTorusEquiv k L z : (Module.End k L)ˣ) = coxeterTorusHom k L z :=
  congrArg Subtype.val (MulEquiv.ofBijective_apply _ _ z)

variable {k L}

/-- The Coxeter torus inside `GL ι k` obtained from `coxeterTorus k L` via a `k`-basis `b` of `L`.
-/
noncomputable def coxeterTorusOfBasis {k L ι : Type*} [CommRing k] [Ring L] [Algebra k L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) : Subgroup (GL ι k) :=
  (coxeterTorus k L).map (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).toMonoidHom

/-- Group isomorphism `Lˣ ≃* coxeterTorusOfBasis b` induced by a `k`-basis `b` of `L`. -/
noncomputable def coxeterTorusEquivOfBasis {k L ι : Type*} [CommRing k] [Ring L] [Algebra k L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) : Lˣ ≃* coxeterTorusOfBasis b :=
  (coxeterTorusEquiv k L).trans
    ((Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv).subgroupMap (coxeterTorus k L))

/-- Coercion of `coxeterTorusEquivOfBasis b z` into `GL ι k`. -/
@[simp]
theorem coe_coxeterTorusEquivOfBasis_apply {k L ι : Type*} [CommRing k] [Ring L] [Algebra k L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) (z : Lˣ) :
    (coxeterTorusEquivOfBasis b z : GL ι k) =
      Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv (coxeterTorusHom k L z) :=
  congrArg (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
    (coe_coxeterTorusEquiv_apply k L z)

/-- Expressing a `k`-linear endomorphism in a finite `k`-basis `b : Module.Basis ι k V` preserves
its similarity class. -/
theorem ofEnd_toLin_toMatrixAlgEquiv {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (g : Module.End k V) :
    ofEnd (Matrix.toLin' (LinearMap.toMatrixAlgEquiv b g)) = ofEnd g :=
  ofEnd_eq_of_apply_eq b.equivFun.symm fun v ↦ b.equivFun.injective <| by
    have hv : (b.repr (b.equivFun.symm v) : ι → k) = v := funext fun j ↦ by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.apply_symm_apply]; ext i
    rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b g, hv]; rfl

/-- Every class function on `GL ι k` is the restriction of an element of `HallAlgebra k`. -/
theorem exists_toClassFunction_eq {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (W : ClassFunction ℂ (GL ι k)) : ∃ B : HallAlgebra k, B.toClassFunction ι = W := by
  classical
  refine ⟨fun c ↦ if h : ∃ g : GL ι k, ofEnd (Matrix.toLin' (g : Matrix ι ι k)) = c then
      W.val h.choose else 0, Subtype.ext <| funext fun g ↦ ?_⟩
  have hex : ∃ g' : GL ι k,
      ofEnd (Matrix.toLin' (g' : Matrix ι ι k)) = ofEnd (Matrix.toLin' (g : Matrix ι ι k)) :=
    ⟨g, rfl⟩
  rw [toClassFunction_apply, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨eqv, heqv⟩ := ofEnd_eq_iff.mp hex.choose_spec
  let u : GL ι k := Units.mapEquiv LinearMap.toMatrixAlgEquiv'.toMulEquiv
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k (ι → k)).symm eqv)
  have hgu : u * hex.choose = g * u := Units.ext <| LinearMap.toMatrixAlgEquiv'.symm.injective <|
    LinearMap.ext fun v ↦ by
      simpa [u, LinearMap.GeneralLinearGroup.generalLinearEquiv] using heqv v
  have hconj : hex.choose = u⁻¹ * g * u := by rw [mul_assoc, ← hgu, inv_mul_cancel_left]
  rw [hconj]
  have hc := ClassFunction.apply_conj W u⁻¹ g
  rwa [inv_inv] at hc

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
  let e : (Module.End k L)ˣ ≃* GL ι k := Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv
  let _ : Fintype (Module.End k L)ˣ := Fintype.ofEquiv (GL ι k) e.symm.toEquiv
  have hmap (g : (Module.End k L)ˣ) :
      ofEnd (Matrix.toLin' ((e g : GL ι k) : Matrix ι ι k)) = ofEnd (g : Module.End k L) :=
    ofEnd_toLin_toMatrixAlgEquiv b (g : Module.End k L)
  set T := coxeterTorusOfBasis b
  let lhs :=
    HallAlgebra.toClassFunction (fun c : SimilarityClass k ↦ greenCuspidal K η c * moebius c) ι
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
    obtain ⟨B, hBW⟩ := exists_toClassFunction_eq W
    have hB (g : GL ι k) : B (ofEnd (Matrix.toLin' (g : Matrix ι ι k))) = W.val g := by
      rw [← toClassFunction_apply B g, hBW]
    have htor := congrArg (starRingEnd ℂ) (rankInner_greenCuspidal_fun_mul_moebius (η := η) φ B)
    rw [rankInner_finrank_eq_expect] at htor
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_mul, map_inv₀, map_natCast,
      map_sum, starRingEnd_self_apply, conj_moebius] at htor
    rw [Fintype.sum_equiv e.toEquiv _ (fun g ↦ lhs.val g * Z.val g⁻¹) fun g ↦ by
        rw [← hmap g, hB (e g)]
        simp only [lhs, toClassFunction_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
          W, ClassFunction.map_apply, ClassFunction.invMap_apply, starRingEnd_self_apply]; ring,
      Fintype.card_congr e.toEquiv, Fintype.card_eq_nat_card] at htor
    refine htor.trans ?_
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr (coxeterTorusEquivOfBasis b).toEquiv,
      ← Fintype.sum_equiv (coxeterTorusEquivOfBasis b).toEquiv
        (fun x ↦ η (φ x) * (starRingEnd ℂ) (B (ofEnd (Algebra.lmul k L x)))) _ fun z ↦ by
        rw [← coe_coxeterTorusHom_apply k L z, ← hmap (coxeterTorusHom k L z), hB]
        simp only [f, W, ClassFunction.map_apply, ClassFunction.invMap_apply,
          ClassFunction.comap_apply, Subgroup.coe_subtype, MulEquiv.symm_apply_apply,
          starRingEnd_self_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
          coe_coxeterTorusEquivOfBasis_apply, Subgroup.coe_inv]; rfl]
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
