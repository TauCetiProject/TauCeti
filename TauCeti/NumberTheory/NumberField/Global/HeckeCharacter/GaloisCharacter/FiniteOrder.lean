/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Character.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Character
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Artin
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.IdentityComponent

/-!
# Finite-order Hecke characters and complex Galois characters

Let `K` be a number field. Pulling back along the global Artin map attaches to a continuous
character `χ : G_K → ℂˣ` of the absolute Galois group a Hecke character
`χ.ideleClassCharacter`. This file proves that the Hecke characters obtained in this way are
exactly those of finite order, so that `χ ↦ χ.ideleClassCharacter` is an isomorphism from the
group of continuous characters `G_K → ℂˣ` onto the torsion subgroup of the group of Hecke
characters. For instance the norm character `‖·‖ ^ s` comes from a Galois character only for
`s = 0`.

The proof combines two facts. The Artin map identifies `G_K^ab` with the quotient of the idele
class group by its identity component, and a Hecke character has finite order exactly when it is
trivial on that component.

The remaining results compute the invariants of the Hecke character of `χ` from `χ`.

* At a finite place `v`, its component is the character of `K_vˣ` attached to the restriction of
  `χ` to the Weil group of `K_v`. It is unramified exactly when `χ` is trivial on inertia at `v`.
* At an unramified place, its value at a uniformizer is the value of `χ` at an *arithmetic*
  Frobenius lift, and the value of its inverse is the value of `χ` at a *geometric* Frobenius
  lift. Thus the Galois character attached to a finite-order Hecke character through the geometric
  normalization of reciprocity is the inverse of the one attached to it here.
* At a real place, its parity is that of `χ` at a complex conjugation.

## Main definitions

* `HeckeCharacter.galoisCharacterEquivTorsion`: the isomorphism from the
  group of continuous characters `G_K → ℂˣ` onto the group of Hecke characters of finite order.

## Main results

* `HeckeCharacter.isFiniteOrder_iff_mem_range_ideleClassCharacter`: a
  Hecke character has finite order exactly when it comes from a continuous character `G_K → ℂˣ`.
* `HeckeCharacter.comapWeilArtinMap_compWeilToAbsolute_eq_finiteComponent`: the
  component at a finite place is attached to the restriction of `χ` to the local Weil group.
* `HeckeCharacter.finiteComponent_ideleClassCharacter_of_isUniformizer`,
  `HeckeCharacter.finiteComponent_inv_ideleClassCharacter_of_isUniformizer`:
  the values at uniformizers and Frobenius lifts, in both normalizations.
* `HeckeCharacter.baseChange_ideleClassCharacter`: base change of Hecke
  characters corresponds to restriction of Galois characters.
* `HeckeCharacter.coe_galoisCharacterEquivTorsion_symm_ofArtin_apply`:
  the Hecke character attached to a character of a finite abelian Galois group `Gal(L/K)` comes from
  the inflation of that character to `G_K`.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4 and §2.2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory TauCeti.GaloisRep
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type} [Field K] [NumberField K]

/-! ### The finite-order characters -/

/-- **A Hecke character has finite order exactly when it comes from a continuous character
`G_K → ℂˣ`** of the absolute Galois group, by pullback along the global Artin map. -/
theorem isFiniteOrder_iff_mem_range_ideleClassCharacter {ψ : HeckeCharacter K} :
    ψ.IsFiniteOrder ↔
      ψ ∈ Set.range (ContinuousMonoidHom.ideleClassCharacter (K := K) (A := ℂˣ)) :=
  (isFiniteOrder_iff_connectedComponentOfOne_le_ker ψ).trans
    ContinuousMonoidHom.mem_range_ideleClassCharacter_iff.symm

/-- The Hecke character attached to a continuous character `G_K → ℂˣ` has finite order. -/
theorem isFiniteOrder_ideleClassCharacter (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ) :
    IsFiniteOrder χ.ideleClassCharacter :=
  isFiniteOrder_iff_mem_range_ideleClassCharacter.mpr ⟨χ, rfl⟩

/-- **The norm character `‖·‖ ^ s` comes from a Galois character only for `s = 0`.** -/
theorem normPow_mem_range_ideleClassCharacter_iff {s : ℂ} :
    normPow K s ∈ Set.range (ContinuousMonoidHom.ideleClassCharacter (K := K) (A := ℂˣ)) ↔
      s = 0 := by
  rw [← isFiniteOrder_iff_mem_range_ideleClassCharacter, isFiniteOrder_normPow_iff]

variable (K) in
/-- **Finite-order Hecke characters are the complex characters of the absolute Galois group.** The
pullback along the global Artin map, as an isomorphism from the group of continuous characters
`G_K → ℂˣ` onto the group of Hecke characters of finite order. -/
def galoisCharacterEquivTorsion :
    (Field.absoluteGaloisGroup K →ₜ* ℂˣ) ≃* CommGroup.torsion (HeckeCharacter K) :=
  let f : (Field.absoluteGaloisGroup K →ₜ* ℂˣ) →* CommGroup.torsion (HeckeCharacter K) :=
    { toFun χ := ⟨χ.ideleClassCharacter, isFiniteOrder_ideleClassCharacter χ⟩
      map_one' := Subtype.ext ContinuousMonoidHom.ideleClassCharacter_one
      map_mul' χ χ' := Subtype.ext (χ.ideleClassCharacter_mul χ') }
  MulEquiv.ofBijective f
    ⟨fun _ _ h ↦ ContinuousMonoidHom.ideleClassCharacter_injective (congrArg Subtype.val h),
      fun ψ ↦ let ⟨χ, hχ⟩ := isFiniteOrder_iff_mem_range_ideleClassCharacter.mp ψ.property
        ⟨χ, Subtype.ext hχ⟩⟩

/-- The isomorphism `galoisCharacterEquivTorsion K` sends `χ` to its idele class character. -/
@[simp]
theorem coe_galoisCharacterEquivTorsion_apply (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ) :
    (galoisCharacterEquivTorsion K χ : HeckeCharacter K) = χ.ideleClassCharacter :=
  (rfl)

/-- A Hecke character of finite order is the idele class character of the Galois character attached
to it. -/
@[simp]
theorem ideleClassCharacter_galoisCharacterEquivTorsion_symm
    (ψ : CommGroup.torsion (HeckeCharacter K)) :
    ((galoisCharacterEquivTorsion K).symm ψ).ideleClassCharacter = (ψ : HeckeCharacter K) := by
  rw [← coe_galoisCharacterEquivTorsion_apply, MulEquiv.apply_symm_apply]

/-- The Galois character attached to a Hecke character `ψ` of finite order takes at `g` the value
of `ψ` at any idele class whose Artin symbol is represented by `g`. -/
theorem galoisCharacterEquivTorsion_symm_apply_of_mk_eq (ψ : CommGroup.torsion (HeckeCharacter K))
    {c : IdeleClassGroup (𝓞 K) K} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = absoluteGlobalArtinMap K c) :
    (galoisCharacterEquivTorsion K).symm ψ g = (ψ : HeckeCharacter K) c := by
  rw [← ContinuousMonoidHom.ideleClassCharacter_eq_of_mk_eq_absoluteGlobalArtinMap _ hg,
    ideleClassCharacter_galoisCharacterEquivTorsion_symm]

/-- **Characters of finite abelian Galois groups.** For a finite abelian extension `L/K`, the Hecke
character `ofArtin χ` attached to a character `χ` of `Gal(L/K)` comes from the inflation of `χ` to
the absolute Galois group, for any embedding `ι` of `L` into the separable closure. -/
theorem coe_galoisCharacterEquivTorsion_symm_ofArtin_apply {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K) (χ : Gal(L/K) →* Circle)
    (g : Field.absoluteGaloisGroup K) :
    ((galoisCharacterEquivTorsion K).symm ⟨ofArtin χ, isFiniteOrder_ofArtin χ⟩ g : ℂ) =
      χ (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g)) := by
  obtain ⟨c, hc⟩ := surjective_absoluteGlobalArtinMap K g
  rw [galoisCharacterEquivTorsion_symm_apply_of_mk_eq _ hc.symm, ofArtin_apply,
    ideleClassArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap K L ι hc.symm]

/-- **Base change of finite-order Hecke characters is restriction of Galois characters.** For a
finite extension `L/K` of number fields with compatibly embedded algebraic closures, the base change
to `L` of the Hecke character of `χ` is the Hecke character of the restriction of `χ` to `G_L`. -/
theorem baseChange_ideleClassCharacter {L : Type} [Field L] [NumberField L] [Algebra K L]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)]
    (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ) :
    baseChange L χ.ideleClassCharacter =
      (χ.comp (Field.absoluteGaloisGroup.mapOfAlgebra K L)).ideleClassCharacter := by
  rw [ContinuousMonoidHom.ideleClassCharacter_comp_mapOfAlgebra]
  ext c
  rw [baseChange_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-! ### Finite places -/

section Finite

variable (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
  [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]

local notation "F" => HeightOneSpectrum.adicCompletion K v
local notation "ρ" => ContinuousMonoidHom.comp χ (Field.absoluteGaloisGroup.mapOfAlgebra K F)

/-- **Restriction to the local Weil group.** The component at a finite place `v` of the Hecke
character of `χ` is the character of `K_vˣ` attached, through the local Artin map, to the
restriction of `χ` to the Weil group of `K_v`. -/
theorem comapWeilArtinMap_compWeilToAbsolute_eq_finiteComponent :
    (comapWeilArtinMap (compWeilToAbsolute F ⟨(ρ : Field.absoluteGaloisGroup F →* ℂˣ),
      mem_openKerHom.mpr (ρ).isOpen_ker_of_compactSpace_of_totallyDisconnectedSpace⟩)).val =
      (finiteComponent χ.ideleClassCharacter v : Fˣ →* ℂˣ) := by
  ext x
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (weilArtinMap F x)
  rw [comapWeilArtinMap_apply_of_mk_eq _ hw, compWeilToAbsolute_apply, MonoidHom.coe_ofClass,
    MonoidHom.coe_ofClass, finiteComponent_apply,
    χ.ideleClassCharacter_ofAdicCompletion_of_mk_eq_weilArtinMap v hw,
    ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-- **Unramified places.** The Hecke character of `χ` is unramified at a finite place `v` exactly
when `χ` is trivial on the inertia group at `v`. -/
theorem conductorExponent_ideleClassCharacter_eq_zero_iff :
    conductorExponent χ.ideleClassCharacter v = 0 ↔ inertiaSubgroup F ≤ (ρ).toMonoidHom.ker := by
  rw [conductorExponent_eq_zero_iff, ← χ.unitFiltration_zero_le_ker_ideleClassCharacter_iff v]
  simp [le_iff_mem_imp_mem]

variable {v}

/-- **The value at an arithmetic Frobenius.** At an unramified place, the Hecke character of `χ`
takes at a uniformizer the value of `χ` at any arithmetic Frobenius lift. -/
theorem finiteComponent_ideleClassCharacter_of_isUniformizer
    (hv : conductorExponent χ.ideleClassCharacter v = 0) {π : Fˣ} (hπ : IsUniformizer F π)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ) :
    finiteComponent χ.ideleClassCharacter v π =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) := by
  rw [finiteComponent_apply]
  exact χ.ideleClassCharacter_ofAdicCompletion_of_isUniformizer v
    ((conductorExponent_ideleClassCharacter_eq_zero_iff χ v).mp hv) hπ hσ

/-- **The value at a geometric Frobenius.** At an unramified place, the inverse of the Hecke
character of `χ` takes at a uniformizer the value of `χ` at any geometric Frobenius lift, that is,
at any `σ` whose inverse is an arithmetic Frobenius lift. -/
theorem finiteComponent_inv_ideleClassCharacter_of_isUniformizer
    (hv : conductorExponent χ.ideleClassCharacter v = 0) {π : Fˣ} (hπ : IsUniformizer F π)
    {σ : Field.absoluteGaloisGroup F} (hσ : IsArithFrobeniusLift F σ⁻¹) :
    finiteComponent (χ.ideleClassCharacter)⁻¹ v π =
      χ (Field.absoluteGaloisGroup.mapOfAlgebra K F σ) := by
  rw [finiteComponent_inv_apply, finiteComponent_apply]
  exact χ.inv_ideleClassCharacter_ofAdicCompletion_of_isUniformizer v
    ((conductorExponent_ideleClassCharacter_eq_zero_iff χ v).mp hv) hπ hσ

end Finite

/-! ### Real places -/

/-- The Hecke character of `χ` is even at the real place `w` exactly when `χ` is trivial on the
complex conjugations at `w`. -/
theorem realParity_infinityType_ideleClassCharacter_eq_zero_iff
    (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ)
    {w : InfinitePlace K} {c : Field.absoluteGaloisGroup K} (hc : IsComplexConjugation w c) :
    (infinityType χ.ideleClassCharacter).realParity ⟨w, hc.isReal⟩ = 0 ↔ χ c = 1 := by
  rw [← infiniteComponent_neg_one_eq_one_iff, infiniteComponent_apply,
    χ.ideleClassCharacter_ofCompletion_of_isComplexConjugation hc (by simp)]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace ContinuousMonoidHom

open TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type} [Field K] [NumberField K]

/-- **Parity at a real place.** The value of `χ` at a complex conjugation at the real place `w` is
the sign given by the parity at `w` of the Hecke character of `χ`. -/
theorem coe_apply_eq_neg_one_pow_realParity_of_isComplexConjugation
    (χ : Field.absoluteGaloisGroup K →ₜ* ℂˣ)
    {w : InfinitePlace K} {c : Field.absoluteGaloisGroup K} (hc : IsComplexConjugation w c) :
    (χ c : ℂ) = (-1) ^ ((infinityType χ.ideleClassCharacter).realParity ⟨w, hc.isReal⟩).val := by
  rw [← coe_infiniteComponent_neg_one, infiniteComponent_apply,
    χ.ideleClassCharacter_ofCompletion_of_isComplexConjugation hc (by simp)]

end ContinuousMonoidHom
