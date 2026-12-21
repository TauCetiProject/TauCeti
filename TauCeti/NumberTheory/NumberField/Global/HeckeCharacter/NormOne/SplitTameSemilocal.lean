/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SplitTame
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# The semilocal character of a split tame character on integers

Let `E` be a CM field, `ν` a continuous character of the norm-one ideles of `E` with values in the
circle, `S` a finite set of finite places and `χ` the semilocal character `t ↦ ν(t / conj t)` of
`E_S = ∏_{v ∈ S} E_v` (`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalCharacter`). Its
**integral character** (`TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`) is
the multiplicative character of the integers `𝒪_S = ∏_{v ∈ S} 𝒪_v` that is `χ` on the units of
`𝒪_S` and `0` on the other elements of `𝒪_S`.

If `ν` is split tame of weight `e` with tame part `ψ` on `S` (`TauCeti.CMType.IsSplitTame`), then
on `𝒪_S` the integral character is the tame residue character `x ↦ ∏_{v ∈ S} ψ_v(x mod v)`
(`TauCeti.tameResidueCharacter`) of the reductions of `x`. In particular it is locally
constant. A split tame character is also an automorphic character of `U(1)`
(`TauCeti.CMType.IsSplitTame.automorphicCharacter`), with values in `ℂˣ`.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.semilocalIntegerCharacter`: the character of `𝒪_S`.
* `TauCeti.tameResidueCharacter`: the character `∏_{v ∈ S} ψ_v` of `∏_{v ∈ S} k_v`.
* `TauCeti.CMType.IsSplitTame.automorphicCharacter`: a split tame character as an element of
  `TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters`.

## Main results

* `TauCeti.CMType.IsSplitTame.semilocalIntegerCharacter_apply_units`,
  `TauCeti.CMType.IsSplitTame.semilocalIntegerCharacter_apply`: for a split tame character the
  integral character is the tame residue character of the reduction.
* `TauCeti.CMType.IsSplitTame.isLocallyConstant_semilocalIntegerCharacter`: it is locally
  constant.

## References

Adapted from `New.Exchange.SplitTameChar.localChar_apply_of_isUnit` and
`New.Exchange.SplitTameChar.semilocalChar` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
it descends from https://github.com/lsernau/grh-lean). There the local character is evaluated on
the integral elements of `E_S` directly, one place at a time, and the character is bundled with
its tame part; here the integral character is a character of the subring `𝒪_S`, and it is
identified with the tame residue character for every split tame character.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField

namespace TauCeti

namespace GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)
  (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)

/-- The **integral character** of the semilocal character at `S`: the multiplicative character of
the integers `∏_{v ∈ S} 𝒪_v` that is `t ↦ ν(t / conj t)` on their units and `0` on their other
elements. -/
def semilocalIntegerCharacter : MulChar (piIntegers E S) ℂ :=
  MulChar.ofUnitHom <| (semilocalCharacter hS ν).toUnitHom.comp <|
    Units.map (piIntegers E S).subtype.toMonoidHom

/-- On a unit of `∏_{v ∈ S} 𝒪_v`, the integral character is the semilocal character. -/
theorem semilocalIntegerCharacter_apply_units (t : (piIntegers E S)ˣ) :
    semilocalIntegerCharacter hS ν t = semilocalCharacter hS ν (t : piIntegers E S).val := by
  simp [semilocalIntegerCharacter]

/-- The integral character vanishes on the elements of `∏_{v ∈ S} 𝒪_v` that are not invertible
in `∏_{v ∈ S} 𝒪_v`. -/
theorem semilocalIntegerCharacter_apply_of_not_isUnit {x : piIntegers E S} (hx : ¬IsUnit x) :
    semilocalIntegerCharacter hS ν x = 0 :=
  MulChar.map_nonunit _ hx

end GlobalNumberFields.HeckeCharacter

section TameResidueCharacter

variable {E : Type} [Field E] [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))}

/-- The **tame residue character** `x ↦ ∏_{v ∈ S} ψ_v(x_v)` of the product `∏_{v ∈ S} k_v` of the
residue fields, `0` on the elements that are not invertible. -/
def tameResidueCharacter
    (ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle) :
    MulChar (∀ v : S, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E)) ℂ :=
  MulChar.ofUnitHom <| (∏ v : S, (Circle.toUnits.comp (ψ v)).comp (Pi.evalMonoidHom _ v)).comp
    MulEquiv.piUnits.toMonoidHom

/-- On a unit `x` of `∏_{v ∈ S} k_v`, the tame residue character is `∏_{v ∈ S} ψ_v(x_v)`. -/
theorem tameResidueCharacter_apply_units
    (ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle)
    (x : (∀ v : S, IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ) :
    tameResidueCharacter ψ x = ∏ v : S, (ψ v (MulEquiv.piUnits x v) : ℂ) := by
  simp [tameResidueCharacter, FunLike.coe_prod, Finset.prod_apply, Units.coe_prod]

end TameResidueCharacter

namespace CMType

open GlobalNumberFields GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  {e : InfinitePlace E → ℤ} {S : Finset (HeightOneSpectrum (𝓞 E))}

namespace IsSplitTame

variable {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
  {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}

/-- A split tame character as an automorphic character of `U(1)`: the continuous character
`ν` of the norm-one ideles, with values in `ℂˣ`, which is trivial on the principal ones. -/
@[expose] def automorphicCharacter (h : Φ.IsSplitTame e ψ ν) : normOneAutomorphicCharacters E :=
  ⟨⟨Circle.toUnits.comp ν.toMonoidHom, Circle.continuous_toUnits.comp ν.continuous⟩,
    mem_normOneAutomorphicCharacters_iff.mpr fun x hx ↦ by simp [h.apply_principal x hx]⟩

/-- The automorphic character of a split tame character `ν` takes the values of `ν`. -/
@[simp]
theorem coe_automorphicCharacter_apply (h : Φ.IsSplitTame e ψ ν)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (h.automorphicCharacter.val x : ℂ) = ν x :=
  (rfl)

/-- On a unit `t` of `∏_{v ∈ S} 𝒪_v`, the integral character of a split tame character `ν` with
tame part `ψ` on `S` is `∏_{v ∈ S} ψ_v(t_v mod v)`. -/
theorem semilocalIntegerCharacter_apply_units (h : Φ.IsSplitTame e ψ ν)
    (t : (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E))))ˣ) :
    semilocalIntegerCharacter S.finite_toSet ν t = ∏ v : S,
      (ψ v (Units.map (IsLocalRing.residue _).toMonoidHom
        (Units.map (piIntegersEval E (S : Set (HeightOneSpectrum (𝓞 E))) v).toMonoidHom t)) :
          ℂ) := by
  -- the components of `t` as units of the local integers
  let u (v : S) : (v.val.adicCompletionIntegers E).unitGroup :=
    (v.val.adicCompletionIntegers E).unitGroupMulEquiv.symm (Units.map (piIntegersEval E _ v) t)
  -- the idele `a` with components `t` at `S` and `1` elsewhere is an integral unit
  let t' := Units.map (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).subtype.toMonoidHom t
  have ha : extendByOneUnits S.finite_toSet t' ∈ integralUnits (𝓞 E) E := by
    refine mem_integralUnits_iff.2 fun v ↦ ?_
    by_cases hv : v ∈ S
    · rw [extendByOneUnits_apply_of_mem _ _ hv]
      exact (Valuation.mem_unitGroup_iff _ _ _).1 (u ⟨v, hv⟩).property
    · rw [extendByOneUnits_apply_of_notMem _ _ (by simpa using hv), map_one]
  let a : integralUnits (𝓞 E) E := ⟨_, ha⟩
  have hdiv : (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E a)).val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E ((a / star a : integralUnits (𝓞 E) E) :
        (FiniteAdeleRing (𝓞 E) E)ˣ) := by
    rw [Subgroup.coe_div, coe_star_integralUnits, coe_ideleDivConj_apply, ← ofFiniteIdele_star,
      ← map_div]
  have hint : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E
      a)).val ∈ integralUnits (𝓞 E) E := by
    rw [hdiv, IdeleGroup.toFiniteIdele_ofFiniteIdele]
    exact (a / star a).property
  -- the weight character is trivial on ideles with trivial infinite part
  have hw : Φ.normOneWeightCharacter e (ideleDivConj (IdeleGroup.ofFiniteIdele (𝓞 E) E a)) =
      1 := by
    rw [← Circle.coe_eq_one, coe_normOneWeightCharacter_apply, hdiv]
    simp only [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, Units.val_one, map_one, one_zpow,
      Finset.prod_const_one]
  -- `t` read in `E_S` is the unit `t'`, by `Units.coe_map` and `Subring.coe_subtype`
  have ht' : (t : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).val = t' := rfl
  rw [HeckeCharacter.semilocalIntegerCharacter_apply_units, ht', semilocalCharacter_apply_units,
    h.hasWeightTamePart.apply _ hint, hw, one_mul]
  refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun v _ ↦ ?_)
  refine congrArg _ (congrArg _ ?_)
  -- at `v ∈ S` the reduction of `a / conj a` is that of `t_v`, as `a` is `1` at `conj v ∉ S`
  have hz : (⟨_, hint⟩ : integralUnits (𝓞 E) E) = a / star a := Subtype.ext <|
    (congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E) hdiv).trans
      (IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ _)
  have hstar : v.val.integralUnitsReduction (star a) = 1 :=
    (v.val.integralUnitsReduction_star_eq_one_iff a).2 <|
      v.val.conjPlace.integralUnitsReduction_eq_one_of_unitsProj_eq_one a <| Units.ext <| by
        rw [FiniteAdeleRing.coe_unitsProj_apply]
        exact extendByOneUnits_apply_of_notMem _ _ (by simpa using h.conjPlace_notMem v v.property)
  rw [hz, map_div, hstar, div_one,
    v.val.integralUnitsReduction_eq_of_unitsProj_eq a (u v) (Units.ext ?_)]
  · -- both sides are the residue of the component of `t` at `v`
    exact Units.ext rfl
  · -- `u v` is the component of `t` at `v`, by `coe_unitGroupMulEquiv_symm_apply`
    rw [FiniteAdeleRing.coe_unitsProj_apply]
    exact extendByOneUnits_apply_of_mem _ _ v.property

/-- **The integral character of a split tame character.** If `ν` is split tame with tame part
`ψ` on `S`, then its integral character at `S` is `x ↦ ∏_{v ∈ S} ψ_v(x mod v)` on
`∏_{v ∈ S} 𝒪_v`. -/
theorem semilocalIntegerCharacter_apply (h : Φ.IsSplitTame e ψ ν)
    (x : piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))) :
    semilocalIntegerCharacter S.finite_toSet ν x =
      tameResidueCharacter ψ (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) x) := by
  by_cases hx : IsUnit x
  · obtain ⟨t, rfl⟩ := hx
    rw [h.semilocalIntegerCharacter_apply_units,
      ← (t.isUnit.map (piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))))).unit_spec,
      tameResidueCharacter_apply_units]
    -- both factors at `v` are `ψ_v` at the residue of the component of `t` at `v`
    exact Finset.prod_congr rfl fun v _ ↦ congrArg _ (congrArg _ (Units.ext rfl))
  · rw [HeckeCharacter.semilocalIntegerCharacter_apply_of_not_isUnit _ _ hx, MulChar.map_nonunit]
    exact mt isUnit_of_isUnit_piIntegersResidue hx

/-- The integral character of a split tame character is locally constant on
`∏_{v ∈ S} 𝒪_v`. -/
theorem isLocallyConstant_semilocalIntegerCharacter (h : Φ.IsSplitTame e ψ ν) :
    IsLocallyConstant (semilocalIntegerCharacter S.finite_toSet ν) := by
  have heq : ⇑(semilocalIntegerCharacter S.finite_toSet ν) =
      tameResidueCharacter ψ ∘ piIntegersResidue E (S : Set (HeightOneSpectrum (𝓞 E))) :=
    funext h.semilocalIntegerCharacter_apply
  rw [heq]
  exact (isLocallyConstant_piIntegersResidue S.finite_toSet).comp _

end IsSplitTame

end CMType

end TauCeti
