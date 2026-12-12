/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# Hecke characters from the CM norm-one torus

`HeckeCharacter.ofNormOne` pulls an automorphic character of the CM norm-one torus back to
the idele class group along `ideleDivConj`.
`HeckeCharacter.conductorExponent_ofNormOne_eq_zero` gives unramifiedness away from the
tame support and its conjugate, using the imported lemma `integralUnitsReduction_star_eq_one_iff`.
By `ContinuousMonoidHom.finiteComponent_ofNormOne_conjPlace_eq_inv`, the components at conjugate
places are inverse to each other, and by `ContinuousMonoidHom.ofNormOne_inv` pulling back commutes
with inversion.

This is the character calculation used in
`New.Data.charUnramifiedAt_rankTwist_of_N_mem` in
`grh/src/New/UpperBound/Objects/CharactersAtLevel.lean` of grh-lean at `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField
open FiniteAdeleRing
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- Pull back a character of the CM norm-one ideles along `x ↦ x / conj x`.
Triviality on principal norm-one ideles makes this a Hecke character. -/
def ofNormOne (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ)
    (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1) :
    HeckeCharacter E :=
  let φ := χ.comp ideleDivConj
  { toMonoidHom := QuotientGroup.lift _ φ.toMonoidHom fun x hx ↦ hχ (ideleDivConj x) (by
      rw [coe_ideleDivConj_apply]
      exact (IdeleGroup.principalSubgroup (𝓞 E) E).div_mem hx (smul_mem_principalSubgroup _ hx))
    continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr φ.continuous }

/-- On an idele representative, the pullback evaluates at its quotient by its conjugate. -/
@[simp] theorem ofNormOne_apply_mk (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    (x : IdeleGroup (𝓞 E) E) :
    ofNormOne χ hχ (QuotientGroup.mk x) = χ (ideleDivConj x) := (rfl)

/-- The pullback of the inverse of a norm-one character is the inverse of its pullback. -/
@[simp]
theorem _root_.ContinuousMonoidHom.ofNormOne_inv
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ) :
    ofNormOne χ⁻¹ (fun x hx ↦ by rw [ContinuousMonoidHom.inv_apply, hχ x hx, inv_one]) =
      (ofNormOne χ hχ)⁻¹ := by
  ext x
  induction x using QuotientGroup.induction_on
  simp only [ofNormOne_apply_mk, ContinuousMonoidHom.inv_apply]

/-- The finite component of a norm-one pullback evaluates the character at the supported
local idele divided by its conjugate. -/
theorem finiteComponent_ofNormOne_apply
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    (ofNormOne χ hχ).finiteComponent v u =
      χ (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E v u)) := by
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, ofNormOne_apply_mk]

/-- **Conjugate local components of a norm-one pullback are inverse.** Transporting a local
unit to the conjugate place inverts the value of the component of the pullback, because
division by the conjugate turns conjugation into inversion. -/
theorem _root_.ContinuousMonoidHom.finiteComponent_ofNormOne_conjPlace_eq_inv
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    (ofNormOne χ hχ).finiteComponent v.conjPlace
      (Units.map (v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv
        v.valuation_conjPlace).toMonoidHom u) = ((ofNormOne χ hχ).finiteComponent v u)⁻¹ := by
  rw [finiteComponent_ofNormOne_apply, finiteComponent_ofNormOne_apply,
    ← v.complexConj_smul_ofAdicCompletion, IdeleGroup.ideleDivConj_complexConj_smul, map_inv]

/-- Suppose the restriction of a norm-one character to integral finite ideles is trivial
whenever its reductions at the places of `Q` are all trivial. Then its Hecke pullback is
unramified at every place `v` for which both `v` and its conjugate are outside `Q`.
There is no restriction on the archimedean weight. -/
theorem conductorExponent_ofNormOne_eq_zero
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))} {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ Q) (hvc : v.conjPlace ∉ Q)
    (htame : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (a : integralUnits (𝓞 E) E),
      (x : IdeleGroup (𝓞 E) E) = IdeleGroup.ofFiniteIdele (𝓞 E) E a →
      (∀ w ∈ Q, w.integralUnitsReduction a = 1) → χ x = 1) :
    (ofNormOne χ hχ).conductorExponent v = 0 := by
  rw [conductorExponent_eq_zero_iff]
  intro u hu
  let t := v.unitGroupOfMemUnitFiltration hu
  let a := integralUnitsOfAdicCompletion E v t
  rw [← v.coe_unitGroupOfMemUnitFiltration hu, finiteComponent_ofNormOne_apply]
  refine htame _ (a / star a) (coe_ideleDivConj_of_integralUnit v t) fun w hw ↦ ?_
  rw [map_div, w.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne
    (ne_of_mem_of_not_mem hw hv) t,
    w.integralUnitsReduction_star_integralUnitsOfAdicCompletion_of_ne
      (ne_of_mem_of_not_mem hw hvc) t, div_one]

end TauCeti.GlobalNumberFields.HeckeCharacter
