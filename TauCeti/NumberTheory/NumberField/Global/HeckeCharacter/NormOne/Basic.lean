/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Hecke characters from the CM norm-one torus

`HeckeCharacter.ofNormOne` pulls an automorphic character of the CM norm-one torus back to
the idele class group along `ideleDivConj`.
`HeckeCharacter.conductorExponent_ofNormOne_eq_zero` gives unramifiedness away from the
tame support and its conjugate. Reduction of a conjugate finite idele at a place is
trivial exactly when reduction of the original idele at the conjugate place is trivial.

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
  let t : (v.adicCompletionIntegers E).unitGroup :=
    ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr
      (v.mem_unitFiltration_zero_adicCompletion_iff.mp hu)⟩
  let a := integralUnitsOfAdicCompletion E v t
  let b : integralUnits (𝓞 E) E := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, ofNormOne_apply_mk]
  refine htame _ (a / b) ?_ fun w hw ↦ ?_
  · simpa only [Subgroup.coe_div, a, b, coe_integralUnitsOfAdicCompletion, t] using
      coe_ideleDivConj_ofAdicCompletion v u
  · have hwc : w.conjPlace ≠ v := fun h ↦ hvc (by
      simpa only [← h, HeightOneSpectrum.conjPlace_conjPlace] using hw)
    rw [map_div, w.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne
      (ne_of_mem_of_not_mem hw hv) t, (w.integralUnitsReduction_star_eq_one_iff a).mpr
      (w.conjPlace.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne hwc t), div_one]

end TauCeti.GlobalNumberFields.HeckeCharacter
