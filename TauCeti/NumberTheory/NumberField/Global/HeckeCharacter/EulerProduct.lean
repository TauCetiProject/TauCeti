/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne

import TauCeti.NumberTheory.NumberField.Global.Ideles.ComplexConjugation
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Inversion of CM norm-one Euler products

The Hecke pullback along `x ↦ x / conj x` exchanges inversion with conjugation of the
local place and argument. For a conjugation-stable set of omitted primes, the resulting
partial Euler product is unchanged under inversion. The proof works with arbitrary local
uniformizers at the retained unramified places.

This is the Euler-product symmetry in `New.AutChar.HasWeight.L_inv` in
`Lib/ClassField/Avatar/HeckeBaseChange.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- For the Hecke pullback of a norm-one character, transport to the conjugate local place
inverts the local character value. -/
theorem finiteComponent_ofNormOne_conjPlace (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    (ofNormOne χ hχ).finiteComponent v.conjPlace
      (Units.map (v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv
        v.valuation_conjPlace).toMonoidHom u) = ((ofNormOne χ hχ).finiteComponent v u)⁻¹ := by
  simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ← IdeleGroup.complexConj_smul_ofAdicCompletion, ofNormOne_apply_mk, ← map_inv χ]
  congr 1
  apply Subtype.ext
  have hσ : complexConj E * complexConj E = 1 := by ext x; simp
  simp only [coe_ideleDivConj_apply, Subgroup.coe_inv, smul_smul, hσ, one_smul, inv_div]

/-- A partial Euler product of a Hecke pullback from the CM norm-one torus is unchanged by
inverting the character, provided the retained places are stable under conjugation and the
character is unramified there. Uniformizers at conjugate places need not be related.
The identity is for the Euler product itself, not a claim of convergence at the boundary. -/
theorem primeEulerProduct_ofNormOne_inv (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    (D : Set (HeightOneSpectrum (𝓞 E))) (hD : HeightOneSpectrum.conjPlace ⁻¹' D = D)
    (hu : ∀ v ∈ D, (ofNormOne χ hχ).conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (hπ : ∀ v ∈ D, IsUniformizer (v.adicCompletion E) (π v)) (s : ℂ) :
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (↑(((ofNormOne χ hχ)⁻¹).finiteComponent v (π v)) : ℂ)) s =
    TauCeti.primeEulerProduct
      (D.indicator fun v ↦ (↑((ofNormOne χ hχ).finiteComponent v (π v)) : ℂ)) s := by
  classical
  let ψ := ofNormOne χ hχ
  let e : HeightOneSpectrum (𝓞 E) ≃ HeightOneSpectrum (𝓞 E) :=
    Function.Involutive.toPerm _ HeightOneSpectrum.conjPlace_conjPlace
  rw [TauCeti.primeEulerProduct_def, TauCeti.primeEulerProduct_def]
  refine Eq.trans (tprod_congr fun v ↦ ?_) (e.tprod_eq _)
  have hmem : v.conjPlace ∈ D ↔ v ∈ D := Set.ext_iff.mp hD v
  have hnorm : Ideal.absNorm v.conjPlace.asIdeal = Ideal.absNorm v.asIdeal := by
    let c := RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv
    have hc : HeightOneSpectrum.equivOfRingEquiv c v = v.conjPlace :=
      HeightOneSpectrum.eq_conjPlace_iff.mpr
        ((complexConj E).toRingEquiv.valuation_equivOfRingEquiv v)
    rw [← hc, HeightOneSpectrum.asIdeal_equivOfRingEquiv, Ideal.absNorm_map_of_ringEquiv]
  suffices heq : D.indicator (fun w ↦ (↑((ψ⁻¹).finiteComponent w (π w)) : ℂ)) v =
      D.indicator (fun w ↦ (↑(ψ.finiteComponent w (π w)) : ℂ)) v.conjPlace by
    have hev : e v = v.conjPlace := rfl
    exact congrArg Inv.inv (by rw [hev, heq, hnorm])
  by_cases hv : v ∈ D
  · have hvc := hmem.mpr hv
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hvc, finiteComponent_inv_apply]
    let c := v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv v.valuation_conjPlace
    let u := Units.map c.toMonoidHom (π v)
    have hval : Valued.v (u : v.conjPlace.adicCompletion E) = WithZero.exp (-1) := by
      have hcoe : (u : v.conjPlace.adicCompletion E) = c (π v) := rfl
      rw [hcoe, HeightOneSpectrum.valued_adicCompletionCongr]
      exact v.isUniformizer_iff_valued_eq_exp_neg_one.mp (hπ v hv)
    have hquot : u / π v.conjPlace ∈ TauCeti.unitFiltration (v.conjPlace.adicCompletion E) 0 := by
      rw [v.conjPlace.mem_unitFiltration_zero_adicCompletion_iff, Units.val_div_eq_div_val,
        Valuation.map_div, hval,
        v.conjPlace.isUniformizer_iff_valued_eq_exp_neg_one.mp (hπ v.conjPlace hvc),
        div_self (by simp)]
    have he := (ψ.conductorExponent_eq_zero_iff _).mp (hu _ hvc) _ hquot
    rw [map_div, div_eq_one] at he
    exact congrArg Units.val ((finiteComponent_ofNormOne_conjPlace χ hχ v (π v)).symm.trans he)
  · simp only [Set.indicator_of_notMem hv, Set.indicator_of_notMem (hmem.not.mpr hv)]

end TauCeti.GlobalNumberFields.HeckeCharacter
