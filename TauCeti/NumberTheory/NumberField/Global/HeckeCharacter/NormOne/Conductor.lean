/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic

/-!
# Tame local components of a norm-one pullback

Suppose a character of a CM norm-one torus is given on integral finite ideles, with trivial
infinite component, by a product of residue characters. Its pullback along `x ↦ x / conj x`
takes the quotient of the two residue evaluations on local units. The pullback is tame even
under the weaker assumption that the character kills ideles with trivial reduction at all the
selected places. At a selected place whose conjugate is not selected, its conductor exponent
is one exactly when the specified residue character is nontrivial.

The pullback is the one used for characters of theta lifts in
`New.Data.charUnramifiedAt_rankTwist_of_N_mem` in `New/UpperBound/Objects/CharactersAtLevel.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField FiniteAdeleRing
open scoped BigOperators WithZero

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- On local units, the finite component of a norm-one pullback is the quotient of the
residue evaluations at the supported local idele and its conjugate. The residue formula
for the character is only needed on ideles trivial at infinity. -/
theorem finiteComponent_ofNormOne_apply_unit
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletionIntegers E).unitGroup) :
    (ofNormOne χ hχ).finiteComponent v u.val =
      (∏ w : Q, ψ w (w.val.integralUnitsReduction (integralUnitsOfAdicCompletion E v u))) /
        (∏ w : Q, ψ w (w.val.integralUnitsReduction
          ⟨star (integralUnitsOfAdicCompletion E v u).val,
            star_mem_integralUnits_iff.mpr (integralUnitsOfAdicCompletion E v u).property⟩)) := by
  let a := integralUnitsOfAdicCompletion E v u
  let b : integralUnits (𝓞 E) E := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, ofNormOne_apply_mk,
    hψ _ (a / b) (by
      simpa only [Subgroup.coe_div, a, b, coe_integralUnitsOfAdicCompletion] using
        coe_ideleDivConj_ofAdicCompletion v u.val)]
  simp only [map_div, Finset.prod_div_distrib, a, b]

/-- Suppose a norm-one character is trivial on integral finite ideles that have infinite
component `1` and reduce to `1` at the places of `Q`. Its pullback is then trivial on all
principal local units, including at a conjugation-fixed place. -/
theorem conductorExponent_ofNormOne_le_one
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (htame : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (a : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E a →
      (∀ w ∈ Q, w.integralUnitsReduction a = 1) → χ x = 1)
    (v : HeightOneSpectrum (𝓞 E)) : (ofNormOne χ hχ).conductorExponent v ≤ 1 := by
  rw [conductorExponent_le_iff]
  intro u hu
  obtain ⟨hu₀, hu₁⟩ := v.mem_unitFiltration_adicCompletion_iff.mp hu
  let t : (v.adicCompletionIntegers E).unitGroup :=
    ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr hu₀⟩
  let a := integralUnitsOfAdicCompletion E v t
  let b : integralUnits (𝓞 E) E := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
  have hred (w : HeightOneSpectrum (𝓞 E)) : w.integralUnitsReduction a = 1 := by
    obtain rfl | hw := eq_or_ne w v
    · rw [HeightOneSpectrum.integralUnitsReduction_eq_one_iff, coe_integralUnitsOfAdicCompletion,
        unitsProj_unitsOfAdicCompletion]
      exact hu₁.trans_lt (by simp)
    · exact w.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne hw t
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, ofNormOne_apply_mk]
  refine htame _ (a / b) ?_ fun w _ ↦ ?_
  · simpa only [Subgroup.coe_div, a, b, coe_integralUnitsOfAdicCompletion, t] using
      coe_ideleDivConj_ofAdicCompletion v u
  · rw [map_div, hred w, (w.integralUnitsReduction_star_eq_one_iff a).mpr (hred w.conjPlace),
      div_one]

/-- At a selected place whose conjugate is not selected, the local component of the
pullback on units is precisely the specified residue character. -/
theorem finiteComponent_ofNormOne_apply_of_mem
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : Q) (hvc : v.val.conjPlace ∉ Q) (u : (v.val.adicCompletionIntegers E).unitGroup) :
    (ofNormOne χ hχ).finiteComponent v.val u.val =
      ψ v ((v.val.adicCompletionIntegers E).unitGroupToResidueFieldUnits u) := by
  classical
  rw [finiteComponent_ofNormOne_apply_unit χ hχ ψ hψ v.val u,
    Finset.prod_eq_single v (fun w _ hw ↦ by
      rw [w.val.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne (mt Subtype.ext hw) u,
        map_one]) (by simp), v.val.integralUnitsReduction_integralUnitsOfAdicCompletion]
  have hconj (w : Q) : w.val.conjPlace ≠ v.val := fun h ↦ hvc (by
    simpa only [← h, HeightOneSpectrum.conjPlace_conjPlace] using w.property)
  rw [Finset.prod_eq_one (fun w _ ↦ by
    rw [(w.val.integralUnitsReduction_star_eq_one_iff
      (integralUnitsOfAdicCompletion E v.val u)).mpr
      (w.val.conjPlace.integralUnitsReduction_integralUnitsOfAdicCompletion_of_ne (hconj w) u),
      map_one]), div_one]

/-- At a selected place whose conjugate is not selected, the norm-one pullback has conductor
exponent one precisely when that residue character is nontrivial. -/
theorem conductorExponent_ofNormOne_eq_one_iff
    (χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : normOneIdeles (maximalRealSubfield E) E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : Q) (hvc : v.val.conjPlace ∉ Q) :
    (ofNormOne χ hχ).conductorExponent v.val = 1 ↔ ψ v ≠ 1 := by
  have hz : (ofNormOne χ hχ).conductorExponent v.val = 0 ↔ ψ v = 1 := by
    rw [conductorExponent_eq_zero_iff]
    refine ⟨fun h ↦ MonoidHom.ext fun r ↦ ?_, fun h u hu ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := (v.val.adicCompletionIntegers E).surjective_unitGroupToResidueFieldUnits r
      have hu := v.val.mem_unitFiltration_zero_adicCompletion_iff.mpr
        ((Valuation.mem_unitGroup_iff _ Valued.v _).mp u.property)
      rw [← finiteComponent_ofNormOne_apply_of_mem χ hχ ψ hψ v hvc u]
      exact h _ hu
    · let t : (v.val.adicCompletionIntegers E).unitGroup :=
        ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr
          (v.val.mem_unitFiltration_zero_adicCompletion_iff.mp hu)⟩
      have ht := finiteComponent_ofNormOne_apply_of_mem χ hχ ψ hψ v hvc t
      simpa only [h, MonoidHom.one_apply, t] using ht
  have hle := conductorExponent_ofNormOne_le_one χ hχ (Q := Q) (fun x z hx hz ↦ by
    rw [hψ x z hx, Finset.prod_eq_one (fun w _ ↦ by rw [hz w.val w.property, map_one])]) v.val
  rw [ne_eq, ← hz]
  omega

end TauCeti.GlobalNumberFields.HeckeCharacter
