/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic

/-!
# Tame local components of a norm-one pullback

A character of a CM norm-one torus can be read on finite integral ideles through a family
of residue characters. Its pullback along `x ↦ x / conj x` takes a quotient of the two
residue evaluations on local units. In particular the pullback is tame. At a selected
place whose conjugate is not selected, its conductor has exponent one exactly when the
specified residue character is nontrivial.

The pullback is the one used for characters of theta lifts in
`New.Data.charUnramifiedAt_rankTwist_of_N_mem` in `New/UpperBound/Objects/CharactersAtLevel.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField FiniteAdeleRing
open scoped AdeleGaloisAction BigOperators WithZero

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- On local units, the finite component of a norm-one pullback is the quotient of the
residue evaluations at the supported local idele and its conjugate. The residue formula
for the character is only needed on ideles trivial at infinity. -/
theorem finiteComponent_ofNormOne_apply_unit (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : cmNormOneIdeles E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletionIntegers E).unitGroup) :
    let a : integralUnits (𝓞 E) E := ⟨unitsOfAdicCompletion E v u.val,
      unitsOfAdicCompletion_mem_integralUnits_iff.mpr
        ((Valuation.mem_unitGroup_iff _ Valued.v _).mp u.property)⟩
    let b : integralUnits (𝓞 E) E := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
    (ofNormOne χ hχ).finiteComponent v u.val =
      (∏ w : Q, ψ w (w.val.integralUnitsReduction a)) /
        (∏ w : Q, ψ w (w.val.integralUnitsReduction b)) := by
  intro a b
  have hloc : IdeleGroup.ofAdicCompletion (𝓞 E) E v u.val =
      IdeleGroup.ofFiniteIdele (𝓞 E) E a.val := by
    apply Units.ext
    rw [IdeleGroup.val_ofAdicCompletion_apply, IdeleGroup.coe_ofFiniteIdele,
      coe_unitsOfAdicCompletion_apply]
  have hstar : Units.map
      (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) a.val =
        b.val := by
    apply Units.ext
    dsimp only [b]
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, ← finiteAdeleConj_def,
      finiteAdeleConj_apply, Units.coe_star] using finiteAdeleGaloisAction_apply
        (maximalRealSubfield E) E (complexConj E) (a.val : FiniteAdeleRing (𝓞 E) E)
  rw [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply, ofNormOne_apply_mk, hloc]
  rw [hψ _ (a / b) (by
    rw [coe_ideleDivConj_apply, ← ofFiniteIdele_map_finiteAdeleGaloisAction, hstar, ← map_div]
    rfl)]
  simp only [map_div, Finset.prod_div_distrib]

/-- A residue character presentation on the finite integral ideles makes a norm-one pullback
trivial on all principal local units, even at a place fixed by conjugation. -/
theorem conductorExponent_ofNormOne_le_one (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : cmNormOneIdeles E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : HeightOneSpectrum (𝓞 E)) : (ofNormOne χ hχ).conductorExponent v ≤ 1 := by
  rw [conductorExponent_le_iff]
  intro u hu
  obtain ⟨hu₀, hu₁⟩ := v.mem_unitFiltration_adicCompletion_iff.mp hu
  let t : (v.adicCompletionIntegers E).unitGroup :=
    ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr hu₀⟩
  have he := finiteComponent_ofNormOne_apply_unit χ hχ ψ hψ v t
  dsimp only at he
  rw [he]
  have hproj (w : HeightOneSpectrum (𝓞 E)) :
      Valued.v (((unitsProj E w (unitsOfAdicCompletion E v u) : (w.adicCompletion E)ˣ) :
        w.adicCompletion E) - 1) < 1 := by
    obtain rfl | hw := eq_or_ne w v
    · rw [unitsProj_unitsOfAdicCompletion]
      exact hu₁.trans_lt (by simp)
    · simp [unitsProj_unitsOfAdicCompletion_of_ne hw]
  have hproj' (w : HeightOneSpectrum (𝓞 E)) :
      Valued.v (((unitsProj E w (star (unitsOfAdicCompletion E v u)) : (w.adicCompletion E)ˣ) :
        w.adicCompletion E) - 1) < 1 := by
    rw [coe_unitsProj_apply, Units.coe_star]
    have H (w : HeightOneSpectrum (𝓞 E)) :
        Valued.v (star (↑(unitsOfAdicCompletion E v u) : FiniteAdeleRing (𝓞 E) E)
          w.conjPlace - 1) < 1 := by
      have he := HeightOneSpectrum.valued_adicCompletionCongr
        (σ := (complexConj E).toRingEquiv) (HeightOneSpectrum.valuation_conjPlace w)
        ((↑(unitsOfAdicCompletion E v u) : FiniteAdeleRing (𝓞 E) E) w - 1)
      rw [map_sub, map_one] at he
      rw [star_apply_conjPlace, he]
      simpa only [coe_unitsProj_apply] using hproj w
    have hj := H w.conjPlace
    rwa [HeightOneSpectrum.conjPlace_conjPlace] at hj
  rw [Finset.prod_eq_one (fun w _ ↦ (map_one (ψ w)).symm ▸
    congrArg (ψ w) ((w.val.integralUnitsReduction_eq_one_iff _).2 (hproj w.val))),
    Finset.prod_eq_one (fun w _ ↦ (map_one (ψ w)).symm ▸
      congrArg (ψ w) ((w.val.integralUnitsReduction_eq_one_iff _).2 (hproj' w.val))), div_one]

/-- At a selected place whose conjugate is not selected, the local component of the
pullback on units is precisely the specified residue character. -/
theorem finiteComponent_ofNormOne_apply_of_mem (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : cmNormOneIdeles E) (z : integralUnits (𝓞 E) E),
      x.val = IdeleGroup.ofFiniteIdele (𝓞 E) E z →
      χ x = ∏ w : Q, ψ w (w.val.integralUnitsReduction z))
    (v : Q) (hvc : v.val.conjPlace ∉ Q) (u : (v.val.adicCompletionIntegers E).unitGroup) :
    (ofNormOne χ hχ).finiteComponent v.val u.val =
      ψ v ((v.val.adicCompletionIntegers E).unitGroupToResidueFieldUnits u) := by
  classical
  have h := finiteComponent_ofNormOne_apply_unit χ hχ ψ hψ v.val u
  let a : integralUnits (𝓞 E) E := ⟨unitsOfAdicCompletion E v.val u.val,
    unitsOfAdicCompletion_mem_integralUnits_iff.mpr
      ((Valuation.mem_unitGroup_iff _ Valued.v _).mp u.property)⟩
  let b : integralUnits (𝓞 E) E := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
  have hred (w : Q) (hw : w ≠ v) : w.val.integralUnitsReduction a = 1 := by
    have hp := unitsProj_unitsOfAdicCompletion_of_ne (mt Subtype.ext hw) u.val
    rw [w.val.integralUnitsReduction_eq_of_unitsProj_eq a 1 hp, map_one]
  have hred' (w : Q) : w.val.integralUnitsReduction b = 1 := by
    have hn : w.val.conjPlace ≠ v.val := fun e ↦ hvc (by
      simpa only [← e, HeightOneSpectrum.conjPlace_conjPlace] using w.property)
    have hp := unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne hn u.val)
    rw [w.val.integralUnitsReduction_eq_of_unitsProj_eq b 1 hp, map_one]
  -- Use the same named integral ideles on both sides of the residue calculation.
  change (ofNormOne χ hχ).finiteComponent v.val u.val =
    (∏ w : Q, ψ w (w.val.integralUnitsReduction a)) /
      (∏ w : Q, ψ w (w.val.integralUnitsReduction b)) at h
  rw [h, Finset.prod_eq_single v (fun w _ hw ↦ by rw [hred w hw, map_one]) (by simp),
    Finset.prod_eq_one (fun w _ ↦ by rw [hred' w, map_one]), div_one,
    v.val.integralUnitsReduction_eq_of_unitsProj_eq a u (unitsProj_unitsOfAdicCompletion _ _)]

/-- At a selected place whose conjugate is not selected, the norm-one pullback has conductor
exponent one precisely when that residue character is nontrivial. -/
theorem conductorExponent_ofNormOne_eq_one_iff (χ : cmNormOneIdeles E →ₜ* ℂˣ) (hχ)
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ψ : (w : Q) → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* ℂˣ)
    (hψ : ∀ (x : cmNormOneIdeles E) (z : integralUnits (𝓞 E) E),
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
  have hle := conductorExponent_ofNormOne_le_one χ hχ ψ hψ v.val
  rw [ne_eq, ← hz]
  omega

end TauCeti.GlobalNumberFields.HeckeCharacter
